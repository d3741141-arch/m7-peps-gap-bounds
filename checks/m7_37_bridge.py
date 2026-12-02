"""Certify the weighted two-ring gap by a finite Schur-complement lower bound."""

import argparse
from fractions import Fraction as F
from math import comb
from pathlib import Path
import sys

import numpy as np
from scipy.linalg import eigh

from m7_36_inertia import library


A = F(31, 600)
TARGET = F(239, 10000)
DYADIC_BITS = 40


def coefficients():
    d = A-TARGET
    beta = A*d/(A+d)
    return -TARGET*(1+d)**2, (2*TARGET+d)*(1+d)+beta, beta-A, -beta


def analytic_guard(delta):
    # The first term in each error is the componentwise accumulation bound.
    # The second accounts for replacing an isometry by its dyadic proposal.
    u = F(1, 2**53)
    err_m = 4096*2**16*u + 7*delta
    err_u = 4096*2**25*u + 12*delta
    err_m2 = 3*err_m + 924*2**14*u
    _, mc, m2c, uc = coefficients()
    return abs(mc)*err_m+abs(m2c)*err_m2+2*abs(uc)*err_u+924*2**12*u


def endpoint_matrices(y, gram, blocks):
    # Y represents y/2^40. These products and the residual are exact.
    g = y @ gram.astype(object) @ y.T
    scale = 2**(2*DYADIC_BITS)
    g.flat[::65] -= scale
    delta = F(max(sum(abs(int(x)) for x in row) for row in g), scale)
    assert delta < F(1, 10**8)
    result = {}
    for a, b in np.ndindex(4, 4):
        physical_metric = (3, 1, 1, 3)[a]
        z = y @ (physical_metric*blocks[a,b]).astype(object) @ y.T
        result[a,b] = np.ldexp(z.astype(float), -2*DYADIC_BITS)
        assert np.abs(result[a,b]).max() < 2.
        for exact, rounded in zip(z.flat, result[a,b].flat):
            numer, denom = float(rounded).as_integer_ratio()
            assert abs(numer*scale-int(exact)*denom)*2**52 <= scale*denom
    return result, delta


def contractions(t):
    entries = [(a,c,b,d,F(comb(3,a)*comb(3,c),comb(6,a+c)))
               for a,c,b,d in np.ndindex(4,4,4,4) if a+c==b+d]
    assert len(entries) <= 64 and all(0 < value <= 1 for *_, value in entries)
    m = np.zeros((4096,4096))
    for a,c,b,d,value in entries:
        m += float(value)*np.kron(t[a,b], t[c,d])

    # Insert one ring-ground projection between the two bridge projections.
    effective = {(c,h): np.zeros((64,64)) for c,h in np.ndindex(4,4)}
    count = {key: 0 for key in effective}
    products = {(a,b,e,g): t[a,b]@t[e,g] for a,b,e,g in np.ndindex(4,4,4,4)}
    for a,c,b,d,s in entries:
        for e,f,g,h,r in entries:
            if d == f:
                effective[c,h] += float(s*r)*products[a,b,e,g]
                count[c,h] += 1
    assert max(count.values()) <= 100
    ma = np.zeros_like(m)
    for (c,h), w in effective.items():
        ma += np.kron(w, t[c,h])
    return m, ma


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source", type=Path, required=True)
    parser.add_argument("--witness", type=Path, required=True)
    parser.add_argument("--rounding-lib", type=Path, required=True)
    parser.add_argument("--verify", action="store_true")
    args = parser.parse_args()
    assert __debug__
    library(args.rounding_lib.resolve())
    sys.path.insert(0, str(args.source.resolve()))
    from PHY050_M7_10_check import ring, verify

    blocks, gram = ring()
    weight = np.array([k.bit_count() for k in range(64)])
    assert not np.any(gram[weight[:,None] != weight])
    if args.verify:
        saved = np.load(args.witness, allow_pickle=False)
        proposal = saved["Y"]
    else:
        proposal = np.zeros((64,64), np.int64)
        for w in range(7):
            ids = np.flatnonzero(weight==w)
            vals, vectors = eigh(gram[np.ix_(ids,ids)])
            proposal[np.ix_(ids,ids)] = np.rint(((vectors/np.sqrt(vals))@vectors.T)*2**DYADIC_BITS)
    assert proposal.dtype==np.int64 and proposal.shape==(64,64)
    assert not np.any(proposal[weight[:,None] != weight])
    t, delta = endpoint_matrices(proposal.astype(object), gram, blocks)
    theta = analytic_guard(delta)
    assert theta < F(1, 100000)
    print(f"exact dyadic isometry error {delta}; polynomial error < {float(theta):.9g}", flush=True)
    m, ma = contractions(t)
    swap = np.arange(4096).reshape(64,64).T.ravel()
    weight = (weight[:,None]+weight).ravel()
    witnesses = {"Y": proposal}
    c0, c1, c2, c3 = map(float, coefficients())
    for k in range(7):
        ids = np.flatnonzero(weight==k)
        M = m[np.ix_(ids,ids)]
        U = ma[np.ix_(ids,ids)] + ma[np.ix_(swap[ids],swap[ids])]
        trial = c1*M + c2*(M@M) + c3*U
        trial.flat[::len(M)+1] += c0
        trial = (trial+trial.T)*0.5
        assert np.isfinite(trial).all() and np.abs(trial).max() < 2.
        K = np.floor(np.ldexp(trial,32)).astype(np.int64)
        K.flat[::len(M)+1] -= len(M)+(theta*2**32).__ceil__()
        expected = comb(10,k-1) if k else 0
        if args.verify:
            b = saved[f"B{k}"]
        else:
            _, vectors = eigh(K.astype(float), driver="evd")
            b = np.rint(vectors*32768).astype(np.int64)
        assert b.dtype==np.int64 and b.shape==K.shape
        neg, margin = verify(K,b)
        assert neg == expected
        witnesses[f"B{k}"] = b
        print(f"weight {k}, dimension {len(K)}, negative {neg}, integer margin {margin}", flush=True)
    if not args.verify:
        np.savez_compressed(args.witness, **witnesses)
    print(f"PASS weighted two-ring gap > {TARGET}", flush=True)


if __name__ == "__main__":
    main()
