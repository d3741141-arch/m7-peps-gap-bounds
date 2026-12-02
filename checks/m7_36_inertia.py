"""Build and certify a pure-spin or fixed-magnetization five-ring block.

The final test uses IEEE-754 binary64 BLAS with round-to-nearest and no
reduced-precision products or accumulators. The numerical factorization
only proposes a binary64 matrix that the final test interprets as dyadic.
"""

import argparse
import ctypes
from itertools import combinations, product
import math
from pathlib import Path
import sys
import time

import numpy as np
from scipy.linalg import eigh
from scipy.linalg.lapack import get_lapack_funcs


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


def storage(directory, name, shape, dtype=np.int64, order="C"):
    return np.lib.format.open_memmap(directory / f"{name}.npy", mode="w+", dtype=dtype,
                                     shape=shape, fortran_order=order == "F")


def library(path):
    lib = ctypes.CDLL(str(path))
    lib.m7_rounding_mode_supported.argtypes = []
    lib.m7_rounding_mode_supported.restype = ctypes.c_int
    require(lib.m7_rounding_mode_supported() == 1, "IEEE-754 round-to-nearest required")
    i64 = np.ctypeslib.ndpointer(dtype=np.int64, flags="C_CONTIGUOUS")
    i32 = np.ctypeslib.ndpointer(dtype=np.int32, flags="C_CONTIGUOUS")
    i = ctypes.c_int
    lib.m7_gram.argtypes = [i64, i64, i64, i64, i, i, i, i64]
    for kernel in (lib.m7_left_congruence, lib.m7_right_congruence):
        kernel.argtypes = [i64, i32, i64, i, i, i, i, i64]
        kernel.restype = None
    lib.m7_gram.restype = None
    return lib


def source_data(j, weight):
    from PHY050_M7_11_check import ring_gram, positive_definite
    from PHY050_M7_13_check import BASE, LEFT, RIGHT, basis
    from PHY050_M7_15_check import ballot, free_order

    perm = tuple((3-i) % 6 if i < 6 else 6*(5-i//6)+i % 6 for i in range(30))
    require(all(perm[perm[i]] == i for i in range(30)), "reflection is not involutory")
    require({tuple(sorted((perm[a], perm[b]))) for a, b in BASE} == set(BASE), "base reflection")
    require(sum(perm[a] > perm[b] for a, b in BASE) % 2 == 0, "base orientation")
    require({(perm[a], perm[b]) for a, b in LEFT} == set(RIGHT), "left orientation")

    free = [i for i in range(30) if all(i not in e for e in BASE + LEFT + RIGHT)]
    cycles = sum(i < perm[i] for i in free)
    fixed = len(free) - 2 * cycles
    require(set(free) == {perm[i] for i in free}, "common reflection")

    def choose(n, k):
        return math.comb(n, k) if 0 <= k <= n else 0

    def trace(k):
        return sum(choose(cycles, a) * choose(fixed, k - 2*a) for a in range(cycles+1))

    common = choose(18, 9-j) - (0 if weight else choose(18, 8-j))
    signed = trace(9-j) - (0 if weight else trace(8-j))
    require((common + signed) % 2 == 0 and common >= abs(signed), "parity counts")

    gram = np.asarray(ring_gram(), dtype=np.int64)
    require(np.all(gram % 2 == 0), "ring Gram divisibility")
    gram //= 2
    positive_definite(gram.tolist())
    weights = np.asarray([i.bit_count() for i in range(64)])
    require(not np.any(gram[weights[:, None] != weights]), "ring weight symmetry")
    up = np.zeros_like(gram)
    for bits in range(64):
        for k in range(6):
            if bits & (1 << k):
                up[bits ^ (1 << k), bits] = 1
    require(np.array_equal(up @ gram, gram @ up), "ring raising symmetry")
    reflection = [sum(1 << (5-perm[i]) for i in range(6) if bits & (1 << (5-i)))
                  for bits in range(64)]
    require(np.array_equal(gram, gram[np.ix_(reflection, reflection)]), "ring reflection")

    down, left, sign = basis(BASE + LEFT, j)
    other, right, rsign = basis(BASE + RIGHT, j)
    lookup = {row: i for i, row in enumerate(other)}
    reflected = [lookup[tuple(sorted(perm[i] for i in state))] for state in down]
    require(np.array_equal(sign, rsign), "singlet coefficient convention")
    right = np.ascontiguousarray(right[reflected])
    require(int(np.abs(gram).max())**5 * len(sign)**2 < 2**63, "raw Gram int64 bound")
    require(len(down) == choose(22, 11-j), "weight dimension")
    highest = None
    if not weight:
        highest, _, _ = ballot(free_order(BASE + LEFT, RIGHT), j, down)
        count = 2**(11-j)
        require(np.all(np.diff(highest.indptr) == count) and np.all(abs(highest.data) == 1),
                "highest-weight coefficient bound")
        require(highest.shape[1] == len(down)-choose(22, 10-j), "highest-weight dimension")
    dimension = len(down) if weight else highest.shape[1]
    print(f"{'weight' if weight else 'pure spin'} {j}: dimension {dimension}, "
          f"common even {(common+signed)//2}, odd {(common-signed)//2}", flush=True)
    # Keep the Common-space count derivation independent of any matrix factorization.
    return gram, left, right, sign, highest, ((common+signed)//2, (common-signed)//2)


def check_common_in_weight(a, c, magnetization):
    from PHY050_M7_13_check import BASE, LEFT, RIGHT

    used = {i for edge in BASE + LEFT for i in edge}
    free = sorted(set(range(30)) - used)
    right = {i for edge in RIGHT for i in edge}
    common = list(combinations(sorted(set(free) - right), 9-magnetization)) if magnetization <= 9 else []
    if not common:
        return
    lookup = {state: i for i, state in enumerate(combinations(free, 11-magnetization))}
    common_lookup = {state: i for i, state in enumerate(common)}
    perm = tuple((3-i) % 6 if i < 6 else 6*(5-i//6)+i % 6 for i in range(30))
    reflected = [common_lookup[tuple(sorted(perm[i] for i in state))] for state in common]
    columns = []
    for flips in product((0, 1), repeat=2):
        down = tuple(edge[k] for edge, k in zip(RIGHT, flips))
        columns.append([lookup[tuple(sorted((*state, *down)))] for state in common])
    columns = np.asarray(columns)
    require(len(np.unique(columns)) == columns.size, "independent common-space columns")
    require(max(maxabs(a), maxabs(c)) * 4 < 2**63, "common-space int64 bound")
    for lo, hi in blocks(len(a)):
        ax = a[lo:hi]
        cx = c[lo:hi]
        v = ax[:, columns[0]] - ax[:, columns[1]] - ax[:, columns[2]] + ax[:, columns[3]]
        w = cx[:, columns[0]] - cx[:, columns[1]] - cx[:, columns[2]] + cx[:, columns[3]]
        require(np.array_equal(w, v[:, reflected]), "C Z = A Z R identity")
    print(f"Exact C Z = A Z R matched for all {len(common)} independent common columns", flush=True)


def build(lib, directory, tag, gram, left, right, sign, highest, threads):
    n = len(left)
    raw = storage(directory, tag if highest is None else f"{tag}_weight", (n, n))
    lib.m7_gram(gram, left, right, sign, n, len(sign), threads, raw)
    print(f"{tag} weight Gram assembled", flush=True)
    raw_max = 0
    for i in range(0, n, 128):
        require(np.array_equal(raw[i:i+128], raw[:, i:i+128].T), f"{tag} symmetry")
        raw_max = max(raw_max, maxabs(raw[i:i+128]))
    if highest is None:
        raw.flush()
        return raw
    d = highest.shape[1]
    count = int(highest.indptr[1])
    require(raw_max * count < 2**63, "left congruence int64 bound")
    middle = storage(directory, f"{tag}_left", (d, n))
    lib.m7_left_congruence(raw, highest.indices, highest.data, n, d, count, threads, middle)
    del raw
    (directory / f"{tag}_weight.npy").unlink()
    require(max(maxabs(middle[lo:hi]) for lo, hi in blocks(d)) * count < 2**63,
            "right congruence int64 bound")
    matrix = storage(directory, tag, (d, d))
    lib.m7_right_congruence(middle, highest.indices, highest.data, n, d, count, threads, matrix)
    del middle
    (directory / f"{tag}_left.npy").unlink()
    matrix.flush()
    print(f"{tag} pure Gram assembled", flush=True)
    return matrix


def proposal(matrix, expected, shift):
    from scipy.linalg._decomp_ldl import _ldl_sanitize_ipiv, _ldl_construct_tri_factor

    diagonal = np.diag_indices(len(matrix))
    matrix[diagonal] -= shift
    sytrf, query = get_lapack_funcs(("sytrf", "sytrf_lwork"), (matrix,))
    size, info = query(len(matrix), lower=True)
    require(info == 0, "LAPACK workspace query")
    z, piv, info = sytrf(matrix, lwork=int(size), lower=True, overwrite_a=True)
    require(info == 0, f"LAPACK factorization status {info}")
    print("LAPACK factors proposed", flush=True)
    swaps, types = _ldl_sanitize_ipiv(piv, lower=True)
    values = z[diagonal].copy()
    off_diagonal = z[np.arange(1, len(z)), np.arange(len(z)-1)].copy()
    for i in range(len(z)):
        z[:i, i] = 0
        z[i, i] = 1
        if types[i] == 2:
            z[i+1, i] = 0
    z, _ = _ldl_construct_tri_factor(z, swaps, types, lower=True)
    sign = np.empty(len(z), np.float64)
    i = 0
    while i < len(z):
        if types[i] == 2:
            vals, vectors = eigh([[values[i], off_diagonal[i]], [off_diagonal[i], values[i+1]]])
            z[:, i:i+2] = (z[:, i:i+2] @ vectors) * np.sqrt(abs(vals))
            sign[i:i+2] = np.sign(vals)
            i += 2
        else:
            value = values[i]
            sign[i] = np.sign(value)
            z[:, i] *= math.sqrt(abs(value))
            i += 1
    actual = np.count_nonzero(sign == -1)
    require(np.all(abs(sign) == 1) and actual == expected,
            f"proposal inertia {actual}, expected {expected}, shift {shift}")
    return z, sign


def maxabs(matrix):
    return max(abs(int(matrix.min())), abs(int(matrix.max())))


def blocks(n, size=128):
    for lo in range(0, n, size):
        yield lo, min(n, lo + size)


def threshold_rows(a, c, p, q, sign, divisor, lo, hi):
    k = (p*a[lo:hi] + sign*q*c[lo:hi]) // divisor
    if divisor > 1:
        k[np.arange(hi-lo), np.arange(lo, hi)] -= len(a)
    return k


def verify(a, c, p, q, direction, divisor, z, signs, expected):
    n = len(a)
    require(z.shape == (n, n) and z.dtype == np.float64 and signs.shape == (n,), "factor shape")
    require(np.all(abs(signs) == 1) and np.count_nonzero(signs == -1) == expected, "signed rank")
    norm_square = 0.0
    for lo, hi in blocks(n):
        # The conservative factor of two covers both square and sum rounding.
        norm_square = max(norm_square, np.square(z[lo:hi]).sum(axis=1).max())
        require(np.isfinite(z[lo:hi]).all(), "nonfinite factor")
    require(math.isfinite(norm_square) and 4*n+32 < 2**26, "rounding model range")
    norm_bound = 2**(math.frexp(max(1., norm_square))[1]+1)
    print(f"direction {direction:+d}: signed rank {expected}; checking residual", flush=True)
    unit = 2.0**-53
    margin = math.inf
    min_observed = math.inf
    for lo, hi in blocks(n, 512):
        k = threshold_rows(a, c, p, q, direction, divisor, lo, hi)
        absk = maxabs(k)
        require(absk < 2**53, "threshold conversion must be exact")
        r = k.astype(np.float64) - ((z[lo:hi]*signs) @ z.T)
        require(np.isfinite(r).all(), "nonfinite residual")
        diag = r[np.arange(hi-lo), np.arange(lo, hi)].copy()
        r[np.arange(hi-lo), np.arange(lo, hi)] = 0
        off = np.abs(r).sum(axis=1)
        # Express both bounds with generous powers of two. The derivation,
        # including the handling of possible underflow, is given in the note.
        scale = 2**math.frexp(float(max(norm_bound, absk, 1)))[1]
        entry_error = (4*n+32)*unit*scale
        guards = n*entry_error + (4*n+32)*unit*off
        observed = diag - off
        proved = observed - 2*guards
        margin = min(margin, float(proved.min()))
        min_observed = min(min_observed, float(observed.min()))
        if hi % 4096 == 0:
            print(f"  checked {hi}/{n} residual rows", flush=True)
    print(f"direction {direction:+d}: residual DD margin {min_observed:.9g}; "
          f"rounding-screened margin {margin:.9g}; row-norm-square bound {norm_bound}", flush=True)
    require(margin > 0, "rounding-screened diagonal dominance did not pass")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source", type=Path, required=True, help="unpacked original core")
    parser.add_argument("--directory", type=Path, required=True, help="local scratch and witnesses")
    parser.add_argument("--lib", type=Path, required=True, help="compiled m7_36_gram shared library")
    parser.add_argument("--spin", type=int, default=6, choices=range(6, 12))
    parser.add_argument("--weight", action="store_true", help="certify all pure spins >= --spin together")
    parser.add_argument("--threads", type=int, default=4)
    parser.add_argument("--p", type=int, default=19)
    parser.add_argument("--q", type=int, default=126)
    parser.add_argument("--shift", type=float, default=1000)
    parser.add_argument("--sign", type=int, choices=[-1, 1])
    parser.add_argument("--cached", action="store_true")
    parser.add_argument("--verify", action="store_true")
    parser.add_argument("--crosscheck", action="store_true", help="check exact common embedding in a weight block")
    args = parser.parse_args()
    require(__debug__, "keep assertions enabled for the inherited highest-weight construction")
    require(args.threads > 0 and 0 < args.p < args.q and args.shift > 0, "invalid arguments")
    sys.path.insert(0, str(args.source.resolve()))
    directory = args.directory.resolve()
    directory.mkdir(parents=True, exist_ok=True)
    clock = time.monotonic()
    gram, left, right, signs, highest, (even, odd) = source_data(args.spin, args.weight)
    lib = library(args.lib.resolve())
    if args.cached:
        a, c = [np.load(directory / f"{tag}.npy", mmap_mode="r", allow_pickle=False) for tag in ("A", "C")]
    else:
        a = build(lib, directory, "A", gram, left, left, signs, highest, args.threads)
        c = build(lib, directory, "C", gram, left, right, signs, highest, args.threads)
    n = len(left) if args.weight else highest.shape[1]
    require(a.shape == c.shape == (n, n) and a.dtype == c.dtype == np.int64, "cached matrices")
    if args.crosscheck:
        require(args.weight, "common-embedding cross-check uses weight coordinates")
        check_common_in_weight(a, c, args.spin)
    reference = args.source / "PHY050_M7_17_j6_rows.npz"
    if args.spin == 6 and not args.weight and reference.is_file():
        with np.load(reference, allow_pickle=False) as old:
            require(np.array_equal(a[old["rows"]], old["A"])
                    and np.array_equal(c[old["rows"]], old["C"]),
                    "exact row comparison with the prior assembly")
        print("Four complete prior rows agree for both A and C", flush=True)
    rawmax = 0
    for lo, hi in blocks(n):
        rawmax = max(rawmax, maxabs(a[lo:hi]), maxabs(c[lo:hi]))
    bound = (args.p + args.q) * rawmax
    require(bound < 2**63, "threshold int64 bound")
    divisor = max(1, bound // (2**42))
    print(f"Threshold raw bound {bound}, divisor {divisor}; elapsed {time.monotonic()-clock:.2f}s", flush=True)
    for direction, expected in ((1, odd), (-1, even)):
        if args.sign is not None and direction != args.sign:
            continue
        tag = f"j{args.spin}_{args.p}_{args.q}_{direction:+d}"
        if args.verify:
            z = np.load(directory / f"{tag}_Z.npy", mmap_mode="r", allow_pickle=False)
            s = np.load(directory / f"{tag}_signs.npy", allow_pickle=False)
        else:
            k = np.empty((n, n), dtype=np.float64, order="F")
            for lo, hi in blocks(n):
                k[lo:hi] = threshold_rows(a, c, args.p, args.q, direction, divisor, lo, hi)
            z, s = proposal(k, expected, args.shift)
            del k
        verify(a, c, args.p, args.q, direction, divisor, z, s, expected)
        if not args.verify:
            np.save(directory / f"{tag}_Z.npy", z, allow_pickle=False)
            np.save(directory / f"{tag}_signs.npy", s, allow_pickle=False)
        del z, s
        print(f"PASS spin {args.spin} direction {direction:+d}, elapsed {time.monotonic()-clock:.2f}s", flush=True)


if __name__ == "__main__":
    main()
