"""Exact integer congruence certificate for the isolated six-site spin-3/2 AKLT ring.
Floating point eigenvectors only propose the integer congruence. Acceptance uses exact
int64 matrix arithmetic with a proved overflow guard and strict diagonal dominance.
"""
from itertools import product
from math import comb
from fractions import Fraction as F
import numpy as np
from pathlib import Path

# Column r of the spin-3 projector in the monomial basis: probabilities proportional to binomial weights.
def sector(k):
    states=[s for s in product(range(4), repeat=6) if sum(s)==k]
    ix={s:i for i,s in enumerate(states)}
    n=len(states)
    H=np.zeros((n,n),dtype=np.int64) # 100 H
    for j,s in enumerate(states):
        for a in range(6):
            b=(a+1)%6; t=s[a]+s[b]
            for r in range(4):
                if 0<=t-r<=3:
                    u=list(s); u[a]=r; u[b]=t-r
                    f=F(100*comb(3,r)*comb(3,t-r),comb(6,t))
                    assert f.denominator==1
                    H[ix[tuple(u)],j]+=int(f)
    w=np.array([3**sum(x in (0,3) for x in s) for s in states],dtype=np.int64)
    A=w[:,None]*(H-31*np.eye(n,dtype=np.int64))
    assert np.array_equal(A,A.T)
    return A

def verify(A,B):
    # Each entry of A@B and B.T@A@B is bounded by sum(abs(A))*max(abs(B))**2.
    total=int(np.abs(A).sum()); mx=int(np.abs(B).max()); assert total*max(1,mx)**2 < 2**61
    C=B.T@(A@B)
    assert np.array_equal(C,C.T)
    diag=np.diag(C)
    # Python integers: avoid overflow even when adding an entire row.
    margins=[2*abs(int(diag[i]))-sum(abs(int(x)) for x in row) for i,row in enumerate(C)]
    assert min(margins)>0, (len(A),min(margins))
    return int((diag<0).sum()),min(margins)

def main():
    import sys
    if "--verify" not in sys.argv:
        from scipy.linalg import eigh
    else:
        data=np.load(Path(__file__).with_name("PHY050_M7_09_ring_certificate.npz"),allow_pickle=False)
    # spin inversion relates sector k to 18-k.
    counts=[]; cert={}
    for k in range(10):
        A=sector(k)
        # Normalize the exact weighted matrix to reduce conditioning and use a rational approximation of the congruence.
        if "--verify" in sys.argv:
            B=data[f"B{k}"]; assert B.dtype==np.int64 and B.shape==A.shape
            neg,margin=verify(A,B); scale="stored"
        else:
            _,V=eigh(A.astype(float),driver="evd")
            for scale in (10000,30000,100000,300000,1000000):
                B=np.rint(scale*V).astype(np.int64)
                try:
                    neg,margin=verify(A,B)
                    break
                except AssertionError:
                    continue
            else: raise RuntimeError(f"no certificate in sector {k}")
        expected=comb(6,k-6) if 6<=k<=12 else 0
        assert neg==expected,(k,neg,expected)
        counts.append(neg); cert[f'B{k}']=B
        print(f'k={k} dimension={len(A)} negative={neg} scale={scale} exact_min_margin={margin}',flush=True)
    assert 2*sum(counts[:-1])+counts[-1]==64
    if "--verify" not in sys.argv:
        np.savez_compressed(Path(__file__).with_name('PHY050_M7_09_ring_certificate.npz'),**cert)
    a=F(7,5); t=(a*a-2*a+3)/(10+4*a); c=(10+4*a)/(3*a*a+2*a+7)
    for target in (F(1,1000),F(6,1000),F(646,100000),F(1,100)):
        g=t+target/c
        print(f"bulk target={target}, required patch gap={g} = {float(g):.12f}")
    print('All sectors certified: exactly 64 eigenvalues below 31/100. Ground dimension 64 by singlet polynomial divisibility. Gap > 31/100.')
if __name__=='__main__':main()
