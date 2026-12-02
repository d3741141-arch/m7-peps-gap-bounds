import numpy as np
from itertools import product
from math import comb, gcd
from functools import reduce
from scipy.linalg import eigh
from fractions import Fraction as F
from pathlib import Path

def ring():
    # columns are singlet product times residual degree-one monomials
    B=np.zeros((4,4**5,64),dtype=np.int64)
    for j,r in enumerate(product(range(2),repeat=6)):
        for bits in product(range(2),repeat=6):
            s=tuple(r[i]+bits[i]+1-bits[(i-1)%6] for i in range(6))
            n=sum(s[i]*4**(5-i) for i in range(1,6))
            B[s[0],n,j]+=(-1)**sum(bits)
    assert int(np.max(abs(B)))<=2  # all subsequent integer products fit int64
    wr=np.array([3**sum(x in (0,3) for x in s) for s in product(range(4),repeat=5)])
    blocks=np.array([[B[a].T@(wr[:,None]*B[b]) for b in range(4)] for a in range(4)])
    w=[3,1,1,3]
    G=sum(w[a]*blocks[a,a] for a in range(4))
    return blocks,G

def matrices():
    blocks,G=ring(); w=[3,1,1,3]
    # W Q in physical monomial basis, integer scaling 20
    # |blocks| <= 1024*243*4; 256 terms with coefficient <=180 bound assembly below 2^63.
    assert 256*180*(1024*243*4)**2 < 2**63
    C=np.zeros((4096,4096),dtype=np.int64)
    for a,b,c,d in product(range(4),repeat=4):
        if a+c!=b+d: continue
        q=F(20*w[a]*w[c]*comb(3,a)*comb(3,c),comb(6,a+c))
        assert q.denominator==1
        C+=int(q)*np.kron(blocks[a,b],blocks[c,d])
    D=20*np.kron(G,G)
    assert np.array_equal(C,C.T) and np.array_equal(D,D.T)
    return C,D

def verify(A,B):
    # Exact bounds for all partial sums of both matrix multiplications.
    ar=max(sum(abs(int(x)) for x in row) for row in A)
    bm=int(np.max(abs(B)))
    bc=max(sum(abs(int(x)) for x in col) for col in B.T)
    assert ar*bm<2**62
    T=A@B
    tm=int(np.max(abs(T)))
    assert bc*tm<2**62
    M=B.T@T
    assert np.array_equal(M,M.T)
    margins=[2*abs(int(M[i,i]))-sum(abs(int(x)) for x in row) for i,row in enumerate(M)]
    assert min(margins)>0, min(margins)
    return int((np.diag(M)<0).sum()),min(margins)

def main():
    import sys
    check='--verify' in sys.argv
    path=Path(__file__).with_name('PHY050_M7_10_bridge_certificate.npz')
    cert=np.load(path,allow_pickle=False) if check else {}
    C,D=matrices(); print('max',np.max(abs(C)),np.max(abs(D)),flush=True)
    labels=np.array([sum(r) for r in product(range(2),repeat=12)])
    counts=[]
    for k in range(7):
        ix=np.flatnonzero(labels==k); a=C[np.ix_(ix,ix)]; b=D[np.ix_(ix,ix)]
        null=comb(10,k-1) if 1<=k<=11 else 0
        A=5*a-2*b
        if check:
            B=cert[f'B{k}']; assert B.dtype==np.int64 and B.shape==A.shape
            neg,margin=verify(A,B); scale='stored'
        else:
            e=eigh(a.astype(float),b.astype(float),eigvals_only=True,subset_by_index=[null,null])[0]
            print('float gap proposal',k,e,flush=True)
            _,V=eigh(A.astype(float),driver='evd')
            for scale in (1000,3000,10000,30000,100000):
                B=np.rint(scale*V).astype(np.int64)
                try:
                    neg,margin=verify(A,B); break
                except AssertionError as err:
                    print('retry',k,scale,err,flush=True)
            else: raise RuntimeError('no certificate')
            cert[f'B{k}']=B
        assert neg==null,(k,neg,null)
        counts.append(neg)
        print('certified sector',k,len(ix),neg,scale,margin,flush=True)
    assert 2*sum(counts[:-1])+counts[-1]==1024
    if not check: np.savez_compressed(path,**cert)
    # lower bound for a(I-P)+Q from two-projection decomposition
    a=F(31,600); mu=F(2,5); target=F(1,50)
    assert target<a and target*(1+a-target)<a*mu
    print('bridge compressed gap > 2/5; exact nullity 1024; pair weighted gap > 1/50')
if __name__=='__main__':main()
