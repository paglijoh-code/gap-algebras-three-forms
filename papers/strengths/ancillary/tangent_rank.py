"""Exact calculation 5b: dim T=14 and dim(T+ZT)>=20 at a point of the pencil of rank.py.
Coefficients of N(x)=sum N_j x^(21-j) and of its 14 derivatives at M0+B, then of x times these."""
import numpy as np, flint
from rank import run
p=268435399
E=run(p,5,only_N=True)
A=E.sum(-1)%p                                   # t=1; rows j=0..21, columns value, 14 derivatives
f=flint.nmod_poly([int(v) for v in A[::-1,0]],p)
assert f.degree()==21 and f.gcd(f.derivative()).degree()==0 and int(f[0])!=0
z=np.zeros((1,15),dtype=np.int64)
J=np.hstack([np.vstack([A,z]),np.vstack([z,A])])
rk=lambda Q: flint.nmod_mat(*Q.shape,[int(v) for v in Q.ravel()],p).rank()
print('ranks',rk(A),rk(J)); assert (rk(A),rk(J))==(15,22)
