"""Octonion multiplication table, right multiplications and the table of a spinor."""
import numpy as np, itertools
LINES=[(0,1,2),(0,3,4),(0,6,5),(1,3,5),(1,4,6),(2,3,6),(2,5,4)]
def table():
    C=np.zeros((7,7,7),dtype=np.int64)
    for l in LINES:
        for p in itertools.permutations(range(3)):
            s=(-1)**sum(p[i]>p[j] for i in range(3) for j in range(i+1,3))   # sign of the permutation
            C[l[p[0]],l[p[1]],l[p[2]]]=s
    return C
C0=table()
# x*(x*y) = -|x|^2 y + <x,y> x  : verifies that this is an octonion table
_=np.einsum('iab,jbc->ijac',C0,C0); _=_+_.transpose(1,0,2,3)
I=np.eye(7,dtype=np.int64)
assert np.array_equal(_, -2*np.einsum('ij,ac->ijac',I,I)+np.einsum('ia,jc->ijac',I,I)+np.einsum('ja,ic->ijac',I,I))
def gammas():
    R=np.zeros((7,8,8),dtype=np.int64)
    for i in range(7):
        R[i,1+i,0]=1; R[i,0,1+i]=-1
        R[i,1:,1:]=C0[i].T            # e_i e_b = sum_c C_ibc e_c
    for i in range(7):
        for j in range(7):
            assert np.array_equal(R[i]@R[j]+R[j]@R[i], -2*(i==j)*np.eye(8,dtype=np.int64))
    return R
R=gammas()
RRR=np.zeros((7,7,7,8,8),dtype=np.int64)
for i,j,k in itertools.permutations(range(7),3): RRR[i,j,k]=R[i]@R[j]@R[k]
def spin_table(s):
    """rho*C for spinor s (any numeric type)"""
    return np.einsum('a,ijkab,b->ijk',s,RRR,s)
t=spin_table(np.array([1,0,0,0,0,0,0,0])); assert np.array_equal(abs(t),abs(C0)); SGN=1 if np.array_equal(t,C0) else -1
assert np.array_equal(SGN*t,C0)
