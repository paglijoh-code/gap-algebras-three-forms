"""Exact calculation 8: the diagonal metrics N + (0,99,202,501,608,696,802).
For N=10000 the seven coordinate planes and the two mixed planes of each axis are real, simple and
distinct, with fourteen distinct values z (one per line, one per axis).
For N=1000 there are again 21 simple planes, but exactly one pair of mixed planes is not real."""
from fractions import Fraction as Fr
from planes import *
import planes
def run(N):
    m=[N+d for d in (0,99,202,501,608,696,802)]
    levels=[Fr(m[a]*m[b]*m[c]) for a,b,c in LINES]; real=7
    for i in range(7):
        q=pairs(i,-1); c0,c1,c2,c3=signs(q); u=[Fr(m[a[1]],m[a[0]]) for a in q]
        # for columns e_b + t_k e_b', M X = A(X) R is linear in the reciprocals of X=t2 t3, Y=t1 t3, Z=t1 t2
        A=sp.Matrix([[-u[0]*c0,c3,c2],[c3,-u[1]*c0,c1],[c2,c1,-u[2]*c0]]).applyfunc(lambda x: sp.Rational(Fr(x).numerator,Fr(x).denominator))
        s=A.inv()*sp.Matrix([sp.Rational(x.numerator,x.denominator) for x in (u[0]*c1,u[1]*c2,u[2]*c3)])
        X,Y,Z=[1/Fr(int(v.p),int(v.q)) for v in s]
        T=(Y*Z/X,X*Z/Y,X*Y/Z)                                     # the squares t_k^2
        assert all(t>0 for t in T) or all(t<0 for t in T); real+=2*(T[0]>0)
        g=[v-1 for v in u]; e2=g[0]*g[1]+g[0]*g[2]+g[1]*g[2]; e3=g[0]*g[1]*g[2]; b=m[q[0][0]]*m[q[1][0]]*m[q[2][0]]
        z=b*(1+(e2+e3)**2/(4*e3))
        assert z==b*(1+u[0]*T[0])*(1+u[1]*T[1])*(1+u[2]*T[2])/(c0+c1*X+c2*Y+c3*Z)**2 and z>0
        levels.append(z)
    assert len(set(levels))==14
    for cand in range(10**6+1,10**7,4):                           # a prime where all the square roots exist
        if not sp.isprime(cand): continue
        planes.p=cand; mx=[mixed(m,i,-1) for i in range(7)]
        if all(mx): break
    assert len({jac(m,F) for F in coord+[F for q in mx for F in q]})==21
    print('N =',N,': 21 distinct simple planes,',real,'of them real, 14 distinct values; Jacobians nonzero modulo',planes.p)
    return real
assert run(10000)==21
assert run(1000)==19
