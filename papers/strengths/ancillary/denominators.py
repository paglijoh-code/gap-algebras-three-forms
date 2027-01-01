"""Exact calculation 7: the stationary planes at two special diagonal metrics, mod p.
(a) m_7=0: 21 distinct solutions of M X = A(X) R with c != 0, all with invertible Jacobian.
(b) m_1=m_2: 19 such solutions, and on each plane ker(n x .), n = e_1 +- i e_2, a solution of
    d(c - (k/2) det G)=0, c = k det G  (c=C(X), G=X^T M X, unknowns X and k), with c=det G=0
    and invertible 13 x 13 Jacobian.
(c) the closed formula for z on the mixed planes, and its simple pole in (b), over Q."""
from planes import *
rng=random.Random(3)
while True:                                                   # (a)
    m=rng.sample(range(1,400),6)+[0]; mx=[mixed(m,i,6) for i in range(7)]
    if all(mx): break
sol={jac(m,F) for F in coord+[F for q in mx for F in q]}; assert len(sol)==21
print('(a) metric',m,': 21 distinct nonsingular solutions')
third=[next(iter(l-{0,1})) for l in L if {0,1}<=l][0]
while True:                                                   # (b)
    m=rng.sample(range(1,400),6); m=[m[0]]+m; mx=[mixed(m,i,-1) for i in range(7) if i!=third]
    if all(mx): break
sol={jac(m,F) for F in coord+[F for q in mx for F in q]}; assert len(sol)==19
im=sqrt(p-1)
for e in (im,p-im):
    n=[1,e,0,0,0,0,0]
    Ln=mat([[sum(int(C0[i,j,k])*n[i] for i in range(7)) for j in range(7)] for k in range(7)])
    N,rk=Ln.nullspace(); assert rk==3
    sol.add(contact(m,[[int(N[a,b]) for b in range(3)] for a in range(7)]))
assert len(sol)==21; print('(b) metric',m,': 19 nonsingular finite solutions and 2 nonsingular contacts')
u,v,w=sp.symbols('u v w')                                     # (c)
for i in range(7):
    q=pairs(i,-1); c0,c1,c2,c3=signs(q)
    A=sp.Matrix([[-u*c0,c3,c2],[c3,-v*c0,c1],[c2,c1,-w*c0]]); s=A.inv()*sp.Matrix([u*c1,v*c2,w*c3]); X,Y,Z=[1/s[k] for k in range(3)]
    z=(1+u*Y*Z/X)*(1+v*X*Z/Y)*(1+w*X*Y/Z)/(c0+c1*X+c2*Y+c3*Z)**2
    f=((u*v*w-u-v-w+2)**2+4*(u-1)*(v-1)*(w-1))/(4*(u-1)*(v-1)*(w-1))
    assert sp.simplify(z-f)==0 and sp.simplify(sp.limit((u-1)*f,u,1)-(v-1)*(w-1)/4)==0
print('(c) mixed-plane formula and its residue hold')
