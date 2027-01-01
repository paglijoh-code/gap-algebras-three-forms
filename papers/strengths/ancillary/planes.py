"""The explicit stationary planes at a diagonal metric, and Jacobian tests modulo p."""
import itertools, random, flint, sympy as sp
from octonions import C0, LINES
p=998244353; assert p%4==1
inv=lambda a: pow(a%p,-1,p)
def sqrt(a):
    f=flint.nmod_poly([-a%p,0,1],p).factor()[1]
    return None if len(f)<2 and a%p else int(-f[0][0][0])%p
L={frozenset(l) for l in LINES}
def pairs(i,low):
    """Three pairs of axes on the lines through i; the even choices span lines avoiding i.
    The axis `low` (if present) is put second in its pair."""
    prs=[tuple(sorted(l-{i})) for l in L if i in l]
    for fl in itertools.product((0,1),repeat=3):
        q=[a[::-1] if f else a for a,f in zip(prs,fl)]
        if frozenset(a[0] for a in q) in L and all(a[0]!=low for a in q): return q
def signs(q):
    c=lambda u,v,w:int(C0[q[0][u],q[1][v],q[2][w]])
    return c(0,0,0),c(0,1,1),c(1,0,1),c(1,1,0)
def mixed(m,i,low):
    q=pairs(i,low); c0,c1,c2,c3=signs(q); mu=[m[a[1]]*inv(m[a[0]])%p for a in q]
    A=flint.nmod_mat(3,3,[v%p for v in (-mu[0]*c0,c3,c2,c3,-mu[1]*c0,c1,c2,c1,-mu[2]*c0)],p)
    s=A.inv()*flint.nmod_mat(3,1,[v%p for v in (mu[0]*c1,mu[1]*c2,mu[2]*c3)],p)
    X,Y,Z=[inv(int(s[k,0])) for k in range(3)]; t=sqrt(Y*Z*inv(X)%p)
    if t is None: return None
    out=[]
    for t1 in (t,p-t):
        F=[[0]*3 for _ in range(7)]
        for k,v in enumerate((t1,Z*inv(t1)%p,Y*inv(t1)%p)): F[q[k][0]][k]=1; F[q[k][1]][k]=v
        out.append(F)
    return out
def A_(U,V):
    out=[[0]*3 for _ in range(7)]
    for l in LINES:
        for a,b,c in itertools.permutations(l):
            for k in range(3): out[a][k]+=int(C0[a,b,c])*U[b][(k+1)%3]*V[c][(k+2)%3]
    return [[v%p for v in r] for r in out]
mat=lambda P: flint.nmod_mat(len(P),len(P[0]),[v%p for r in P for v in r],p)
tol=lambda P: [[int(P[i,j]) for j in range(P.ncols())] for i in range(P.nrows())]
def normal(F):
    for S in itertools.combinations(range(7),3):
        d=mat([F[r] for r in S])
        if int(d.det()): return tol(mat(F)*d.inv()),[r for r in range(7) if r not in S]
def solve_right(P,Q):
    """R with P R = Q, P of full column rank"""
    for S in itertools.combinations(range(7),3):
        d=mat([P[r] for r in S])
        if int(d.det()):
            R=d.inv()*mat([Q[r] for r in S]); assert mat(P)*R==mat(Q); return R
    raise AssertionError
def jac(m,F):
    X,free=normal(F); A=A_(X,X); assert sum(X[i][0]*A[i][0] for i in range(7))%p   # c != 0
    M=mat([[m[i] if i==j else 0 for j in range(7)] for i in range(7)]); MX=M*mat(X)
    R=solve_right(A,tol(MX))
    cols=[]
    for r in free:
        for k in range(3):
            E=[[int((a,b)==(r,k)) for b in range(3)] for a in range(7)]
            dA=mat(A_(E,X))+mat(A_(X,E))
            cols.append(M*mat(E)-dA*R)
    for r in range(3):
        for k in range(3):
            E=mat([[int((a,b)==(r,k)) for b in range(3)] for a in range(3)]); cols.append(mat(A)*E)
    J=mat([[int(c[i,j]) for i in range(7) for j in range(3)] for c in cols]); assert int(J.det())!=0
    return tuple(map(tuple,X))
def contact(m,F):
    X,free=normal(F); var=[(r,k) for r in free for k in range(3)]; h=inv(2)
    def val(sh):
        Y=[r[:] for r in X]
        for (r,k),d in sh: Y[r][k]+=d
        A=A_(Y,Y); G=mat([[sum(m[i]*Y[i][a]*Y[i][b] for i in range(7)) for b in range(3)] for a in range(3)])
        return sum(Y[i][0]*A[i][0] for i in range(7))%p,int(G.det())
    def d1(a): return [(x-y)*h%p for x,y in zip(val([(a,1)]),val([(a,-1)]))]
    def d2(a,b):
        if a==b: return [(x+y-2*w)%p for x,y,w in zip(val([(a,1)]),val([(a,-1)]),val([]))]
        q=[val([(a,s),(b,t)]) for s in (1,-1) for t in (1,-1)]
        return [(q[0][k]-q[1][k]-q[2][k]+q[3][k])*inv(4)%p for k in (0,1)]
    assert val([])==(0,0); g=[d1(a) for a in var]
    a=next(i for i in range(12) if g[i][1]); k=2*g[a][0]*inv(g[a][1])%p; assert k
    assert all((x-k*h*y)%p==0 for x,y in g)
    J=[[ (lambda q:(q[0]-k*h*q[1])%p)(d2(a,b)) for b in var]+[-h*g[i][1]%p] for i,a in enumerate(var)]
    J.append([(x-k*y)%p for x,y in g]+[0]); assert int(mat(J).det())!=0
    return tuple(map(tuple,X))
coord=[[[int(a==l[k]) for k in range(3)] for a in range(7)] for l in LINES]   # coordinate planes
