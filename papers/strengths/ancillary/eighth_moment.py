"""Exact calculation 1: the eighth-moment identity over Q.
Moments are expanded as polynomials and paired by Wick's formula.
Shows U4=(P4-9!! h4(a,b,c))/det lies in Q[P1..P7,Q1..Q6,H'] with nonzero H' coefficient,
and that P1 times the derivative of H along M+tI lies in Q[P1..P7,Q1..Q6]."""
import itertools, random
from fractions import Fraction as Fr
from collections import Counter
import numpy as np, flint
from octonions import C0,R,spin_table
random.seed(20261231)
# --- dimension of G2-invariants on Sym^9(S^2 R^7) by Weyl integration
def invdim(deg):
    sh=[(1,0),(0,1),(1,1)]; w=[(0,0)]+sh+[(-a,-b) for a,b in sh]
    pairs=[(w[i][0]+w[j][0],w[i][1]+w[j][1]) for i in range(7) for j in range(i,7)]
    ser=[Counter() for _ in range(deg+1)]; ser[0][(0,0)]=1
    for v in pairs:
        for n in range(1,deg+1):
            for (a,b),c in list(ser[n-1].items()): ser[n][(a+v[0],b+v[1])]+=c
    num=Counter({(0,0):1})
    for r in sh+[(1,-1),(1,2),(2,1)]:
        new=Counter(num)
        for (a,b),c in num.items(): new[(a-r[0],b-r[1])]-=c
        num=new
    return [sum(c*s[(-a,-b)] for (a,b),c in num.items()) for s in ser]
dims=invdim(9); print('invariant dimensions 0..9',dims); assert dims[9]==77
ctx=flint.fmpz_mpoly_ctx.get(('x',7),'degrevlex'); xs=ctx.gens()
def pf4(J,S):
    a,b,c,d=S; return J[a][b]*J[c][d]-J[a][c]*J[b][d]+J[a][d]*J[b][c]
def dfact(n): return 1 if n<=0 else n*dfact(n-2)
print_c=[]
def sample():
    e=random.sample(range(1,14),7); m=[v*v for v in e]
    s=np.array([random.randint(-3,3) for _ in range(8)],dtype=object); rho=int(s@s)
    if rho==0: return sample()
    T=spin_table(s)                       # C=T/rho
    D=np.prod(np.array(m,dtype=object))
    comp=lambda S: int(np.prod(np.array([m[l] for l in range(7) if l not in S],dtype=object)))
    J=[[sum((int(T[i,a,b])*xs[i] for i in range(7)),ctx.constant(0)) for b in range(7)] for a in range(7)]
    A=sum((comp((a,b))*J[a][b]**2 for a,b in itertools.combinations(range(7),2)),ctx.constant(0))
    B=int(D)*sum((comp(S)*pf4(J,S)**2 for S in itertools.combinations(range(7),4)),ctx.constant(0))
    n2=sum((x*x for x in xs),ctx.constant(0)); q=sum((m[i]*xs[i]**2 for i in range(7)),ctx.constant(0))
    E=int(D)**2*rho**6*n2**2*q
    # exact check of the three symmetric functions: L = sqrt(D) J/(e_a e_b) is a rational skew matrix
    # with characteristic polynomial y(y^2+nu1)(y^2+nu2)(y^2+nu3)
    pt=[random.randint(-3,3) for _ in range(7)]; root=int(np.prod(np.array(e,dtype=object))); assert root**2==int(D)
    L=flint.fmpq_mat([[flint.fmpq(root*int(J[a][b](*pt)),e[a]*e[b]) for b in range(7)] for a in range(7)])
    cp=L.charpoly(); assert [cp[k] for k in (6,4,2,0)]==[0]*4
    assert [cp[5],cp[3],cp[1]]==[flint.fmpq(int(Z(*pt))) for Z in (A,B,E)]
    h4=A**4-3*A**2*B+B**2+2*A*E           # carries rho^8
    P4=Fr(0)
    for mon,c in h4.terms():
        if any(k%2 for k in mon): continue
        t=Fr(int(c))
        for k,mi in zip(map(int,mon),m): t*=Fr(dfact(k-1),mi**(k//2))
        P4+=t
    P4/=rho**8
    # spin side
    S=np.zeros((8,8),dtype=object)
    for t in itertools.combinations(range(7),3):
        S=S+int(np.prod(np.array([e[l] for l in range(7) if l not in t],dtype=object)))*int(T[t])*(R[t[0]]@R[t[1]]@R[t[2]]).astype(object)
    S2=S.dot(S); tr=lambda Z:int(np.trace(Z))
    a=Fr(tr(S2),8*rho**2); b=(Fr(tr(S2.dot(S2)),8*rho**4)-a*a)/4; c=Fr(tr(S2.dot(S)),48*rho**3)**2
    # invariants
    d=m; C2=lambda i,j,k: int(T[i,j,k])**2
    K=np.array([[Fr(sum(d[a]*d[b]*int(T[i,a,b])*int(T[j,a,b]) for a in range(7) for b in range(a)),rho**2) for j in range(7)] for i in range(7)],dtype=object)
    # the three functions of the paper: Z(M) (calligraphic), tr(adj(M)K), e_6(M)^2
    nn=sum((Fr(comp(S)*C2(*S),rho**2) for S in itertools.combinations(range(7),3)),Fr(0)); bt=sum(comp((i,))*K[i,i] for i in range(7))
    e6=sum(comp((i,)) for i in range(7))
    assert a==nn and b==bt+6*int(D)*sum(d) , (a,nn,b,bt)   # b from the spin trace differs by 6 det(M) tr(M)
    print_c.append(c==Fr(e6)**2)
    U4=(P4-945*(nn**4-3*nn*nn*bt+bt*bt+2*nn*e6**2))/int(D)
    P=[sum(v**j for v in d) for j in range(1,8)]; Q=[sum(d[i]**j*K[i,i] for i in range(7)) for j in range(1,7)]
    Ti=[Fr(sum(d[a]*d[b]*(d[a]+d[b])*C2(i,a,b) for a in range(7) for b in range(a)),rho**2) for i in range(7)]
    H=sum(comp((i,j))*(K[i,j]**2-K[i,i]*K[j,j]) for i in range(7) for j in range(i))-3*sum(comp((i,))*Ti[i] for i in range(7))
    def Hat(t):                            # H(M+tI), everything recomputed from the shifted spectrum
        d=[v+t for v in m]; co=lambda S: np.prod(np.array([d[l] for l in range(7) if l not in S],dtype=object))
        k=[[Fr(sum(d[a]*d[b]*int(T[i,a,b])*int(T[j,a,b]) for a in range(7) for b in range(a)),rho**2) for j in range(7)] for i in range(7)]
        tt=[Fr(sum(d[a]*d[b]*(d[a]+d[b])*C2(i,a,b) for a in range(7) for b in range(a)),rho**2) for i in range(7)]
        return sum(co((i,j))*(k[i][j]**2-k[i][i]*k[j][j]) for i in range(7) for j in range(i))-3*sum(co((i,))*tt[i] for i in range(7))
    assert Hat(0)==H
    # derivative at 0 of a polynomial of degree at most 9, exactly, from the values at -5..5
    dH=sum((Hat(t)*Fr(int(np.prod([-u for u in range(-5,6) if u not in (0,t)])),int(np.prod([t-u for u in range(-5,6) if u!=t]))) for t in range(-5,6) if t),Fr(0))
    dH+=H*sum(Fr(1,-u) for u in range(-5,6) if u)
    ex=[]                                  # (weight, value)
    KK=lambda p,q: sum(d[i]**p*d[j]**q*K[i,j]**2 for i in range(7) for j in range(7))
    for p in range(6):
        for q_ in range(p,6-p): ex.append((4+p+q_,KK(p,q_)))
    for p,q_,r_ in itertools.combinations_with_replacement(range(1,8),3):
        if p+q_+r_<=9: ex.append((p+q_+r_,Fr(sum(d[i]**p*d[j]**q_*d[k]**r_*C2(i,j,k) for i in range(7) for j in range(7) for k in range(7) if len({i,j,k})==3),rho**2)))
    k3=sum(K[i,j]*K[j,k]*K[k,i] for i in range(7) for j in range(7) for k in range(7)); ex.append((6,k3))
    for p in (1,2,3): ex.append((6+p,sum(d[i]**p*K[i,j]*K[j,k]*K[k,i] for i in range(7) for j in range(7) for k in range(7))))
    return U4,P,Q,H,ex,dH
W=list(range(1,8))+[j+2 for j in range(1,7)]
def monos(w,k=0):
    if w==0: yield (); return
    for i in range(k,13):
        if W[i]<=w:
            for r in monos(w-W[i],i): yield (i,)+r
M9=list(monos(9)); print('monomials of weight 9 without H\'',len(M9)); assert len(M9)==67
N=100; rows=[];rhs=[];big=[];der=[]
for _ in range(N):
    U,P,Q,H,ex,dH=sample(); g=P+Q
    def pr(m):
        v=Fr(1)
        for i in m: v*=g[i]
        return v
    row=[pr(m) for m in M9]+[H]; rows.append(row); rhs.append(U); der.append(P[0]*dH)
    big.append(row+[v*pr(m) for w,v in ex for m in monos(9-w)])
print('spin expression for e_6^2 agrees:',all(print_c))
p=2**61-1
def red(v): v=Fr(v); return v.numerator%p*pow(v.denominator,-1,p)%p
rk=flint.nmod_mat(N,len(big[0]),[red(v) for r in big for v in r],p).rank(); print('rank of all invariants on',N,'rows:',rk,'of',len(big[0]),'columns')
assert rk==77                              # equals the full dimension: evaluation is injective on degree 9
Q_=lambda v: flint.fmpq(Fr(v).numerator,Fr(v).denominator)
V=flint.fmpq_mat([[Q_(v) for v in r] for r in rows]); assert V.rank()==68
aug=flint.fmpq_mat([[Q_(v) for v in r]+[Q_(u)] for r,u in zip(rows,rhs)]); assert aug.rank()==68
rr=aug.rref()[0]; coef=[rr[i,68] for i in range(68)]
print('exact identity holds; coefficient of H\' =',coef[67],'; lcm of denominators',max(int(c.q) for c in coef)); assert coef[67]!=0
aug=flint.fmpq_mat([[Q_(v) for v in r]+[Q_(u)] for r,u in zip(rows,der)]); assert aug.rank()==68
rr=aug.rref()[0]; assert rr[67,68]==0
print('P1*(d/dt)H(M+tI) is a polynomial in P1..P7,Q1..Q6 (coefficient of H =',rr[67,68],')')
low=[sum(1 for _ in monos(w)) for w in range(6)]; print('monomial counts, weights 0..5',low); assert low==dims[:6]
