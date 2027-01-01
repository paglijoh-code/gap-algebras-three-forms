"""Exact calculation 3: rank of the 21 reciprocal strengths.
N_j=disc(M) e_j(z), z=det(X^T M X)/C(X)^2 at the 21 stationary planes.  Two 15x15 minors
[N_j, d_{H_1}N_j..d_{H_14}N_j] on a line M0+tB: degrees 931, 1225, gcd degree 56.
The 21 stationary planes at a diagonal M0 are followed as power series in t, mod p."""
import sys, itertools, numpy as np, flint
from octonions import C0, LINES
C=C0.astype(np.int64)
def run(p,seed,ORD=108,series_only=False,Bfix=None,only_N=False):
    rng=np.random.default_rng(seed); inv=lambda k:pow(int(k)%p,-1,p)
    def sqrt(a):
        a%=p
        if pow(a,(p-1)//2,p)!=1: return None
        assert p%4==3; return pow(a,(p+1)//4,p)
    lineset={frozenset(l) for l in LINES}
    def mixed(m,i):
        prs=[tuple(sorted(l-{i})) for l in lineset if i in l]
        # name coordinates so lines avoiding i are the even choices
        for flips in itertools.product((0,1),repeat=3):
            q=[pr[::-1] if f else pr for pr,f in zip(prs,flips)]
            if frozenset(a[0] for a in q) in lineset: break
        c=lambda u,v,w:int(C[q[0][u],q[1][v],q[2][w]])
        c0,c1,c2,c3=c(0,0,0),c(0,1,1),c(1,0,1),c(1,1,0); assert c0*c1*c2*c3!=0
        mu=[m[a[1]]*inv(m[a[0]])%p for a in q]
        A=flint.nmod_mat(3,3,[int(v)%p for v in (-mu[0]*c0,c3,c2, c3,-mu[1]*c0,c1, c2,c1,-mu[2]*c0)],p)
        b=flint.nmod_mat(3,1,[int(v)%p for v in (mu[0]*c1,mu[1]*c2,mu[2]*c3)],p)
        s=A.inv()*b; X,Y,Z=[inv(s[k,0]) for k in range(3)]
        t1=sqrt(Y*Z*inv(X))
        if t1 is None: return None
        out=[]
        for t in (t1,p-t1):
            ts=[t,Z*inv(t)%p,Y*inv(t)%p]; F=np.zeros((7,3),dtype=np.int64)
            for k in range(3): F[q[k][0],k]=1; F[q[k][1],k]=ts[k]
            out.append(F)
        return out
    while True:
        m=[int(v) for v in rng.choice(np.arange(1,400),7,replace=False)]
        mx=[mixed(m,i) for i in range(7)]
        if all(v is not None for v in mx): break
    planes=[]
    for l in LINES:
        F=np.zeros((7,3),dtype=np.int64)
        for k in range(3): F[l[k],k]=1
        planes.append(F)
    planes+=[F for pr in mx for F in pr]; assert len(planes)==21
    M0=np.diag(m).astype(np.int64)
    B=rng.integers(-50,51,(7,7)); B=B+B.T
    if Bfix is not None: B=Bfix
    Hs=[]; 
    for _ in range(14):
        h=rng.integers(-50,51,(7,7)); Hs.append(h+h.T)
    n=21; X=np.zeros((ORD,n,7,3),dtype=np.int64); Rr=np.zeros((ORD,n,3,3),dtype=np.int64); A=np.zeros((ORD,n,7,3),dtype=np.int64)
    def cross(U,V):   # columns k of A = cross(col k+1, col k+2); bilinear, C entries +-1
        out=np.zeros(U.shape[:-2]+(7,3),dtype=np.int64)
        for k in range(3):
            a,b=(k+1)%3,(k+2)%3
            for l in LINES:
                for (i,j,r) in itertools.permutations(l): out[...,i,k]=(out[...,i,k]+C[i,j,r]*(U[...,j,a]*V[...,r,b]%p))%p
        return out
    free=[]
    for b,F in enumerate(planes):
        for S in itertools.combinations(range(7),3):
            d=flint.nmod_mat(3,3,[int(v) for v in F[list(S)].ravel()],p)
            if int(d.det())!=0: break
        di=np.array([[int(d.inv()[i,j]) for j in range(3)] for i in range(3)]); X[0,b]=F@di%p
        free.append([r for r in range(7) if r not in S])
    A[0]=cross(X[0],X[0])
    c0=np.einsum('na,na->n',X[0][:,:,0],A[0][:,:,0])%p; assert (c0!=0).all()
    for b in range(n):
        G=X[0,b].T@(M0@X[0,b]%p)%p; Rr[0,b]=G*inv(c0[b])%p
    assert not ((M0@X[0]-(A[0]@Rr[0]))%p).any(), 'seed planes stationary'
    # Jacobians
    Ji=np.zeros((n,21,21),dtype=np.int64)
    for b in range(n):
        J=np.zeros((21,21),dtype=np.int64); col=0
        for r in free[b]:
            for k in range(3):
                E=np.zeros((7,3),dtype=np.int64); E[r,k]=1
                dA=(cross(E,X[0,b])+cross(X[0,b],E))%p
                J[:,col]=((M0@E-dA@Rr[0,b])%p).ravel(); col+=1
        for r in range(3):
            for k in range(3):
                E=np.zeros((3,3),dtype=np.int64); E[r,k]=1; J[:,col]=(-(A[0,b]@E)%p).ravel(); col+=1
        K=flint.nmod_mat(21,21,[int(v) for v in J.ravel()],p); assert int(K.det())!=0
        K=K.inv(); Ji[b]=[[int(K[i,j]) for j in range(21)] for i in range(21)]
    msum=lambda Z: (Z%p).sum(0)%p
    for o in range(1,ORD):
        An=msum(cross(X[1:o],X[1:o][::-1])) if o>1 else np.zeros((n,7,3),dtype=np.int64)
        res=(B@X[o-1]-An@Rr[0])%p
        if o>1: res=(res-msum(A[1:o]@Rr[1:o][::-1]))%p
        dl=(-(Ji@res.reshape(n,21,1)))[...,0]%p
        for b in range(n): X[o,b][free[b]]=dl[b,:12].reshape(4,3)
        Rr[o]=dl[:,12:].reshape(n,3,3)
        A[o]=(An+cross(X[o],X[0])+cross(X[0],X[o]))%p
        chk=(M0@X[o]+B@X[o-1]-msum(A[:o+1]@Rr[:o+1][::-1]))%p; assert not chk.any()
    mul=lambda a,b: np.array([msum(a[:o+1]*b[:o+1][::-1]) for o in range(ORD)])
    c=sum(mul(X[:,:,i,0],A[:,:,i,0]) for i in range(7))%p
    adj=np.zeros_like(Rr)
    for i in range(3):
        for j in range(3):
            a,b2,cc,d=(i+1)%3,(i+2)%3,(j+1)%3,(j+2)%3
            adj[:,:,j,i]=(mul(Rr[:,:,a,cc],Rr[:,:,b2,d])-mul(Rr[:,:,a,d],Rr[:,:,b2,cc]))%p
    detR=sum(mul(Rr[:,:,0,k],adj[:,:,k,0]) for k in range(3))%p
    z=mul(c,detR)
    XA=np.array([msum(X[:o+1]@adj[:o+1][::-1]) for o in range(ORD)])
    G=np.array([msum(XA[:o+1]@X[:o+1][::-1].transpose(0,1,3,2)) for o in range(ORD)])   # dz/dM
    if series_only: return M0,B,z,G
    dz=np.stack([np.einsum('onab,ab->on',G,h)%p for h in Hs]); dB=np.einsum('onab,ab->on',G,B)%p
    assert not ((dB[:-1]-np.arange(1,ORD)[:,None]*z[1:])%p).any(), 'derivative formula vs series'
    assert len(set(int(v) for v in z[0]))==21 or len(set(map(tuple,z[:3].T)))==21
    # discriminant via Hankel
    def disc(M,dirs):
        pw=[np.eye(7,dtype=np.int64),M%p]
        while len(pw)<13: pw.append(pw[-1]@pw[1]%p)
        tr=[int(np.trace(q))%p for q in pw]; Hk=flint.nmod_mat(7,7,[tr[i+j] for i in range(7) for j in range(7)],p)
        d=Hk.det(); I=Hk.inv(); out=[int(d)]
        for h in dirs:
            dt=[0]+[k*int((pw[k-1]*h%p).sum())%p for k in range(1,13)]
            out.append(int(d*sum(int(I[i,j])*dt[i+j] for i in range(7) for j in range(7))))
        return out
    pts=np.arange(1,46); Dv=[disc((M0+int(t)*B)%p,Hs) for t in pts]
    Vi=flint.nmod_mat(45,45,[pow(int(t),k,p) for t in pts for k in range(45)],p).inv()
    Dc=np.array([[sum(int(Vi[k,i])*Dv[i][w] for i in range(45))%p for w in range(15)] for k in range(45)]); assert not Dc[43:].any()
    Em=np.zeros((22,15,ORD),dtype=np.int64); Em[0,:,:45]=Dc.T
    def conv(a,b): return np.stack([ (a[...,:o+1]*b[:o+1][::-1]%p).sum(-1)%p for o in range(ORD)],-1)
    for b in range(21):
        new=Em.copy()
        for j in range(1,22):
            new[j]=(new[j]+conv(Em[j-1],z[:,b]))%p
            for w in range(14): new[j,1+w]=(new[j,1+w]+conv(Em[j-1,0],dz[w,:,b]))%p
        Em=new
    for j in range(22): assert not Em[j,0,42+3*j+1:].any() and not Em[j,1:,42+3*j:].any(), ('degree cutoff',j)
    print('degree cutoffs hold for all N_j and derivatives through order',ORD-1)
    if only_N: return Em      # [j, 0=value or direction, order]
    NP=1232; ts=np.arange(1,NP+1); val=np.zeros((22,15,NP),dtype=np.int64)
    for k in range(ORD-1,-1,-1): val=(val*ts+Em[:,:,k][:,:,None])%p
    def interp(ys):
        P=flint.nmod_poly([0],p); Rl=flint.nmod_poly([1],p)
        for a,y in zip(ts,ys):
            a=int(a); k=(flint.nmod(y,p)-P(a))/Rl(a); P=P+Rl*k; Rl=Rl*flint.nmod_poly([-a%p,1],p)
        return P
    pol=[]
    for S in (list(range(15)),[0]+list(range(8,22))):
        pol.append(interp([int(flint.nmod_mat(15,15,[int(v) for v in val[S,:,t].ravel()],p).det()) for t in range(NP)]))
    g=pol[0].gcd(pol[1]); print('prime',p,'M0',m,'degrees',[q.degree() for q in pol],'gcd',g.degree()); return [q.degree() for q in pol]+[g.degree()]
if __name__=='__main__':
    assert run(268435399,5)==[931,1225,56]
