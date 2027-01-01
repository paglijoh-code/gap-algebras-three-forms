"""Exact calculation 4: irreducibility of the angular critical hypersurface.
At M=diag(m) take the 8x8 determinant, in the spinor s, of the gradients of
|s|^2, K_11..K_66 and H (homogenised by |s|^2). Degree 26. Restrict to lines."""
import numpy as np, flint, itertools
from octonions import RRR
T=(RRR+RRR.transpose(0,1,2,4,3))          # C_ijk(s)= s^T RRR s ; gradient T s
def poly(m,s0,s1,p,NP=29):
    Tm=T%p; inv=lambda k:pow(int(k)%p,-1,p); m=[int(v)%p for v in m]; mm=np.array(m)
    W=np.outer(mm,mm)%p; Wu=np.outer(mm*mm%p,mm)%p; G=np.array([inv(v) for v in m]); D=1
    for v in m: D=D*v%p
    h=inv(2); vals=[]
    for t in range(NP):
        s=(s0+t*s1)%p; dC=np.einsum('ijkab,b->ijka',Tm,s)%p; C=np.einsum('ijka,a->ijk',dC,s)%p*h%p
        def quad(W):
            CW=C*W%p; Q=np.einsum('iab,jab->ij',CW,C)%p
            dCW=dC*W[None,:,:,None]%p
            d=(np.einsum('iabz,jab->ijz',dCW,C)%p+np.einsum('iab,jabz->ijz',CW,dC)%p)%p
            return Q,d
        K,dK=quad(W); K=K*h%p; dK=dK*h%p; U,dU=quad(Wu)
        n=int((s*s).sum()%p); dn=2*s%p
        GK=G[:,None]*K%p; trGK=int(np.trace(GK))%p; dtr=np.einsum('i,iiz->z',G,dK)%p
        GKG=GK*G[None,:]%p
        t1=2*np.einsum('ij,jiz->z',GKG,dK)%p-2*trGK*dtr%p
        trGU=int((G*np.diag(U)%p).sum()%p); dGU=np.einsum('i,iiz->z',G,dU)%p
        dH=(D*h%p*(t1%p)-3*D*((n*n%p*dGU+2*n*trGU%p*dn)%p))%p
        rows=[dn]+[dK[i,i] for i in range(6)]+[dH]
        vals.append(int(flint.nmod_mat(8,8,[int(v)%p for r in rows for v in r],p).det()))
    P=flint.nmod_poly([0],p); R=flint.nmod_poly([1],p)
    for a,y in enumerate(vals):
        k=(flint.nmod(y,p)-P(a))/R(a); P=P+R*k; R=R*flint.nmod_poly([-a%p,1],p)
    return P
def sums(ds):
    S={0}
    for d in ds: S|={x+d for x in S}
    return S
def run(p,m,seed):
    rng=np.random.default_rng(seed); common=None; root=False
    for tr in range(40):
        s0,s1=rng.integers(0,p,(2,8)); P=poly(m,s0,s1,p)
        assert P.degree()<=26
        if P.degree()<26: continue
        c=int(P[26])
        # changing the origin of M must not change the locus
        P2=poly([v+7 for v in m],s0,s1,p); assert P2*P[26]==P*P2[26],'shift invariance'
        f=P.factor()[1]; ds=sorted(int(g.degree()) for g,e in f for _ in range(e)); sq=all(e==1 for g,e in f)
        S=sums(ds); common=S if common is None else common&S
        for g,e in f:
            if g.degree()==1 and e==1:
                r=int(-g[0]/g[1]); s=(s0+r*s1)%p
                if int((s*s).sum()%p)!=0: root=True
        print(' line',tr,'degrees',ds,'squarefree',sq,'common sums',sorted(common),'nonnull simple root',root)
        if common=={0,26} and root: return True
    return False
if __name__=='__main__':
    for p,m,seed in ((10007,(1,2,3,4,5,6,8),1),(20011,(3,5,11,17,29,41,67),2)):
        print('prime',p,'m',m); assert run(p,m,seed)
