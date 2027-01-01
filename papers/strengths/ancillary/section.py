"""Exact calculation 2: a 13-dimensional section on which F contracts no divisor.
f=(p2..p7,q1..q6,H*) on traceless symmetric x -> D.  L=det Df, W=derivative of L along
v=adj(Df)e1 at x.  Shows deg L=56, deg W=110 on a line and gcd(L,W)=1 mod p.
Arithmetic: truncated ring F_p[s,e_1..e_13]/(s^2, e_i e_j)."""
import sys, numpy as np, flint
from octonions import C0
C=C0.astype(np.int64)
class T:  # value + s-part + 13 e-parts + 13 s e-parts;  matrix entries, last axis = 28
    pass
def run(p,seed):
    rng=np.random.default_rng(seed); n=13
    B=rng.integers(-4,5,(n,7,7)); B=B+B.transpose(0,2,1)
    for b in B: b[6,6]-=np.trace(b)
    x1=rng.integers(-9,10,n); x2=rng.integers(-9,10,n)
    # element: array (...,2,14): index0 = s-degree, index1 = 0 (value) or i (e_i part)
    def mm(a,b):      # matrix product (N,7,7,2,14)
        out=np.zeros_like(a)
        for s1 in (0,1):
            for s2 in range(2-s1):
                A0=a[...,s1,0]; B0=b[...,s2,0]
                out[...,s1+s2,0]+=(A0@B0)%p
                Aj=np.moveaxis(a[...,s1,1:],-1,1); Bj=np.moveaxis(b[...,s2,1:],-1,1)
                v=((A0[:,None]@Bj)%p+(Aj@B0[:,None])%p)%p
                out[...,s1+s2,1:]+=np.moveaxis(v,1,-1)
        return out%p
    def sm(a,b):      # scalars (N,2,14)
        out=np.zeros_like(a)
        for s1 in (0,1):
            for s2 in range(2-s1):
                out[:,s1+s2,0]+=a[:,s1,0]*b[:,s2,0]%p
                out[:,s1+s2,1:]+=(a[:,s1,:1]*b[:,s2,1:]%p+a[:,s1,1:]*b[:,s2,:1]%p)%p
        return out%p
    tr=lambda a: np.einsum('niist->nst',a)%p
    def K2(a,b):      # sum C_iab C_jcd a_ac b_bd = -tr-type contraction
        out=np.zeros_like(a)
        for i in range(7):
            for j in range(7):
                # sum_{a,b,c,d} C_iab a_ac C_jcd b_bd
                l=np.einsum('ab,nacst->nbcst',C[i],a)%p
                l=np.einsum('nbcst,cd->nbdst',l,C[j])%p
                # trace of product with b (sum over b,d of l_bd b_bd)
                acc=np.zeros(a.shape[:1]+a.shape[3:],dtype=np.int64)
                for u in range(7):
                    for v in range(7): 
                        if True: acc=(acc+sm(l[:,u,v],b[:,u,v]))%p
                out[:,i,j]=acc
        return out
    inv=lambda k: pow(k,-1,p)
    Iden=np.zeros((1,7,7,2,14),dtype=np.int64); Iden[0,range(7),range(7),0,0]=1
    def F(x,v):       # x,v (N,13): D = B(x+s v+e)
        N=len(x); D=np.zeros((N,7,7,2,14),dtype=np.int64)
        D[...,0,0]=np.einsum('nj,jab->nab',x,B)%p; D[...,1,0]=np.einsum('nj,jab->nab',v,B%p)%p if False else sum((v[:,j,None,None]*(B[j]%p))%p for j in range(n))%p
        for j in range(n): D[...,0,1+j]=B[j]%p
        pw=[None,D]; 
        for _ in range(6): pw.append(mm(pw[-1],D))
        K=K2(D,D)*inv(2)%p; U=K2(pw[2],D)
        out=[tr(pw[j]) for j in range(2,8)]
        out+=[tr(mm(pw[j],K)) for j in range(1,7)]
        # adj(D) by Faddeev-LeVerrier, and det
        X=np.broadcast_to(Iden,D.shape).copy()
        for k in range(1,7):
            Y=mm(D,X); c=(-tr(Y)*inv(k))%p
            X=Y; 
            for i in range(7): X[:,i,i]=(X[:,i,i]+c)%p
        adj=X; # D*X_6 = det (dimension 7 odd): adj = X_6
        # det/2[tr(GKGK)-tr(GK)^2] = -e2-coefficient of det(D+zK): via the z^2 term of det
        # computed as interpolation-free: use  det(D+zK) at 7 nonzero z -> too long; use Newton on
        # the pencil through polynomial interpolation in z
        zs=list(range(8)); vals=[det(( D+z*K)%p) for z in zs]
        # coefficient of z^2
        V=flint.nmod_mat(8,8,[pow(z,k,p) for z in zs for k in range(8)],p).inv()
        e2=sum(int(V[2,i])*vals[i]%p for i in range(8))%p
        out.append((-e2-3*tr(mm(adj,U)))%p)
        return np.stack(out,1)     # (N,13,2,14)
    def det(A):       # by Faddeev-LeVerrier (p>7)
        X=np.broadcast_to(Iden,A.shape).copy()
        for k in range(1,7):
            Y=mm(A,X); c=(-tr(Y)*inv(k))%p; X=Y
            for i in range(7): X[:,i,i]=(X[:,i,i]+c)%p
        return tr(mm(A,X))*inv(7)%p
    N=112; ts=np.arange(1,N+1); x=(x1+ts[:,None]*x2)%p
    J=F(x,np.zeros_like(x))[:,:,0,1:]
    Ls=[];Vs=[]
    for M in J:
        M=flint.nmod_mat(n,n,[int(a) for a in M.ravel()],p); d=M.det(); assert int(d)!=0
        e=flint.nmod_mat(n,1,[1]+[0]*(n-1),p); sol=M.inv()*e
        Ls.append(int(d)); Vs.append([int(sol[i,0]*d) for i in range(n)])
    J2=F(x,np.array(Vs)); Ws=[]
    for M,d in zip(J2,Ls):
        A=flint.nmod_mat(n,n,[int(a) for a in M[:,0,1:].ravel()],p); Bm=flint.nmod_mat(n,n,[int(a) for a in M[:,1,1:].ravel()],p)
        X=A.inv()*Bm; Ws.append(d*sum(int(X[i,i]) for i in range(n))%p)
    def interp(ys):
        xs=[int(t) for t in ts]; P=flint.nmod_poly([0],p); R=flint.nmod_poly([1],p)
        for a,y in zip(xs,ys):       # Newton
            c=(flint.nmod(y,p)-P(a))/R(a); P=P+R*c; R=R*flint.nmod_poly([-a%p,1],p)
        return P
    Lp,Wp=interp(Ls),interp(Ws); g=Lp.gcd(Wp)
    print('prime',p,'seed',seed,'deg L',Lp.degree(),'deg W',Wp.degree(),'deg gcd',g.degree())
    return Lp.degree(),Wp.degree(),g.degree()
if __name__=='__main__':
    for p,s in ((536870909,1),(268435399,2)): assert run(p,s)==(56,110,0)
