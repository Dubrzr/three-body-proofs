# Tests, not used in the proof : the identity behind Section 4, the two traces against true eigenvalues, the minima of the ratio of Section 3,
# the inequality used for Theorem 2.
import numpy as np
rng=np.random.default_rng(47)
def lire(nom):
    L=open(nom).read().split('\n'); a=L[0].split(); n,d,nq,p2=map(int,a[:4]); r0,spec,c,lam,tau,sig=map(float,a[4:]); Q=[[float(x) for x in l.split()] for l in L[1:1+nq]]; v=[float(x) for x in L[1+nq].split()[1:]]; return dict(n=n,p2=p2,c=c,lam=lam,tau=tau,sig=sig,Q=Q,v=np.array(v))
def g(c,u): z=2*u-1.2; s=np.zeros_like(u); [s:=s*z+a for a in c[::-1]]; return s*u
def traces(X,w2=None):
    n=len(X); D=X[None]-X[:,None]; r=np.sqrt((D**2).sum(2)+np.eye(n)); W=r**-3; np.fill_diagonal(W,0); th=np.arctan2(D[:,:,1],D[:,:,0]); f=W.sum(1); k=(W*np.exp(2j*th)).sum(1); a=f.sum(); return 2*n-3-a,2*n-3-6*a+5*(W**2).sum()+.5*(f**2).sum()+4.5*(abs(k)**2).sum(),r,W,th
def identite(Z):
    n=Z['n']; e=0
    for _ in range(20):
        X=rng.normal(size=(n,2))*1.3; p1,p2,r,W,th=traces(X); off=~np.eye(n,dtype=bool); U=np.where(off,1/r,0); Uo=np.where(off,1/r,1.); q=2/(n-2)
        left=-(p2+Z['c']*p1 if Z['p2'] else p1)-Z['lam']*(U-np.where(off,r**2,0)/n).sum(); G=[]
        for m,t,g0,*c in Z['Q']: h=np.where(off,g(c,Uo),0); G.append((int(m),t,g0,h)); left-=t*(abs((h*np.exp(1j*m*th)).sum(1)+g0)**2).sum()
        if len(Z['v']): E=(W-1/n)*np.where(off,r,0); h=np.where(off,g(Z['v'],Uo),0); left-=((E*np.exp(1j*th)).sum(1)*np.conj((h*np.exp(1j*th)).sum(1))).real.sum()
        right=-(2*n-3)*(1+(Z['c'] if Z['p2'] else 0))-n*sum(t*g0**2 for _,t,g0,_ in G)
        for i in range(n):
            for j in range(i):
                for l in range(j):
                    s=0
                    for a,b in ((i,j),(j,l),(i,l)):
                        w=W[a,b]; s+=q*((6+Z['c'])*w-10*w*w if Z['p2'] else w)-q*Z['lam']*(U[a,b]-r[a,b]**2/n)-q*sum(t*(h[a,b]**2+2*g0*h[a,b]) for m,t,g0,h in G)
                        if len(Z['v']): s-=q*(w-1/n)*r[a,b]*g(Z['v'],np.array([U[a,b]]))[0]
                    for a,b,c in ((i,j,l),(j,i,l),(l,i,j)):
                        an=th[a,b]-th[a,c]; s-=2*sum(t*h[a,b]*h[a,c]*np.cos(m*an) for m,t,g0,h in G)
                        if Z['p2']: s-=2*W[a,b]*W[a,c]*(.5+4.5*np.cos(2*an))
                        if len(Z['v']): x=lambda b_:(W[a,b_]-1/n)*r[a,b_]; y=lambda b_:g(Z['v'],np.array([U[a,b_]]))[0]; s-=(x(b)*y(c)+x(c)*y(b))*np.cos(an)
                    right+=s
        e=max(e,abs(left-right)/(1+abs(left)))
    return e
for nom in ('nine.txt','eight.txt','close.txt'): print(nom,'largest relative error of the identity : %.1e'%identite(lire(nom)))
# theorem 2 : A3 A2 sqrt(q) / A1 > 0.147 when q < 1/216. The small values come from points which are well spread : pieces of a lattice, moved a little, with masses which decrease slowly
m=9
for k in range(60):
    R=rng.uniform(13,24); a=np.arange(-30,31); P=np.array([(i+j/2,j*.75**.5) for i in a for j in a])+rng.random(2); e=(P**2).sum(1)**.5/R; P=P[e<1]; e=e[e<1]; n=len(P); w=(1-e**2*rng.choice([0,.5,1]))**rng.choice([1,2]); w/=w.sum(); q=(w**2).sum()
    if q>1/216: continue
    X=P+rng.normal(size=(n,2))*rng.choice([0,.03,.1]); D=X[:,None]-X[None]; r=np.sqrt((D**2).sum(2))+np.eye(n); W=np.outer(w,w); np.fill_diagonal(W,0); m=min(m,(W/r**3).sum()*(W*r**2).sum()/(W/r).sum()*np.sqrt(q))
print('Theorem 2 : smallest value of A3*A2*sqrt(q)/A1 found %.3f (the proof gives 0.147)'%m)
