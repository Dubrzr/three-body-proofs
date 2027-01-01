# Test of the lemma "tiny" of the paper: solutions of Newton's equations from S0 (|x2| = 1) to |x2| = R = .03/eps, for random data allowed by the lemma.
import numpy as np, sys
from scipy.integrate import solve_ivp
from scipy.optimize import fsolve
rng=np.random.default_rng(5)
def cr(a,b): return (np.conj(a)*b).imag
def rhs(t,y,m2,m3):
    x2,x3,v2,v3=y[0]+1j*y[1],y[2]+1j*y[3],y[4]+1j*y[5],y[6]+1j*y[7]
    r2,r3,d=abs(x2),abs(x3),x3-x2; r=abs(d)
    a2=-(1+m2)*x2/r2**3+m3*(d/r**3-x3/r3**3); a3=-(1+m3)*x3/r3**3+m2*(-d/r**3-x2/r2**3)
    k=r2**1.5
    return np.array([v2.real,v2.imag,v3.real,v3.imag,a2.real,a2.imag,a3.real,a3.imag])*k
def state(p,Phi,e2,L3,m2,m3):
    # unknowns e3, L2, phi; conditions H = 0, J = 0, Phi given
    M=1+m2+m3; r2=1.;r3=np.exp(p)
    def st(u):
        e3,L2,phi=u
        vr2=np.sqrt(2*(M/r2+e2)-L2**2/r2**2); vr3=np.sqrt(2*(M/r3+e3)-L3**2/r3**2)
        x2=r2+0j; x3=r3*np.exp(1j*phi); v2=vr2+1j*L2/r2; v3=(vr3+1j*L3/r3)*np.exp(1j*phi)
        return x2,x3,v2,v3,vr2,vr3
    def f(u):
        x2,x3,v2,v3,vr2,vr3=st(u); L2=u[1]
        cx=m2*v2+m3*v3; H=.5*(m2*abs(v2)**2+m3*abs(v3)**2-abs(cx)**2/M)-m2/abs(x2)-m3/abs(x3)-m2*m3/abs(x3-x2)
        gx=m2*x2+m3*x3; J=m2*cr(x2,v2)+m3*cr(x3,v3)-cr(gx,cx)/M
        A2=M-L2**2/r2+1j*L2*vr2; A3=(M-L3**2/r3+1j*L3*vr3)*np.exp(1j*u[2])
        return [H/(m2*m3),J/(m3),np.angle(A3/A2)-Phi]
    u=fsolve(f,[-e2*m2/m3,-L3*m3/m2,Phi-.05],xtol=1e-14); 
    return u,st(u),max(abs(np.array(f(u))))
worst={}
def record(k,v): worst[k]=max(worst.get(k,-1e9),v)
n=0
for eps in (2.**-12,1e-4,1e-5,1e-6):
  for ro in (.02,.3,1.):
    for rep in range(4):
        m2=eps/(1+ro); m3=ro*m2; M=1+eps
        p0=rng.uniform(-5e-4,5e-4); L3=rng.uniform(.0141,min(.0222,.0295/(1+ro))); Phi=np.pi/3-rng.uniform(3.9,9.3)*eps
        # e3-e2 = +-.6 eps: we look for e2
        target=rng.choice([-.6,.6])*eps
        g=lambda e2: state(p0,Phi,e2[0]*eps,L3,m2,m3)[0][0]/eps-e2[0]-target/eps
        e2=fsolve(g,[-target/eps*ro/(1+ro)])[0]*eps
        u,s,err=state(p0,Phi,e2,L3,m2,m3)
        if err>1e-9 or abs(u[0]-e2-target)>1e-6*eps: print('constraint',err); continue
        x2,x3,v2,v3,_,_=s; y=[x2.real,x2.imag,x3.real,x3.imag,v2.real,v2.imag,v3.real,v3.imag]
        R=.03/eps
        ev=lambda t,y,*a: np.hypot(y[0],y[1])-R; ev.terminal=True
        so=solve_ivp(rhs,(0,40),y,args=(m2,m3),method='DOP853',rtol=1e-13,atol=1e-16,events=ev,dense_output=False)
        Y=so.y; X2=Y[0]+1j*Y[1];X3=Y[2]+1j*Y[3];V2=Y[4]+1j*Y[5];V3=Y[6]+1j*Y[7]
        r2,r3=abs(X2),abs(X3); P=np.log(r3/r2); ph=np.angle(X3/X2); L_2=cr(X2,V2);L_3=cr(X3,V3)
        E2=abs(V2)**2/2-M/r2;E3=abs(V3)**2/2-M/r3;e=E3-E2
        vr2=(np.conj(X2)*V2).real/r2;vr3=(np.conj(X3)*V3).real/r3
        A2=(M-L_2**2/r2+1j*L_2*vr2)*X2/r2;A3=(M-L_3**2/r3+1j*L_3*vr3)*X3/r3; F=np.angle(A3/A2)
        k=r2**1.5; al=(vr3/r3-vr2/r2)*k; be=(L_3/r3**2-L_2/r2**2)*k; w=abs(P)+abs(ph-np.pi/3)
        n+=1
        record('w',w.max()); record('de/eps',abs(e-e[0]).max()/eps); record('dPhi/eps',abs(F-F[0]).max()/eps); record('dL3',abs(L_3-L_3[0]).max()); record('-L3min',-L_3.min()); record('L2max',L_2.max())
        q=P[-1]/(e[-1]*R); record('q',q); record('-q',-q); record('-|eR|/eps',-abs(e[-1]*R)/eps); record('-|p(R)|/eps',-abs(P[-1])/eps); record('beta(R)',be[-1]); record('ph-Phi',(ph-F).max())
        record('L2',L_2.max()); record('|L2+rho L3|/rho',abs(L_2+ro*L_3).max()/ro); record('|alpha|',abs(al).max())
        a=(be+al)*0; bb=e*r2; cc=(L_3**2-L_2**2)/r2
        # the formula for alpha, with a, b, c in their intervals
        lo=-np.where(P>0,2.2*P,2.05*P)+np.where(bb>0,.66*bb,.75*bb)-np.where(cc>0,.39*cc,.33*cc); hi=-np.where(P>0,2.05*P,2.2*P)+np.where(bb>0,.75*bb,.66*bb)-np.where(cc>0,.33*cc,.39*cc)
        record('formula',max((lo-al).max(),(al-hi).max())); record('vs',(vr2/r2*k).max()); record('-vs',-(vr2/r2*k).min())
print(n,'solutions'); 
for k,v in worst.items(): print('%-12s %.5g'%(k,v))
