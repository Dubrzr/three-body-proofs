# the two drawings of the brake orbit of Theorem 1 (an ordinary computation)
import check as C, numpy as np
import matplotlib; matplotlib.use('Agg')
import matplotlib.pyplot as plt
num=C.num; C.ORDER=20; C.TOL=num('1e-20')
z=[C.X3,C.Y3,num(1),num(0)]+[num(0)]*4; t=num(0); pts=[[0.]+[float(v) for v in z[:4]]]
while t<C.P:
    c,_=C.series(z); g=max(abs(c[i][C.ORDER]) for i in range(8)); h=min((C.TOL*max(abs(v) for v in z)/g)**(num(1)/C.ORDER),C.P-t)
    for s in range(1,7):
        x=h*s/6; pts.append([float(t+x)]+[float(sum(v*x**k for k,v in enumerate(c[i]))) for i in range(4)])
    z=[sum(v*h**k for k,v in enumerate(c[i])) for i in range(8)]; t+=h
p=np.array(pts); T,A,B=p[:,0]/float(C.P),p[:,1:3],p[:,3:]; q1=-(15*A+12*B)/35; Q=[q1,q1+B,q1+A]
def dp(P,e):
    keep=np.zeros(len(P),bool); keep[0]=keep[-1]=True; st=[(0,len(P)-1)]
    while st:
        i,j=st.pop()
        if j<=i+1: continue
        a,b=P[i],P[j]; d=b-a; n=np.hypot(*d); w=P[i+1:j]-a
        r=np.abs(w[:,0]*d[1]-w[:,1]*d[0])/n if n>1e-12 else np.hypot(w[:,0],w[:,1])
        k=r.argmax()
        if r[k]>e: k+=i+1; keep[k]=True; st+=[(i,k),(k,j)]
    return P[keep]
col=['#1240be','#c8102e','#b87400']; nom=['8','12','15']
plt.rcParams.update({'font.family':'serif','font.serif':['CMU Serif','Latin Modern Roman','DejaVu Serif'],'mathtext.fontset':'cm','font.size':10})
f,(a,b)=plt.subplots(1,2,figsize=(6.15,2.0),gridspec_kw=dict(width_ratios=[3.45,2.7],wspace=.03,left=0,right=1,top=1,bottom=0))
# 1. position along the long axis, as time goes by, from 0 to 2P
for k in range(3):
    s=dp(np.column_stack([T*2.2,Q[k][:,0]]),6e-4); s[:,0]/=2.2; x=np.concatenate([s[:,0],2-s[::-1,0][1:]]); y=np.concatenate([s[:,1],s[::-1,1][1:]]); a.plot(x,y,color=col[k],lw=1.35,solid_joinstyle='round',zorder=3)
for t,n in ((0,'0'),(1,'$P$'),(2,'$2P$')):
    a.plot([t,t],[-.86,1.06],color='.55',lw=.8,ls=(0,(2,2)),zorder=1); a.text(t,-.93,n,ha='center',va='top'); a.text(t,1.1,'at rest',ha='center',va='bottom',fontsize=9,color='.25')
    for k in range(3): a.plot(t,Q[k][0 if t!=1 else -1,0],'o',ms=4.6,color=col[k],zorder=4)
for k,y in ((1,Q[1][0,0]),(0,Q[0][0,0]),(2,Q[2][0,0])): a.text(-.045,y,nom[k],color=col[k],ha='right',va='center',fontsize=11)
a.annotate('',xy=(2.13,-.86),xytext=(-.0,-.86),arrowprops=dict(arrowstyle='-|>',lw=.8,color='.35',shrinkA=0,shrinkB=0)); a.text(1.5,-.93,'time',ha='center',va='top',fontsize=9,color='.25')
a.set_xlim(-.17,2.16); a.set_ylim(-1.17,1.27); a.axis('off')
# 2. in the plane, from 0 to P ; vertical scale enlarged
K=3
for k in range(3):
    s=dp(Q[k]*[1,K],8e-4); b.plot(s[:,0],s[:,1],color=col[k],lw=1.05,solid_joinstyle='round',zorder=3)
for i,ls,mf in ((0,'-',None),(-1,(0,(4,3)),'white')):
    t=np.array([Q[0][i],Q[1][i],Q[2][i],Q[0][i]])*[1,K]; b.plot(t[:,0],t[:,1],color='.45',lw=.8,ls=ls,zorder=1)
    for k in range(3): b.plot(Q[k][i,0],K*Q[k][i,1],'o',ms=4.8,mfc=mf or col[k],mec=col[k],mew=1.2,zorder=4)
for k,dx,dy in ((0,.0,-.11),(1,.055,.0),(2,-.055,.0)): b.text(Q[k][0,0]+dx,K*Q[k][0,1]+dy,nom[k],color=col[k],fontsize=11,ha='center' if dx==0 else ('left' if dx>0 else 'right'),va='center')
for y,m,n in ((-.42,'.25','at time 0'),(-.58,'white','at time $P$')): b.plot(-.86,y,'o',ms=4.8,mfc=m,mec='.25',mew=1.2); b.text(-.805,y,n,va='center',fontsize=9,color='.25')
b.set_aspect('equal'); b.axis('off'); b.set_xlim(-.93,1.12); b.set_ylim(-.7,.62)
f.savefig('orbit.pdf')
