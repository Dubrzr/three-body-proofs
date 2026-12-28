# the drawing of the brake orbit of Theorem 1 (an ordinary computation)
import check as C, numpy as np
import matplotlib; matplotlib.use('Agg')
import matplotlib.pyplot as plt
num=C.num; C.ORDER=20; C.TOL=num('1e-20')
z=[C.X3,C.Y3,num(1),num(0)]+[num(0)]*4; t=num(0); pts=[[float(v) for v in z[:4]]]
while t<C.P:
    c,_=C.series(z); g=max(abs(c[i][C.ORDER]) for i in range(8)); h=min((C.TOL*max(abs(v) for v in z)/g)**(num(1)/C.ORDER),C.P-t)
    for s in range(1,7):
        x=h*s/6; pts.append([float(sum(v*x**k for k,v in enumerate(c[i]))) for i in range(4)])
    z=[sum(v*h**k for k,v in enumerate(c[i])) for i in range(8)]; t+=h
p=np.array(pts); A,B=p[:,:2],p[:,2:]; q1=-(15*A+12*B)/35; Q=[q1,q1+B,q1+A]
def dp(P,e):  # keep only the points that matter for the drawing
    keep=np.zeros(len(P),bool); keep[0]=keep[-1]=True; st=[(0,len(P)-1)]
    while st:
        i,j=st.pop()
        if j<=i+1: continue
        a,b=P[i],P[j]; d=b-a; n=np.hypot(*d); w=P[i+1:j]-a
        r=np.abs(w[:,0]*d[1]-w[:,1]*d[0])/n if n>1e-12 else np.hypot(w[:,0],w[:,1])
        k=r.argmax()
        if r[k]>e: k+=i+1; keep[k]=True; st+=[(i,k),(k,j)]
    return P[keep]
col=['#1240be','#c8102e','#b87400']; lab=['mass 8','mass 12','mass 15']
plt.rcParams.update({'font.family':'serif','mathtext.fontset':'cm','font.size':9})
f,ax=plt.subplots(figsize=(5.6,1.7))
for k in range(3):
    s=dp(Q[k],4e-4); ax.plot(s[:,0],s[:,1],color=col[k],lw=.8,solid_joinstyle='round',zorder=2)
T=lambda i:np.array([Q[0][i],Q[1][i],Q[2][i],Q[0][i]])
ax.plot(*T(0).T,color='.35',lw=.7,zorder=1); ax.plot(*T(-1).T,color='.35',lw=.7,ls=(0,(4,3)),zorder=1)
for k in range(3):
    ax.plot(*Q[k][0],'o',ms=5,color=col[k],zorder=3); ax.plot(*Q[k][-1],'o',ms=5,mfc='white',mec=col[k],mew=1.1,zorder=3)
for k,(m,dx,dy) in enumerate(((8,.01,-.045),(12,.03,.012),(15,-.055,-.035))): ax.text(Q[k][0][0]+dx,Q[k][0][1]+dy,str(m),color=col[k],fontsize=9,ha='center',va='center')
ax.set_aspect('equal'); ax.axis('off'); f.savefig('orbit.pdf',bbox_inches='tight',pad_inches=.02)
print([len(dp(Q[k],4e-4)) for k in range(3)],[Q[k][0].round(3) for k in range(3)],[Q[k][-1].round(3) for k in range(3)])
