# six short sisters of the figure eight (ordinary computation), from results/22-.../numerics/short_sisters.csv
import csv, numpy as np
from scipy.integrate import solve_ivp
import matplotlib; matplotlib.use('Agg')
import matplotlib.pyplot as plt
L=[r for r in csv.reader(l for l in open('../numerics/short_sisters.csv') if not l.startswith('#'))][1:]
def f(t,z):
    q=z[:6].reshape(3,2); a=np.zeros((3,2))
    for i in range(3):
        for j in range(3):
            if i!=j: d=q[j]-q[i]; a[i]+=d/(d@d)**1.5
    return np.concatenate([z[6:],a.ravel()])
plt.rcParams.update({'font.family':'serif','mathtext.fontset':'cm','font.size':8.5})
F,ax=plt.subplots(1,6,figsize=(6.3,1.55),gridspec_kw=dict(wspace=.08,left=0,right=1,top=1,bottom=.13))
for a,k in zip(ax,(0,1,2,4,8,7)):
    v1,v2,T=map(float,L[k][:3]); w=L[k][3]
    z0=np.array([-1,0,1,0,0,0,v1,v2,v1,v2,-2*v1,-2*v2])
    s=solve_ivp(f,(0,T),z0,method='DOP853',rtol=1e-13,atol=1e-14,dense_output=True)
    n=int(1500*T/6); t=np.linspace(0,T,n); q=s.sol(t)
    # mirror after T/6 : distances between the triangle at T/6 and the one at 0, up to names and reflection
    print(w,'T=%.4f'%T,'closing error %.1e'%np.abs(s.y[:,-1]-z0).max(),'choreography %.1e'%np.abs(np.sort(s.sol(T/3)[:6].reshape(3,2),0)-np.sort(z0[:6].reshape(3,2),0)).max())
    x,y=q[4],q[5]; a.plot(x,y,color='#1240be',lw=.55 if T<60 else .4)
    p=s.sol(.07*T)[:6].reshape(3,2)
    for i,c in enumerate(('#1240be','#c8102e','#b87400')): a.plot(*p[i],'o',ms=3,color=c,zorder=3)
    a.set_aspect('equal'); a.axis('off'); b=a.get_position(); F.text(b.x0+b.width/2,0.0,w,ha='center',va='bottom',fontsize=7.5)
F.savefig('sisters-fig.pdf')
