# the figure of the paper : left, the inequality of Lemma 2 ; right, the two traces for the configurations of list.txt
import numpy as np, matplotlib; matplotlib.use('Agg'); import matplotlib.pyplot as plt
from scipy.special import j0
plt.rcParams.update({'font.family':'serif','mathtext.fontset':'cm','font.size':10,'axes.spines.top':False,'axes.spines.right':False})
f,(a,b)=plt.subplots(1,2,figsize=(10.2,4.1),gridspec_kw=dict(wspace=.22))
r=np.linspace(.3,2.25,2000); a.plot(r,r**-3-2/r+2.33*(r*r-1),color='#1f4e8c',lw=2); a.plot(r,1.07+7.53*j0(4.1*r)+2.72*j0(6.8*r),color='#c8730a',lw=2); a.set_ylim(-5,9); a.set_xlim(.3,2.25); a.axhline(0,color='.8',lw=.7,zorder=0)
a.text(1.5,5.6,r'$r^{-3}-2r^{-1}+2.33\,(r^2-1)$',color='#1f4e8c',ha='right'); a.text(1.72,-2.9,r'$1.07+7.53\,J_0(4.1r)+2.72\,J_0(6.8r)$',color='#a85c00',ha='center'); a.set_xlabel('$r$')
L=np.loadtxt('list.txt'); x=np.linspace(0,2.4,200); b.fill_between(x,0*x,x*x,color='#f2a53a',alpha=.55,lw=0); b.text(1.72,.95,'stability\nneeds this',color='#8a4f00',ha='center',va='center',fontsize=9)
S=lambda y:y
for lo,hi,c,lab,m in ((3,7,'#1f4e8c','$n=3,\\dots,7$','o'),(8,8,'#b3202c','$n=8$','s'),(9,9,'#3a8f5c','$n=9$','^'),(10,10,'.45','$n=10$','x')):
    K=L[(L[:,0]>=lo)&(L[:,0]<=hi)]; b.scatter(K[:,2],K[:,3],s=20 if m!='x' else 18,color=c,marker=m,label=lab,lw=.9,zorder=3)
b.set_yscale('symlog',linthresh=2,linscale=.9); b.set_xlim(-4.2,2.4); b.set_ylim(-60,200); b.axhline(0,color='.6',lw=.7,zorder=0); b.axvline(0,color='.6',lw=.7,zorder=0); b.set_yticks([-50,-10,-1,0,1,10,100]); b.set_yticklabels(['$-50$','$-10$','$-1$','$0$','$1$','$10$','$100$'])
b.set_xlabel('$p_1$'); b.set_ylabel('$p_2$',rotation=0,labelpad=8); b.legend(frameon=False,loc='upper right',fontsize=9,handletextpad=.3,borderaxespad=0)
f.savefig('../paper/figure.png',dpi=220,bbox_inches='tight',facecolor='white')
