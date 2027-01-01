import numpy as np, matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib import rcParams
rcParams['font.family']='serif'; rcParams['mathtext.fontset']='cm'; rcParams['font.size']=9
N=1000; A=np.zeros((N,N),int)
for f in ('g0.bin','g1.bin'):
    b=open(f,'rb').read(); L=4+2*N
    for k in range(len(b)//L):
        i=int(np.frombuffer(b[k*L:k*L+4],'<i4')[0]); A[i]=np.frombuffer(b[k*L+4:(k+1)*L],'<u2')
h=lambda s: np.array([int(s[i:i+2],16) for i in (1,3,5)])/255
pal=['#ffffff','#cfe3f7','#9cc4ea','#6aa1da','#3f7fc4','#245fa3','#17467c']
im=np.ones((N,N,3))
def cl(n): return 0 if n==0 else 1 if n==1 else 2 if n==2 else 3 if n<=4 else 4 if n<=9 else 5 if n<=29 else 6
for n in range(200): im[A==n]=h(pal[cl(n)])
im[A>=200]=h('#f2a33a')
fig,(a,b)=plt.subplots(1,2,figsize=(6.3,3.05),gridspec_kw={'width_ratios':[1.3,1],'wspace':.24})
R=2.95; a.imshow(im,extent=[-R,R,-R,R],interpolation='antialiased'); a.set_xlim(-2.25,3.35); a.set_ylim(-2.05,1.95); a.set_aspect('equal')
a.text(2.82,0,'$t=0$',ha='left',va='center',fontsize=7.5); a.text(-1.72,0,'$t=\\pi$',ha='right',va='center',fontsize=7.5)
a.set_xticks([]); a.set_yticks([]); a.set_title('the starts $(v,t)$',fontsize=9,pad=4)
c=np.fromfile('cel2.bin',np.uint8).reshape(480,480); J=np.ones((480,480,3)); J[c==1]=h('#c9c9c9'); J[c==3]=h('#3f7fc4')
b.imshow(J[::-1],extent=[0,1,8,12],aspect='auto',interpolation='nearest')
b.set_xlabel('time of departure (periods)',fontsize=8,labelpad=2); b.set_ylabel('length of the trip (periods)',fontsize=8,labelpad=3); b.set_xticks([0,.5,1]); b.set_yticks([8,9,10,11,12]); b.tick_params(labelsize=7,length=2)
b.set_title('the long trips',fontsize=9,pad=4)
fig.savefig('papier/figure.png',dpi=330,bbox_inches='tight',pad_inches=.03)
