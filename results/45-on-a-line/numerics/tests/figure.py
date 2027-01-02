import numpy as np, matplotlib; matplotlib.use('Agg'); import matplotlib.pyplot as plt
from matplotlib.colors import ListedColormap, BoundaryNorm
def lit(f):
    L={}
    for g in f:
        for l in open(g):
            t=[int(x) for x in l.split()]; L[t[0]]=t[1:]
    return np.array([L[j] for j in range(len(L))])
def code(A):
    B=np.minimum(A,6); B[A==9999]=7; B[A<0]=6; return B
cols=['#ffffff','#d3e1f3','#93b8e0','#4f82c0','#2a5a9a','#16396e','#081a3e','#f07814']
cm=ListedColormap(cols); no=BoundaryNorm(np.arange(-.5,8.5),8)
fig,ax=plt.subplots(1,2,figsize=(10.2,3.75),dpi=230)
for a,f,e,t in ((ax[0],('a0.txt','a1.txt'),(.9,3.4,-1.8,1.8),'masses 100, 10, 1'),(ax[1],('b0.txt','b1.txt'),(.3,5,-2.2,2.2),'masses 1, 1, 1')):
    A=code(lit(f)); print(t,A.shape,(A==7).sum())
    a.imshow(A,cmap=cm,norm=no,extent=e,aspect='auto',interpolation='nearest'); a.set_title(t,fontsize=10); a.set_xlabel('distance $y$ of the body 3',fontsize=9); a.set_ylabel('speed $v$',fontsize=9); a.tick_params(labelsize=8)
plt.tight_layout(w_pad=2); plt.savefig('figure.png')
