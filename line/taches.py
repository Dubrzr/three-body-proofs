# list of the tasks : every line is one command. S(E) depends on the interval of m only.
M=[0,1e-4,2e-4,4e-4,8e-4,.0016,.0032,.006,.010,.014,.018,.0215,.025,.029,.033,.037,.041,.0455,.05,.054,.058,.062,.066,.07,.074,.078,.082,.0865,.0909091]
L=[0,.02,.04,.06,.08,.1]
U=[(0,-.12,2.2),(.005,-.08,2.2),(.01,-.03,2.2),(.015,.02,2.2),(.025,.12,2.2),(.04,.22,2.0),(.05,.29,1.9),(.06,.33,1.7),(.07,.39,1.7),(.08,.42,1.6),(.0909091,.45,1.5)]
def s(m):
    for (a,u,v),(b,x,y) in zip(U,U[1:]):
        if a<=m<=b: t=(m-a)/(b-a); return round(u+t*(x-u),4),round(v+t*(y-v),4)
def Y0(m): return 1.12 if m<=.025 else 1.10 if m<=.05 else 1.08 if m<=.07 else 1.06
T=[]
for a,b in zip(M,M[1:]):
    y0=Y0(b);u,v=s(b);ys=[y0]
    while ys[-1]<1.26: ys.append(round(ys[-1]+.04,2))
    ys+=[1.4,1.5,1.6,1.8,2.1,3.3]
    ys=[y for i,y in enumerate(ys) if i==0 or y>ys[i-1]]
    for c,d in zip(L,L[1:]):
        for p,q in zip(ys,ys[1:]): T.append(f"H {a:g} {b:g} {c:g} {d:g} {p:g} {q:g} -1.95 1.95 {u:g} 0 {v:g} 0 9")
    for c,d in ((0,.05),(.05,.1)):
        for p,q in ((0,.3),(.3,.6),(.6,.8),(.8,.95),(.95,y0)): T.append(f"I {a:g} {b:g} {c:g} {d:g} {p:g} {q:g} -3.5 0 9")
    for c,d in ((0,.05),(.05,.1)):
        for p,q in ((y0,1.5),(1.5,2),(2,3.3),(3.3,4)): T.append(f"F {a:g} {b:g} {c:g} {d:g} {p:g} {q:g} -1.95 1.95 {y0:g} 9")
T.append("G 0 .0909091 0 .1 0 .25 -1 1 9")
import random; random.seed(1); random.shuffle(T)
open('taches.txt','w').write("\n".join(T)+"\n"); print(len(T),sum(t[0]=='H' for t in T))
