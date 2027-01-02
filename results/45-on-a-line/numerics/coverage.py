# reads the outputs of the tasks and checks, with exact decimal numbers, that the boxes cover everything needed for (A), (B), (C)
import sys
from fractions import Fraction as Q
from collections import defaultdict
L=[l.rstrip("\n") for f in sys.argv[1:] for l in open(f)]; bad=[l for l in L if '| OK' not in l]
print(len(L),"tasks,",len(bad),"without OK")
for l in bad[:20]: print("  ",l[:200])
def covers(iv,a,b):   # do the closed intervals cover [a,b] ?
    x=a
    for p,q in sorted(iv):
        if p>x: return False
        x=max(x,q)
        if x>=b: return True
    return x>=b
T=defaultdict(list); box=defaultdict(int); sec=defaultdict(int)
for l in L:
    c,t,r=[x.strip() for x in l.split('|',2)]
    if not r.startswith('OK'): continue
    w=c.split(); T[w[0]].append((w[1:],r)); box[w[0]]+=int(r.split('boites')[1].split()[0]); sec[w[0]]+=int(t.split()[0])
MAX_M=Q(1,11); MAX_L=Q(1,10)
# Y depends on the interval of m : read from the tasks F (argument Y0) ; it must be the same everywhere for the same interval of m
Y={}
for w,r in T['F']:
    k=(w[0],w[1]); assert Y.setdefault(k,w[8])==w[8]
S={}
for w,r in T['H']:
    k=(w[0],w[1]); assert S.setdefault(k,tuple(w[8:12]))==tuple(w[8:12]),"S is not the same"
ms=sorted((Q(a),Q(b),a,b) for a,b in Y); assert covers([(a,b) for a,b,_,_ in ms],Q(0),MAX_M); print("intervals of m2 :",len(ms),", they cover [0,1/11]")
ok=True
def rect(items,wanted,name,k):   # items : list of (l0,l1,y0,y1) ; for every elementary interval of l, the y must be covered
    global ok
    cuts=sorted({x for i in items for x in i[:2]}); 
    if not covers([i[:2] for i in items],Q(0),MAX_L): ok=False; print("l not covered",name,k); return
    for a,b in zip(cuts,cuts[1:]):
        iv=[(i[2],i[3]) for i in items if i[0]<=a and i[1]>=b]
        if not covers(iv,*wanted): ok=False; print("not covered",name,k,a,b)
for _,_,a,b in ms:
    y0=Q(Y[a,b]); sel=lambda p:[w for w,r in T[p] if (w[0],w[1])==(a,b)]
    rect([tuple(map(Q,w[2:6])) for w in sel('H') if Q(w[6])<=Q('-1.95') and Q(w[7])>=Q('1.95')],(y0,Q('3.3')),'B',(a,b))
    rect([tuple(map(Q,w[2:6])) for w in sel('I') if Q(w[6])<=Q('-3.5') and Q(w[7])>=0],(Q(0),y0),'A',(a,b))
    rect([tuple(map(Q,w[2:6])) for w in sel('F') if Q(w[6])<=Q('-1.95') and Q(w[7])>=Q('1.95')],(y0,Q(4)),'C',(a,b))
# the interval of v is large enough : V(y)^2 = 2M(m1/(y+m2)+m2/(y-m1)) <= 2(1+m2/10)(1/Y+m2/(Y-1+m2))  for y >= Y
for _,_,a,b in ms:
    y0=Q(Y[a,b]); ok&= 2*(1+Q(b)/10)*(1/y0+Q(b)/(y0-1+Q(a))) < Q('1.95')**2
ok&= 2*(1+MAX_M/10)*(Q(1,4)+MAX_M/3) < 1
# beyond 3.3 the next collision is never a meeting
far=[int(r.split('sous Y0')[1].split()[0]) for w,r in T['F'] if Q(w[4])>=Q('3.3')]; print("C, y>=3.3 : boxes stopped before the collision :",sum(far)); ok&=(sum(far)==0)
w,r=T['G'][0]; ok&=(Q(w[0])==0 and Q(w[1])>=MAX_M and Q(w[2])==0 and Q(w[3])>=MAX_L and Q(w[4])==0 and Q(w[5])>=Q(1,4) and Q(w[6])<=-1 and Q(w[7])>=1)
print("coverage :","COMPLETE" if ok and not bad else "INCOMPLETE")
for p,n in (('I','A'),('H','B'),('F','C, y<=4'),('G','C, y>=4')): print(n,":",len(T[p]),"tasks,",box[p],"boxes,",round(sec[p]/3600,1),"hours")
