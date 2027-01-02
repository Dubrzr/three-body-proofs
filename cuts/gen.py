# cut a search in parts : python3 gen.py NAME N FUEL COST OVERHEAD DIR < plan   (lines "path steps")
import sys
name,n,fuel,C,ov,out=sys.argv[1],int(sys.argv[2]),int(sys.argv[3]),int(sys.argv[4]),float(sys.argv[5]),sys.argv[6]
size={}
for l in sys.stdin:
    f=l.split()
    if not f or f[0] in('TOTAL','ECHEC'):
        assert not f or (f[0]=='TOTAL' and f[4]=='0'),l
        continue
    p='' if f[0]=='-' else f[0]; size[p]=int(f[1])
# a path which is the beginning of another one is not expected
for L in range(max(map(len,size)),0,-1):
    for p in [p for p in size if len(p)==L and p[-1]=='0']:
        q=p[:-1]+'1'
        if q in size and size[p]+size[q]+1<=C and p in size:
            s=size.pop(p)+size.pop(q)+1; size[p[:-1]]=s
def cov(ps):
    st=set(ps)
    from functools import lru_cache
    pre=set()
    for p in st:
        for k in range(len(p)+1): pre.add(p[:k])
    def go(p): return True if p in st else (p in pre and go(p+'0') and go(p+'1'))
    sys.setrecursionlimit(10000); return go('')
assert cov(size),"the parts do not cover everything"
cost=lambda p: size[p]+ov*(len(p)+1)
parts=[]; 
import heapq
tot=sum(map(cost,size)); K=max(1,int(tot/C)+1)
h=[(0.0,k) for k in range(K)]; parts=[[] for _ in range(K)]
for p in sorted(size,key=cost,reverse=True):
    c,k=heapq.heappop(h); parts[k].append(p); heapq.heappush(h,(c+cost(p),k))
import os
os.makedirs(out,exist_ok=True)
for k,ps in enumerate(parts):
    l='; '.join(str(int('1'+p,2)) for p in sorted(ps))
    open(f'{out}/{name}_{k}.v','w').write(f"From Coq Require Import ZArith List.\nRequire Import Cover.\nImport ListNotations.\nDefinition l := [{l}]%positive.\nLemma p : parts {n} {fuel} l = true.\nProof. vm_cast_no_check (eq_refl true). Qed.\n")
W={4:'Four',5:'Five',6:'Six',7:'Seven'}[n]; w=W.lower()
d=max(map(len,size))+1
ks=range(len(parts))
def app(ks):
    ks=list(ks)
    if len(ks)==1: return f"{name}_{ks[0]}.l",f"{name}_{ks[0]}.p"
    a,b=app(ks[:len(ks)//2]),app(ks[len(ks)//2:]); return f"({a[0]} ++ {b[0]})",f"(parts_app _ _ _ _ {a[1]} {b[1]})"
L,P=app(ks)
open(f'{out}/{W}.v','w').write(f"(* {W} stars : the search, done by Coq in {len(parts)} parts, which cover everything. *)\nFrom Coq Require Import ZArith Arith List.\nRequire Import Sym Cover.\nRequire "+' '.join(f'{name}_{k}' for k in ks)+f".\nDefinition all : list positive := {L}.\nLemma all_ok : parts {n} {fuel} all = true.\nProof. exact {P}. Qed.\nTheorem {w} : target {n}.\nProof. apply (parts_target {n} {d} {fuel} all); [repeat constructor|vm_cast_no_check (eq_refl true)|exact all_ok]. Qed.\n")
m=[sum(map(cost,ps)) for ps in parts]
print(len(size),'paths',len(parts),'parts, steps',sum(size.values()),'cost min max',int(min(m)),int(max(m)),'depth',d)
