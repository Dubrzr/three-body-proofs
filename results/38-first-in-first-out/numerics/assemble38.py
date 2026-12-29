#!/usr/bin/env python3
# assemble38.py [essai] : des certificats acceptes (fifo/cert/*.xz + journaux) aux fichiers Coq du resultat XXXVIII. « essai » : les cases manquantes sont admises (test seulement).
import json,glob,re,sys,os,lzma
sys.setrecursionlimit(20000); ESSAI='essai' in sys.argv
J='/home/claude/calculs_journaux/'; C='/home/claude/calculs/fifo/cert/'; D='/home/claude/fifo/pub/coq/'; os.makedirs(D,exist_ok=True)
for f in glob.glob(D+'Cases*.v')+glob.glob(D+'Tube*.v')+[D+'Fin38.v']:
    if os.path.exists(f): os.remove(f)
B={};U={}
for run in open('/home/claude/calculs/collecte/runs.txt').read().split()+['local']:
    for f in glob.glob(J+run+'/*.txt'):
        for l in open(f,errors='ignore'):
            m=re.search(r'(\{"(fifo|tube)".*\})',l)
            if not m: continue
            o=json.loads(m.group(1))
            if o.get('code',0)!=0 or 'sorte' not in o and 'fifo' in o: continue
            if 'fifo' in o: B[tuple(map(int,o['fifo'].split('_')))]=(o['sorte'],o.get('coq',int(o.get('plan',300)*1.3)+20))
            else:
                q,j,s,*r=o['tube'].split('_'); U[(q,int(j),1 if s=='p' else -1)+tuple(int(x.replace('n','-')) for x in r)]=(o['sorte'],o['coq'])
print(len(B),'cases de depart,',len(U),'cases du tube')
# --- redites (une case acceptee contenue dans une autre) : on garde la plus grande
def dans(c,d): i,a,j,b=c;I,A,JJ,BB=d; return c!=d and a>=A and b>=BB and (i>>(a-A))==I and (j>>(b-BB))==JJ
def lit(n): return lzma.open(C+n+'.txt.xz','rt').read().split('\n@@\n')
H='''From Coq Require Import ZArith List Bool. From Bignums Require Import BigN BigZ. Require Import Num Poly Pas %sCase Regles Blocg Concl6 Casg Sortes. Import ListNotations. Open Scope bigZ_scope.
'''
CQ={'A':('(acquis (A1 2)) rien','(acquis (A2 2)) (blocN 0 1)'),'B':('(acquis (B1 0)) rien','(acquis (B2 0)) (blocN 1 1)'),'C':('(acquis (C0 0)) rien',),'S':('rien (blocN 0 0)',)}
def texteB(c,s):
    m='%d_%d_%d_%d'%c; z=' '.join('%d%%Z'%x for x in c); t=''
    for k,(a,q) in enumerate(zip(lit(s+'_'+m),CQ[s])): t+='Definition a%d_%s : arbre 2 := %s.\nLemma v%d_%s : cvg %s %s a%d_%s = true. Proof. native_cast_no_check (eq_refl true). Qed.\n'%(k,m,a.strip(),k,m,q,z,k,m)
    p={'A':'nx_A 2 %s (le_n 3) (c_acq (A1 2) %s a0_%s eq_refl v0_%s) (c_blo (A2 2) 0 1 %s a1_%s t3 eq_refl eq_refl v1_%s)'%(z,z,m,m,z,m,m),'B':'nx_B 0 %s (Nat.lt_0_succ 2) (c_acq (B1 0) %s a0_%s eq_refl v0_%s) (c_blo (B2 0) 1 1 %s a1_%s t3 eq_refl eq_refl v1_%s)'%(z,z,m,m,z,m,m),'C':'nx_C 0 %s (Nat.lt_0_succ 2) (c_acq (C0 0) %s a0_%s eq_refl v0_%s)'%(z,z,m,m),'S':'c_S %s a0_%s t5 eq_refl v0_%s'%(z,m,m)}[s]
    return t+'Lemma n_%s : TUBE3 -> TUBE5 -> Bx NX %s. Proof. intros t3 t5. exact (%s). Qed.\n'%(m,z,p)
sg_=lambda x: ('n%d'%-x) if x<0 else str(x)
nomU=lambda c:'%s_%d_%s_%s_%s_%s_%s'%(c[0],c[1],'p' if c[2]>0 else 'm',*map(sg_,c[3:]))
zU=lambda c:'%d %s '%(c[1],'true' if c[2]>0 else 'false')+' '.join('(%d)%%Z'%x for x in c[3:])
def texteU(c,s):
    m=nomU(c); z=zU(c); D_=['T3'] if s=='T3' else [s[0]+'1'+s[1],s[0]+'2'+s[1]]; t=''; q=lambda d:'T3' if d=='T3' else '(%s%s %s)'%(d[0],d[1],d[2])
    for d,a in zip(D_,lit(s+'_'+m)): t+='Definition a_%s_%s : arbre 4 := %s.\nLemma v_%s_%s : tubg %s %s a_%s_%s = true. Proof. native_cast_no_check (eq_refl true). Qed.\n'%(d,m,a.strip(),d,m,q(d),z,d,m)
    ok=lambda d:'(ct_ok %s %s a_%s_%s eq_refl v_%s_%s)'%(q(d),z,d,m,d,m)
    if s=='T3': return t+'Lemma c_%s : Ct Q3 %s. Proof. exact %s. Qed.\n'%(m,z,ok('T3'))
    r=int(s[1]); return t+'Lemma c_%s : Ct Q5 %s. Proof. exact (ct_%s %d %s (%s) %s %s). Qed.\n'%(m,z,s[0],r,z,{0:'Nat.lt_0_succ 2',1:'proj1 (Nat.ltb_lt 1 3) eq_refl',2:'le_n 3'}[r],ok(D_[0]),ok(D_[1]))
# --- arbre des departs : le recouvrement dyadique le moins cher, parmi toutes les cases acceptees
T=[]; adm=[]; utilB=set(); anc={}
for (i_,a_,j_,b_) in B:
    for a in range(a_+1):
        for b in range(b_+1): anc[(i_>>(a_-a),a,j_>>(b_-b),b)]=1
memo={}
def enf(c,d): i,a,j,b=c; return [(2*i,a+1,j,b),(2*i+1,a+1,j,b)] if d==0 else [(i,a,2*j,b+1),(i,a,2*j+1,b+1)]
INF=1e18
def best(c):
    if c in memo: return memo[c]
    if c not in anc: r=(1e9*2.0**(-c[1]-c[3])*256+50 if ESSAI else INF,'adm')
    else:
        r=(B[c][1]+1,'case') if c in B else (1e9*2.0**(-c[1]-c[3])*256+50 if ESSAI else INF,'adm')
        if r[1]!='case' or True:
            for d in (0,1):
                k=enf(c,d)
                if k[0] not in anc and k[1] not in anc: continue
                if not ESSAI and (k[0] not in anc or k[1] not in anc): continue
                t=best(k[0])[0]+best(k[1])[0]
                if t<r[0]: r=(t,d)
    memo[c]=r; return r
def noeud(c):
    t,q=best(c)
    if q=='case': utilB.add(c); return
    if q=='adm': assert ESSAI,('trou',c); adm.append(c); return
    d=q; k=enf(c,d)
    for y in k: noeud(y)
    nm=lambda x:'%d_%d_%d_%d'%x
    T.append('Lemma n_%s : TUBE3 -> TUBE5 -> Bx NX %s. Proof. intros t3 t5. exact (bx_%s NX %s eq_refl (n_%s t3 t5) (n_%s t3 t5)). Qed.\n'%(nm(c),' '.join('%d%%Z'%x for x in c),'ab'[d],' '.join('%d%%Z'%x for x in c),nm(k[0]),nm(k[1])))
if not ESSAI and best((0,0,0,0))[0]>=INF:
    R=[(i,4,j,4) for i in range(16) for j in range(16) if best((i,4,j,4))[0]>=INF]; print('pas encore couvertes :',R); sys.exit(1)
noeud((0,0,0,0))
if 'cout' in sys.argv:
    import math
    from collections import Counter
    print('cout total des departs %d s, %d cases'%(sum(B[c][1] for c in utilB),len(utilB)))
    for r,x0,t0 in (((0,15),0,1),((7,15),.469595,1),((0,4),0,.2530)):
        D=Counter();M=Counter()
        for c in utilB:
            i,a,j,b=c
            if (i>>(a-4),j>>(b-4))==r: e=int(-math.log2(max(abs((i+.5)/2**a-x0),abs((j+.5)/2**b-t0)))); D[e]+=B[c][1];M[e]+=1
        print(r,{e:(M[e],D[e]) for e in sorted(D)})
    sys.exit()
# --- le tube : coupes franches
TT=[]; admU=[]; utilU=set()
def aire(c): return (c[4]-c[3])*(c[6]-c[5])
def inc(x,c): return x[:3]==c[:3] and x[3]>=c[3] and x[4]<=c[4] and x[5]>=c[5] and x[6]<=c[6]
G=[c for c in U if not any(d!=c and inc(c,d) for d in U)]
def tube(c,L):
    if c in L: utilU.add(c); return
    if ESSAI and not L: admU.append(c); return
    assert L,('trou',c)
    for d,(u,v) in enumerate(((3,4),(5,6))):
        for w in sorted({x[u] for x in L}|{x[v] for x in L},key=lambda w:abs(2*w-c[u]-c[v])):
            if not c[u]<w<c[v]: continue
            if all(x[v]<=w or x[u]>=w for x in L):
                A=list(c);A[v]=w;A=tuple(A);Z=list(c);Z[u]=w;Z=tuple(Z); LA=[x for x in L if inc(x,A)];LZ=[x for x in L if inc(x,Z)]
                if not ESSAI and (not LA or not LZ): continue
                tube(A,LA);tube(Z,LZ); q='Q3' if c[0]=='T3' else 'Q5'; e='true' if c[2]>0 else 'false'; z=lambda x:'(%d)%%Z'%x
                args=[z(c[3]),z(w),z(c[4]),z(c[5]),z(c[6])] if d==0 else [z(c[3]),z(c[4]),z(c[5]),z(w),z(c[6])]
                TT.append('Lemma c_%s : Ct %s %s. Proof. exact (ct_%s %s %d %s %s c_%s c_%s). Qed.\n'%(nomU(c),q,zU(c),'vg'[d],q,c[1],e,' '.join(args),nomU(A),nomU(Z))); return
    assert ESSAI,('pas de coupe',c,L[:3]); admU.append(c)
R=[(q,j,s,0,h,-4063,4063) for q in ('T3','NC') for j,s,h in ((2,1,6554),(2,-1,6554),(0,1,13107),(0,-1,13107))]
for r in R: tube(r,[x for x in G if inc(x,r)])
print('utiles :',len(utilB),'departs,',len(utilU),'tube ; admises :',len(adm),'departs,',len(admU),'tube')
# --- paquets
def paquets(L,pre,texte,entete,cap):
    L=sorted(L,key=lambda x:-x[2]); P=[]
    for c,s,t in L:
        k=next((p for p in P if p[0]+t<=cap),None)
        if k is None: k=[0,[]]; P.append(k)
        k[0]+=t;k[1].append((c,s))
    for n,(t,cs) in enumerate(P): open(D+'%s%02d.v'%(pre,n),'w').write(entete+''.join(texte(c,s) for c,s in sorted(cs)))
    return len(P)
CAP=float(os.environ.get('CAP','1100')); have=lambda n:os.path.exists(C+n+'.txt.xz')
if ESSAI: 
    adm+=[c for c in utilB if not have(B[c][0]+'_%d_%d_%d_%d'%c)]; admU+=[c for c in utilU if not have(U[c][0]+'_'+nomU(c))]; utilB-=set(adm); utilU-=set(admU)
nB=paquets([(c,)+B[c] for c in utilB],'Cases',texteB,'(* Departs : plans de vol verifies par le calcul (engendre). *)\n'+H%'Compte Depart Pave ',CAP)
nU=paquets([(c,)+U[c] for c in utilU],'Tube',texteU,'(* Sortie du voisinage du choc triple : plans de vol verifies par le calcul (engendre). *)\n'+H%'Loc Tub ',CAP)
nm=lambda x:'%d_%d_%d_%d'%x
t='(* Tous les departs, puis le theoreme (engendre). *)\nFrom Coq Require Import ZArith List Bool Reals Lra. Require Import Trois Case Pave Regles Blocg Concl6 Casg Sortes Dom6 Fin6 Tem6 TemC6.\n'
if nB+nU: t+='Require Import%s%s.\n'%(''.join(' Cases%02d'%k for k in range(nB)),''.join(' Tube%02d'%k for k in range(nU)))
t+=''.join('Axiom n_%s : TUBE3 -> TUBE5 -> Bx NX %s.\n'%(nm(c),' '.join('%d%%Z'%x for x in c)) for c in sorted(set(adm)))
t+=''.join('Axiom c_%s : Ct %s %s.\n'%(nomU(c),'Q3' if c[0]=='T3' else 'Q5',zU(c)) for c in sorted(set(admU)))
t+=''.join(TT)+''.join(T)
f=lambda q:' '.join('c_'+nomU((q,j,s,0,h,-4063,4063)) for j,s,h in ((2,1,6554),(2,-1,6554),(0,1,13107),(0,-1,13107)))
t+='''Theorem tube_trois : TUBE3. Proof. exact (tube3 %s). Qed.
Theorem tube_cinq : TUBE5. Proof. exact (tube5 %s). Qed.
Theorem tous_les_departs : DOM6. Proof. exact (dom_ (n_0_0_0_0 tube_trois tube_cinq)). Qed.
(* PREMIERE ENTREE, PREMIERE SORTIE. Trois masses egales lachees sans vitesse d'un vrai triangle. Si les quatre premiers alignements ont pour milieux a, b, c, b (trois corps differents a, b, c), alors le corps du milieu au cinquieme est a. *)
Theorem premiere_entree_premiere_sortie : forall (m:mouvement) (A B:R), newton m A B -> (A<0)%%R -> arret m 0%%R -> ~aligne m 0%%R -> forall t1 t2 t3 t4 t5, (0<t1)%%R -> (t1<t2)%%R -> (t2<t3)%%R -> (t3<t4)%%R -> (t4<t5)%%R -> (t5<B)%%R ->
 (forall t, (0<t<=t5)%%R -> aligne m t -> t = t1 \\/ t = t2 \\/ t = t3 \\/ t = t4 \\/ t = t5) -> forall a b c x, corps a -> corps b -> corps c -> corps x -> a<>b -> b<>c -> a<>c -> milieu m a t1 -> milieu m b t2 -> milieu m c t3 -> milieu m b t4 -> milieu m x t5 -> x = a.
Proof. intros. eapply (regle tous_les_departs m A B t1 t2 t3 t4 t5 a b c x); eassumption. Qed.
(* Et ce debut existe : un mouvement de Newton, lache de l'arret, dont les cinq premiers milieux sont 3, 2, 1, 2, 3. *)
Theorem ce_debut_existe : mot32123. Proof. exact mot_existe6. Qed.
Print Assumptions premiere_entree_premiere_sortie.
Print Assumptions ce_debut_existe.
'''%(f('T3'),f('NC'))
open(D+'Fin38.v','w').write(t); print(nB,'paquets de departs,',nU,'paquets du tube, noeuds',len(T),len(TT)); json.dump({'B':[[list(c),B[c][0],B[c][1]] for c in utilB],'U':[[list(c),U[c][0],U[c][1]] for c in utilU]},open('/home/claude/fifo/pub/choix.json','w'))
