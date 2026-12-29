# fifo.py NN : pave les departs V,T pour la regle « abcb -> a ». Chaque case : deviner sa sorte (A, B, C ou S), chercher un plan de vol, puis le faire verifier par Coq. Sinon, couper.
import sys,os,json,subprocess,threading,time,lzma
N=sys.argv[1]; R=os.environ['RAC']; FIN=time.time()+float(os.environ.get('DUREE','18600')); NW=int(os.environ.get('NW','4')); COQ=os.environ.get('SANS_COQ')!='1'
S=R+'/sortie'; T='/tmp/fifo'; os.makedirs(S+'/cert',exist_ok=True); os.makedirs(T,exist_ok=True)
E=dict(os.environ,RHOB='.1995',ZB='.0498',ZAB='.00695',EB='.00495',DLX='5',CP='80',EMAX='1e-4',PB='56',DIRF='1'); CMAX=1500; TL=float(os.environ.get('TL','25'))
H='''From Coq Require Import ZArith List Bool. From Bignums Require Import BigN BigZ. Require Import Num Poly Pas Compte Depart Case Pave Regles Blocg Concl6 Casg Sortes. Import ListNotations. Open Scope bigZ_scope.
'''
L=threading.Lock(); cours=[0]; bil={'ok':0,'coupe':0,'refus':0}; laisse=[]
pile=[(tuple(c),0) for c in json.load(open(R+'/'+os.environ.get('TACHES','taches7')+'/'+N+'.json'))]
def dit(o): print(json.dumps(o),flush=True)
class Mots:
    def __init__(s): s.p=subprocess.Popen([R+'/fifo/gen/mots5'],stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True)
    def __call__(s,V,T): s.p.stdin.write('%.17g %.17g\n'%(V,T)); s.p.stdin.flush(); return s.p.stdout.readline().strip()
def estA(w): 
    k=w.find('3',1); return w[0]=='3' and 1<=k<=3 and len(set(w[1:k]))==k-1
def estB(w): return set(w[:2])=={'2','3'} and sorted(w[:5])==list('12233')
def estC(w): return '1' not in w[:3] and '.' not in w[:3]
def sortes(c,M):
    i,a,j,b=c; v0=1-(i+1)/2**a; v1=1-i/2**a; t0=j/2**b; t1=(j+1)/2**b
    W=[M(min(1-1e-9,max(1e-9,v0+(v1-v0)*x)),min(1-1e-9,max(1e-9,t0+(t1-t0)*y))) for x,y in((.5,.5),(.02,.02),(.02,.98),(.98,.02),(.98,.98),(.5,.02),(.5,.98),(.02,.5),(.98,.5))]
    r=[]
    if v0>=.9 and t0>=.9: r.append('S')
    if all(map(estC,W)): r.append('C')
    if all(map(estA,W)): r.append('A')
    if all(map(estB,W)): r.append('B')
    return r,W
def enfants(c,d):
    i,a,j,b=c
    return [(2*i,a+1,j,b),(2*i+1,a+1,j,b)] if d==0 else [(i,a,2*j,b+1),(i,a,2*j+1,b+1)]
PH={'A':('A12','A22'),'B':('B10','B20'),'C':('C0',),'S':('S',)}
CQ={'A12':'(acquis (A1 2)) rien','A22':'(acquis (A2 2)) (blocN 0 1)','B10':'(acquis (B1 0)) rien','B20':'(acquis (B2 0)) (blocN 1 1)','C0':'(acquis (C0 0)) rien','S':'rien (blocN 0 0)'}
def plan(dec,c,tl):
    f=T+'/%s_%d_%d_%d_%d.txt'%((dec,)+c); r=subprocess.run([R+'/fifo/gen/gen']+[str(x) for x in c],env=dict(E,OUT=f,DEC=dec,TLIM=str(tl)),capture_output=True,text=True)
    try: o=json.loads(r.stdout)
    except Exception: o={'ok':False,'dir':-1,'t':0}
    o['f']=f; return o
def une(c,M):
    m='%d_%d_%d_%d'%c; so,W=sortes(c,M); d=-1; t0=time.time()
    for s in sorted(so,key=lambda x:'SACB'.index(x) if c[2]>=2**c[3]-2 else 'ACBS'.index(x)):
        O=[]
        for dec in reversed(PH[s]):
            o=plan(dec,c,6 if s=='S' else TL)
            if not o['ok'] or o['coq']>CMAX: d=o.get('dir',-1); break
            O.append((dec,o))
        if len(O)<len(PH[s]): continue
        g=time.time()-t0; z=' '.join('%d%%Z'%x for x in c); t=H; O=O[::-1]
        for k,(dec,o) in enumerate(O): t+='Definition a%d_%s : arbre 2 := %s.\nLemma v%d_%s : cvg %s %s a%d_%s = true. Proof. native_cast_no_check (eq_refl true). Qed.\n'%(k,m,open(o['f']).read(),k,m,CQ[dec],z,k,m)
        p={'A':'nx_A 2 %s (le_n 3) (c_acq (A1 2) %s a0_%s eq_refl v0_%s) (c_blo (A2 2) 0 1 %s a1_%s t3 eq_refl eq_refl v1_%s)'%(z,z,m,m,z,m,m),'B':'nx_B 0 %s (Nat.lt_0_succ 2) (c_acq (B1 0) %s a0_%s eq_refl v0_%s) (c_blo (B2 0) 1 1 %s a1_%s t3 eq_refl eq_refl v1_%s)'%(z,z,m,m,z,m,m),'C':'nx_C 0 %s (Nat.lt_0_succ 2) (c_acq (C0 0) %s a0_%s eq_refl v0_%s)'%(z,z,m,m),'S':'c_S %s a0_%s t5 eq_refl v0_%s'%(z,m,m)}[s]
        t+='Lemma n_%s : TUBE3 -> TUBE5 -> Bx NX %s. Proof. intros t3 t5. exact (%s). Qed.\n'%(m,z,p)
        inf={'fifo':m,'sorte':s,'gen':round(g),'plan':round(sum(o['coq'] for _,o in O)),'feuilles':sum(o['fi']+o['bl'] for _,o in O)}
        if COQ:
            n='N_'+m; open(T+'/'+n+'.v','w').write(t); t1=time.time()
            r=subprocess.run('ulimit -s unlimited; . outils/env.sh; $COQN -R lib "" -R fifo/coq "" -R %s "" %s/%s.v > %s/%s.log 2>&1'%(T,T,n,T,n),shell=True,cwd=R,executable='/bin/bash')
            inf['code']=r.returncode; inf['coq']=round(time.time()-t1)
            if r.returncode: inf['log']=open(T+'/'+n+'.log').read()[-300:]
            for x in ('.v','.vo','.vok','.vos','.glob','.log'):
                try: os.remove(T+'/'+n+x)
                except OSError: pass
        dit(inf)
        if COQ and inf['code']: return 'refus',enfants(c,0 if c[1]<=c[3] else 1)
        lzma.open(S+'/cert/%s_%s.txt.xz'%(s,m),'wt').write('\n@@\n'.join(open(o['f']).read() for _,o in O))
        for _,o in O: os.remove(o['f'])
        return 'ok',[]
    if d not in (0,1): d=0 if c[1]<=c[3] else 1
    if max(c[1],c[3])>=22: dit({'fifo':m,'trop_petite':W}); return 'refus',[]
    return 'coupe',enfants(c,d)
def ouvrier():
    M=Mots()
    while True:
        with L:
            if time.time()>FIN or (not pile and cours[0]==0): return
            c=pile.pop() if pile else None
            if c: cours[0]+=1
        if c is None: time.sleep(1); continue
        c,n=c
        try: q,e=une(c,M)
        except Exception as x: dit({'fifo':str(c),'erreur':repr(x)[:200]}); q,e='refus',[]; M=Mots()
        n+=q=='refus'
        with L:
            cours[0]-=1; bil[q]+=1
            if q=='refus' and (n>2 or not e): laisse.append(c)
            else: pile.extend((x,n) for x in e)
th=[threading.Thread(target=ouvrier) for _ in range(NW)]
for t in th: t.start()
for t in th: t.join()
dit({'fin':N,'bilan':bil,'reste':[c for c,_ in pile],'laisse':laisse})
