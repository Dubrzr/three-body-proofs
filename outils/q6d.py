# q6d.py NN : cases restantes de la question 6. Pour chaque case : plan de vol (gen2n, sens de coupe corrige), puis verification par Coq.
# Une case trop chere est coupee en deux, dans le sens que le plan de vol demande. Rien n'est cru sans Coq.
import sys,os,json,subprocess,threading,time,lzma
N=sys.argv[1]; R=os.environ['RAC']; FIN=time.time()+float(os.environ.get('DUREE','18600')); NW=int(os.environ.get('NW','4')); TL=float(os.environ.get('TL','350')); CMAX=4600
S=R+'/sortie'; T='/tmp/q6d'; os.makedirs(S+'/cert',exist_ok=True); os.makedirs(T,exist_ok=True)
E=dict(os.environ,RHOB='.1995',ZB='.0498',ZAB='.00695',EB='.00495',DLX='5',CP='80',EMAX='1e-4',PB='56',DIRF='1',TLIM=str(TL))
H='''From Coq Require Import ZArith List Bool. From Bignums Require Import BigN BigZ. Require Import Num Poly Pas Compte Depart Loc Tub Feu Case Pave. Import ListNotations. Open Scope bigZ_scope.
'''
pile=[(tuple(c),0) for c in json.load(open(R+'/taches6/'+N+'.json'))]; laisse=[]; L=threading.Lock(); cours=[0]; bil={'ok':0,'coupe':0,'refus':0}
def enfants(c,d):
    i,a,j,b=c
    return [(2*i,a+1,j,b),(2*i+1,a+1,j,b)] if d==0 else [(i,a,2*j,b+1),(i,a,2*j+1,b+1)]
def dit(o): print(json.dumps(o),flush=True)
def une(c):
    m='%d_%d_%d_%d'%c; f=T+'/c_'+m+'.txt'; t0=time.time()
    r=subprocess.run([R+'/gen/gen2n']+[str(x) for x in c],env=dict(E,OUT=f),capture_output=True,text=True)
    try: o=json.loads(r.stdout)
    except Exception: o={'ok':False,'dir':-1,'err':(r.stdout+r.stderr)[-200:]}
    g=round(time.time()-t0); d=o.get('dir',-1); d=d if d in (0,1) else 0
    if not o['ok'] or o['coq']>CMAX:
        dit({'q6d':m,'coupe':d,'gen':g,'plan':o.get('coq',0)}); return 'coupe',enfants(c,d)
    a=open(f).read(); z='%d%%Z %d%%Z %d%%Z %d%%Z'%c; n='Ced_'+m; t1=time.time()
    open(T+'/'+n+'.v','w').write(H+'Definition a_%s : arbre 2 := %s.\nLemma v_%s : cv %s a_%s = true. Proof. native_cast_no_check (eq_refl true). Qed.\nLemma c_%s : Ce %s. Proof. exact (ce_ok %s a_%s eq_refl v_%s). Qed.\n'%(m,a,m,z,m,m,z,z,m,m))
    r=subprocess.run('ulimit -s unlimited; . outils/env.sh; $COQN -R lib "" -R carte "" -R %s "" %s/%s.v > %s/%s.log 2>&1'%(T,T,n,T,n),shell=True,cwd=R,executable='/bin/bash')
    k=r.returncode; w=open(T+'/'+n+'.log').read()[-300:] if k else ''
    dit({'q6d':m,'code':k,'gen':g,'plan':round(o['coq']),'coq':round(time.time()-t1),'feuilles':o['fi'],**({'log':w} if k else {})})
    if k==0: lzma.open(S+'/cert/c_'+m+'.txt.xz','wt').write(a)
    for x in ('.v','.vo','.vok','.vos','.glob','.log'):
        try: os.remove(T+'/'+n+x)
        except OSError: pass
    return ('ok',[]) if k==0 else ('refus',enfants(c,d))
def ouvrier():
    while True:
        with L:
            if time.time()>FIN or (not pile and cours[0]==0): return
            c=pile.pop() if pile else None
            if c: cours[0]+=1
        if c is None: time.sleep(3); continue
        c,n=c
        try: q,e=une(c)
        except Exception as x: dit({'q6d':str(c),'erreur':str(x)[:200]}); q,e='refus',[]
        n+=q=='refus'
        with L:
            cours[0]-=1; bil[q]+=1
            if q=='refus' and (n>2 or not e): laisse.append(c)   # trois refus de suite : on n'insiste pas
            else: pile.extend((x,n) for x in e)
th=[threading.Thread(target=ouvrier) for _ in range(NW)]
for t in th: t.start()
for t in th: t.join()
dit({'fin':N,'bilan':bil,'reste':[c for c,_ in pile],'laisse':laisse})
