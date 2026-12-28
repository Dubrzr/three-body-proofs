# tube8.py NN : controle du tube de sortie du bloc. Chaque case (quoi,j,sg,v0,v1,g0,g1) de taches8/NN.json : plan de vol, puis Coq ; sinon, couper en deux.
import sys,os,json,subprocess,threading,time,lzma
N=sys.argv[1]; R=os.environ['RAC']; FIN=time.time()+float(os.environ.get('DUREE','18600')); NW=int(os.environ.get('NW','4'))
S=R+'/sortie'; T='/tmp/tube8'; os.makedirs(S+'/cert',exist_ok=True); os.makedirs(T,exist_ok=True); CMAX=1200; TL=float(os.environ.get('TL','60'))
H='''From Coq Require Import ZArith List Bool. From Bignums Require Import BigN BigZ. Require Import Num Poly Pas Loc Tub Case Regles Blocg Concl6 Casg Sortes. Import ListNotations. Open Scope bigZ_scope.
'''
L=threading.Lock(); cours=[0]; bil={'ok':0,'coupe':0,'refus':0}; laisse=[]
pile=[(tuple(c),0) for c in json.load(open(R+'/taches8/'+N+'.json'))]
def dit(o): print(json.dumps(o),flush=True)
def sg_(x): return ('n%d'%-x) if x<0 else str(x)
def nom(c): return '%s_%d_%s_%s_%s_%s_%s'%(c[0],c[1],'p' if c[2]>0 else 'm',*map(sg_,c[3:]))
def types(c):
    q,j,s,v0,v1=c[:5]; m=(v0+v1)/2/65536/.19994; a,b=(j+1)%3,(j+2)%3
    if s>0: r=['B%d'%j]
    else:
        loin=a if m>.5 else b; r=['A%d'%j,'B%d'%loin] if .2<m<.8 else ['B%d'%loin,'A%d'%j]
    return r+[x for x in('A0','A1','A2','B0','B1','B2') if x not in r]
def plan(dec,c,tl):
    f=T+'/%s_%s.txt'%(dec,nom(c)); r=subprocess.run([R+'/fifo/gen/tub']+[str(x) for x in c[1:]],env=dict(os.environ,EMAX='3e-3',DG='6',DIRF='1',DEC=dec,TLIM=str(tl),OUT=f),capture_output=True,text=True)
    try: o=json.loads(r.stdout)
    except Exception: o={'ok':False,'dir':-1,'t':0}
    o['f']=f; return o
CQ=lambda d: 'T3' if d=='T3' else '(%s%s %s)'%(d[0],d[1],d[2])
def coq(c,O,t):
    m=nom(c); q,j,s=c[:3]; z='%d %s '%(j,'true' if s>0 else 'false')+' '.join('(%d)%%Z'%x for x in c[3:]); v=H
    for d,o in O: v+='Definition a_%s_%s : arbre 4 := %s.\nLemma v_%s_%s : tubg %s %s a_%s_%s = true. Proof. native_cast_no_check (eq_refl true). Qed.\n'%(d,m,open(o['f']).read(),d,m,CQ(d),z,d,m)
    ok=lambda d:'(ct_ok %s %s a_%s_%s eq_refl v_%s_%s)'%(CQ(d),z,d,m,d,m)
    if q=='T3': v+='Lemma c_%s : Ct Q3 %s. Proof. exact %s. Qed.\n'%(m,z,ok('T3'))
    else:
        r=int(t[1]); v+='Lemma c_%s : Ct Q5 %s. Proof. exact (ct_%s %d %s (%s) %s %s). Qed.\n'%(m,z,t[0],r,z,{0:'Nat.lt_0_succ 2',1:'proj1 (Nat.ltb_lt 1 3) eq_refl',2:'le_n 3'}[r],ok(O[0][0]),ok(O[1][0]))
    n='C_'+m; open(T+'/'+n+'.v','w').write(v); t1=time.time()
    r=subprocess.run('ulimit -s unlimited; . outils/env.sh; $COQN -R lib "" -R fifo/coq "" -R %s "" %s/%s.v > %s/%s.log 2>&1'%(T,T,n,T,n),shell=True,cwd=R,executable='/bin/bash')
    x={'code':r.returncode,'coq':round(time.time()-t1)}
    if r.returncode: x['log']=open(T+'/'+n+'.log').read()[-300:]
    for e in ('.v','.vo','.vok','.vos','.glob','.log'):
        try: os.remove(T+'/'+n+e)
        except OSError: pass
    return x
def enfants(c,d):
    q,j,s,a,b,g,h=c
    if d==0: w=(a+b)//2; return [(q,j,s,a,w,g,h),(q,j,s,w,b,g,h)]
    w=(g+h)//2; return [(q,j,s,a,b,g,w),(q,j,s,a,b,w,h)]
def une(c):
    d=-1; t0=time.time(); large=lambda: 0 if c[4]-c[3]>=c[6]-c[5] else 1
    for k,t in enumerate(['T3'] if c[0]=='T3' else types(c)):
        O=[]
        for dec in ([t] if t=='T3' else [t[0]+'2'+t[1],t[0]+'1'+t[1]]):
            o=plan(dec,c,TL if k<2 else 6)
            if not o['ok'] or o['coq']>CMAX: 
                if k==0: d=o.get('dir',-1)
                break
            O.append((dec,o))
        if len(O)<(1 if t=='T3' else 2): continue
        O=O[::-1]; inf={'tube':nom(c),'sorte':t,'gen':round(time.time()-t0),'plan':round(sum(o['coq'] for _,o in O))}; inf.update(coq(c,O,t)); dit(inf)
        if inf['code']: return 'refus',enfants(c,large())
        lzma.open(S+'/cert/%s_%s.txt.xz'%(t,nom(c)),'wt').write('\n@@\n'.join(open(o['f']).read() for _,o in O))
        for _,o in O: os.remove(o['f'])
        return 'ok',[]
    if d not in(0,1): d=large()
    if min(c[4]-c[3],c[6]-c[5])<20: dit({'tube':nom(c),'trop_petite':1}); return 'refus',[]
    return 'coupe',enfants(c,d)
def ouvrier():
    while True:
        with L:
            if time.time()>FIN or (not pile and cours[0]==0): return
            c=pile.pop() if pile else None
            if c: cours[0]+=1
        if c is None: time.sleep(1); continue
        c,n=c
        try: q,e=une(c)
        except Exception as x: dit({'tube':nom(c),'erreur':repr(x)[:200]}); q,e='refus',[]
        n+=q=='refus'
        with L:
            cours[0]-=1; bil[q]+=1
            if q=='refus' and (n>2 or not e): laisse.append(c)
            else: pile.extend((x,n) for x in e)
th=[threading.Thread(target=ouvrier) for _ in range(NW)]
for t in th: t.start()
for t in th: t.join()
dit({'fin':N,'bilan':bil,'reste':[c for c,_ in pile],'laisse':laisse})
