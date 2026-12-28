# q6.py NOM TLIM i a j b [i a j b ...] : plans de vol de quelques cases de la question 6, puis verification par Coq (un fichier NOM.v)
import sys,os,json,subprocess,time
R=os.environ.get('RAC','.'); N=sys.argv[1]; TL=sys.argv[2]; w=[int(x) for x in sys.argv[3:]]; C=[tuple(w[k:k+4]) for k in range(0,len(w),4)]; D=R+'/sortie'; T='/tmp/q6/'+N; os.makedirs(T,exist_ok=True)
E=dict(os.environ,RHOB='.1995',ZB='.0498',ZAB='.00695',EB='.00495',DLX='5',CP='80',EMAX='1e-4',PB='56',TLIM=TL)
H='''From Coq Require Import ZArith List Bool. From Bignums Require Import BigN BigZ. Require Import Num Poly Pas Compte Depart Loc Tub Feu Case Pave. Import ListNotations. Open Scope bigZ_scope.
'''
t=H; coq=0; t0=time.time(); ko=[]
for c in C:
    m='%d_%d_%d_%d'%c; f=T+'/c_'+m+'.txt'; r=subprocess.run([R+'/gen/gen2n']+[str(x) for x in c],env=dict(E,OUT=f),capture_output=True,text=True)
    try: o=json.loads(r.stdout)
    except Exception: o={'ok':False,'err':(r.stdout+r.stderr)[-200:]}
    if not o['ok']: ko.append(c); continue
    coq+=o['coq']; z='%d%%Z %d%%Z %d%%Z %d%%Z'%c; a=open(f).read()
    t+='Definition a_%s : arbre 2 := %s.\nLemma v_%s : cv %s a_%s = true. Proof. native_cast_no_check (eq_refl true). Qed.\nLemma c_%s : Ce %s. Proof. exact (ce_ok %s a_%s eq_refl v_%s). Qed.\n'%(m,a,m,z,m,m,z,z,m,m)
t1=time.time(); open(T+'/'+N+'.v','w').write(t); code=-1
if len(ko)<len(C):
    r=subprocess.run('. outils/env.sh; $COQN -R lib "" -R carte "" -R %s "" %s/%s.v > %s/%s.log 2>&1'%(T,T,N,D,N),shell=True,cwd=R); code=r.returncode
o={'nom':N,'cases':C,'ko':ko,'code':code,'gen':round(t1-t0),'coq':round(time.time()-t1),'prevu':round(coq)}
open(D+'/q6coq.jsonl','a').write(json.dumps(o)+'\n'); print(json.dumps({k:o[k] for k in('nom','ko','code','gen','coq','prevu')}),flush=True)
