# decoupe1.py TLIM i a j b : plan de vol pour une case de la question 6 ; si le temps manque, la case est coupee en deux, et ainsi de suite
import sys,os,json,subprocess,time
R=os.environ.get('RAC','.'); D=R+'/sortie/cert2'; os.makedirs(D,exist_ok=True); FIN=float(os.environ.get('FIN','1e18')); TL=int(sys.argv[1])
E=dict(os.environ,RHOB='.1995',ZB='.0498',ZAB='.00695',EB='.00495',DLX='5',CP='80',EMAX='1e-4',PB='56',TLIM=str(TL))
def nom(c): return 'c_%d_%d_%d_%d'%c
def enfants(c):
    i,a,j,b=c
    return [(2*i,a+1,j,b),(2*i+1,a+1,j,b)] if a<=18 else [(i,a,2*j,b+1),(i,a,2*j+1,b+1)]
pile=[tuple(int(x) for x in sys.argv[2:6])]; J=R+'/sortie/q6_%d.jsonl'%os.getpid()
while pile:
    c=pile.pop()
    if time.time()+TL>FIN: open(J,'a').write(json.dumps({'c':c,'reste':True})+'\n'); continue
    r=subprocess.run([R+'/gen/gen2n']+[str(x) for x in c],env=dict(E,OUT=D+'/'+nom(c)+'.tmp'),capture_output=True,text=True)
    try: o=json.loads(r.stdout)
    except Exception: o={'ok':False,'err':(r.stdout+r.stderr)[-200:]}
    o['c']=c; o['tl']=TL; open(J,'a').write(json.dumps(o)+'\n')
    if o['ok']:
        os.replace(D+'/'+nom(c)+'.tmp',D+'/'+nom(c)+'.txt')
        if time.time()+3*o['coq']<FIN+3000: subprocess.run([sys.executable,R+'/outils/q6.py','Cen_%d_%d_%d_%d'%c,str(3*TL)]+[str(x) for x in c],cwd=R)
    else: pile.extend(enfants(c))
    print(time.strftime('%H:%M:%S'),nom(c),{k:o.get(k) for k in('ok','pas','coq','t')},'reste',len(pile),flush=True)
