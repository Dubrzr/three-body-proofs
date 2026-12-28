# explore1.py SEUIL a i b j ... : cherche des rectangles dyadiques peu chers dans chaque case donnee ; ecrit sortie/cases_*.jsonl et sortie/arb/
import sys,os,json,subprocess,math,time
R=os.environ.get('RAC','.'); G=R+'/gen/genm'; D=R+'/sortie'; AD=2*math.pi/3-math.sqrt(3)/2; os.makedirs(D+'/arb',exist_ok=True)
SEUIL=float(sys.argv[1]); w=[int(x) for x in sys.argv[2:]]; C=[tuple(w[k:k+4]) for k in range(0,len(w),4)]; mem={}; FIN=float(os.environ.get('FIN','1e18'))
def dans(c):
    a,i,b,j=c; x2=(i+1)/2**a; y2=(j+1)/2**b; return i>=0 and j>0 and (x2+1)**2+y2**2<=4
def aire(c): return 100/(2**c[0]*2**c[2])/AD     # en % de la carte
def lance(c,lim):
    r=mem.get(c)
    if r and (r['ok'] or r['lim']>=lim): return r
    a,i,b,j=c; f='%s/arb/%d_%d_%d_%d.txt'%(D,a,i,b,j); x=(i+.5)/2**a; hx=.5/2**a; y=(j+.5)/2**b; hy=.5/2**b
    if time.time()>FIN: return {'ok':False,'c':list(c),'lim':0}
    e=dict(os.environ,TLIM=str(lim),OUT=f)
    try: r=json.loads(subprocess.run([G,repr(x),repr(hx),repr(y),repr(hy)],env=e,capture_output=True,text=True,timeout=lim*4+60).stdout)
    except Exception as ex: r={'ok':False,'err':str(ex)[:80]}
    r['c']=list(c); r['lim']=lim; mem[c]=r; return r
def coupes(c):
    a,i,b,j=c; return [((a+1,2*i,b,j),(a+1,2*i+1,b,j)),((a,i,b+1,2*j),(a,i,b+1,2*j+1))]
def lim(c): return max(6,min(180,SEUIL*aire(c)/8))
def explore(c,prof=0):
    if not dans(c):
        if prof>=4: return []
        A=max(coupes(c),key=lambda p:sum(1 for q in p if dans(q))); return explore(A[0],prof+1)+explore(A[1],prof+1)
    A=aire(c); r=lance(c,lim(c)); S=SEUIL*A
    if r['ok'] and r['coq']<=.7*S: return [r]
    if S<SMIN: return [r] if r['ok'] and r['coq']<=S else []
    best=[r] if r['ok'] and r['coq']<=S else []; gain=lambda L: sum(SEUIL*aire(tuple(x['c']))-x['coq'] for x in L); note=[]
    for p in coupes(c):
        rr=[lance(q,lim(q)) for q in p]; note.append((sum(min(1.,(x['coq']/(SEUIL*aire(tuple(x['c']))))) if x['ok'] else 1. for x in rr),p))
    note.sort(key=lambda z:z[0]); L=[]
    if note[0][0]>=2 and prof>=PROFMAX: return best
    if r['ok'] and r['coq']<=S and all(z[0]>=1.85*r['coq']/S for z in note): return best
    for q in note[0][1]: L+=explore(q,prof+1)
    return max([best,L],key=gain)
SMIN=60; PROFMAX=int(os.environ.get('PROFMAX','1'))
for c in C:
    t0=time.time(); L=explore(c); o='%s/cases_%d.jsonl'%(D,os.getpid())
    open(o,'a').write(json.dumps({'g':list(c),'seuil':SEUIL,'t':round(time.time()-t0),'L':[{'c':x['c'],'k':x['k'],'pas':x['pas'],'coq':x['coq']} for x in L]})+'\n')
    g={'%d_%d_%d_%d.txt'%tuple(x['c']) for x in L}
    for q in mem:
        n='%d_%d_%d_%d.txt'%q
        if n not in g and os.path.exists(D+'/arb/'+n): os.remove(D+'/arb/'+n)
    mem.clear(); print(c,'%d cases %.4f %% %.0f s coq, %.0f s'%(len(L),sum(aire(tuple(x['c'])) for x in L),sum(x['coq'] for x in L),time.time()-t0),flush=True)
