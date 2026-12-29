# grand2.py NN : cases de taches17/NN.json ; plans seulement (Coq verifie ensuite tout l'assemblage). On essaie d'abord de grandes cases, avec la tolerance large EMAX=3e-3.
import json,sys,os,subprocess,threading,time,lzma
N=sys.argv[1]; R=os.environ['RAC']; T='/tmp/grand'; os.makedirs(T,exist_ok=True); S=R+'/sortie'; os.makedirs(S+'/cert',exist_ok=True); NW=int(os.environ.get('NW','4')); FIN=time.time()+float(os.environ.get('DUREE','9000'))
G=R+'/fifo/gen/gen'; E=dict(os.environ,RHOB='.1995',ZB='.0498',ZAB='.00695',EB='.00495',DLX='5',CP='80',PB='56',DIRF='1')
PH={'A':('A12','A22'),'B':('B10','B20'),'C':('C0',)}; CIBLE=os.environ.get('TACHES','taches17')
class Mots:
    def __init__(s): s.p=subprocess.Popen([R+'/fifo/gen/mots5'],stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True); s.l=threading.Lock()
    def __call__(s,c):
        i,a,j,b=c; o=[]
        with s.l:
            for x in (.02,.5,.98):
                for y in (.02,.5,.98): s.p.stdin.write('%.17g %.17g\n'%(1-(i+x)/2**a,(j+y)/2**b)); s.p.stdin.flush(); o.append(s.p.stdout.readline().strip())
        return o
M=Mots(); L=threading.Lock(); cours=[0]
pile=[(tuple(c),0) for c in json.load(open(R+'/'+CIBLE+'/'+N+'.json'))]
def plan(dec,c,tl,em):
    f=T+'/%s_%d_%d_%d_%d.txt'%((dec,)+c); r=subprocess.run([G]+[str(x) for x in c],env=dict(E,OUT=f,DEC=dec,TLIM=str(tl),EMAX=em),capture_output=True,text=True)
    o=json.loads(r.stdout); o['f']=f; return o
def enf(c,d): i,a,j,b=c; return [(2*i,a+1,j,b),(2*i+1,a+1,j,b)] if d==0 else [(i,a,2*j,b+1),(i,a,2*j+1,b+1)]
def une(c,n):
    w=M(c); so=['C','A','B'] if all('1' not in x[:3] for x in w) else ['A','B']; d=-1; tl=(15,20,30,45,60)[min(n,4)]
    for t in so:
        O=[]
        for dec in reversed(PH[t]):
            o=plan(dec,c,tl,'3e-3')
            if not o['ok'] or o['coq']>420:
                if d<0: d=o.get('dir',-1)
                break
            O.append((dec,o))
        if len(O)==len(PH[t]):
            O=O[::-1]; lzma.open(S+'/cert/%s_%d_%d_%d_%d.txt.xz'%((t,)+c),'wt').write('\n@@\n'.join(open(o['f']).read() for _,o in O))
            print(json.dumps({'fifo':'%d_%d_%d_%d'%c,'sorte':t,'plan':round(sum(o['coq'] for _,o in O)),'feuilles':sum(o['fi']+o['bl'] for _,o in O)}),flush=True)
            for _,o in O: os.remove(o['f'])
            return []
    if d not in (0,1): d=0 if c[1]<=c[3]+3 else 1
    return enf(c,d)
def ouv():
    while True:
        with L:
            if time.time()>FIN or (not pile and not cours[0]): return
            c=pile.pop() if pile else None
            if c: cours[0]+=1
        if c is None: time.sleep(.5); continue
        c,n=c
        try: e=une(c,n)
        except Exception as x: print(json.dumps({'erreur':repr(x)[:200],'c':c}),flush=True); e=[]
        with L: cours[0]-=1; pile.extend((x,n+1) for x in e)
th=[threading.Thread(target=ouv) for _ in range(NW)]
for t in th: t.start()
for t in th: t.join()
print(json.dumps({'fin':N,'reste':[c for c,_ in pile],'laisse':[]}),flush=True)
