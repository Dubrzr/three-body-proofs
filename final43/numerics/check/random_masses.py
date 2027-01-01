# draws masses at random and runs the independent check: first E_3, then E_2 if needed
import random, subprocess, sys, os
seed=int(sys.argv[1]); n=int(sys.argv[2]); random.seed(seed); d=os.path.dirname(os.path.abspath(__file__)); ok=0
for i in range(n):
    m=3/64+(1-3/64)*random.random()
    r=random.random(); m2=round(m,7); m3=round(m*r,7); res=[]
    for ma,mb,j in ((m2,m3,3),(m3,m2,2)):
        try: o=subprocess.run([d+'/independent',repr(ma),repr(mb)],capture_output=True,text=True,timeout=500).stdout.strip().split('\n')[-1]
        except subprocess.TimeoutExpired: o='TIME'
        res.append('E%d %s'%(j,' '.join(o.split()[2:]) if ' ' in o else o))
        if ' OK ' in o: break
    ok_=' OK ' in ' '+res[-1]+' '; ok+=ok_
    print(m2,m3,'CONFIRMED' if ok_ else 'NO','|',' | '.join(res),flush=True)
print('total',ok,'out of',n,flush=True)
