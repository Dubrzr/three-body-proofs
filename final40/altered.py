import os,re,subprocess,sys,glob
from fractions import Fraction as Fr
# Twelve altered versions of the proof of result XL: Coq must reject each of them. python3 altered.py FOLDER_OF_XL WORK
S=os.path.abspath(sys.argv[1]); P=os.path.abspath(sys.argv[2]); R=os.path.dirname(os.path.dirname(S)); n_acc=0
def src(m): return open(f'{S}/{m}.v').read()
def ch(a,b,n=1):
    def f(s): assert s.count(a)==n,(a,s.count(a)); return s.replace(a,b)
    return f
def etroit(s):
    f=Fr(25,27); L=s.split('\n'); i=[k for k,x in enumerate(L) if x.startswith('Definition vC133')][0]
    num=lambda t:int(t.strip('() ')); rd=lambda x:(x.numerator*2+x.denominator)//(2*x.denominator); ecr=lambda n:str(n) if n>=0 else '(%d)'%n
    C=L[i+1]; h='| F4 => match k with'; p=C.index(h); e=C.index('end',p); L[i+1]=C[:p]+h+re.sub(r'(F\d => )(\(?-?\d+\)?)',lambda q:q.group(1)+ecr(rd(num(q.group(2))/f)),C[p+len(h):e])+C[e:]
    L[i+2]=re.sub(r'F4 => (\(?-?\d+\)?)(?= )',lambda q:'F4 => '+ecr(rd(num(q.group(1))*f)),L[i+2]); return '\n'.join(L).replace('pD','pC134')
def echange(s):
    m=re.search(r'Definition lkC[^.]*\.',s); t=m.group(0); i=t.index('['); L=t[i+1:t.index(']')].split(';'); k=[j for j in range(20,len(L)-1) if L[j].strip()!=L[j+1].strip()][0]; L[k],L[k+1]=L[k+1],L[k]; return s.replace(t,t[:i+1]+';'.join(L)+t[t.index(']'):])
T=[('BigBang','one letter is added in front of the word',['BigBang'],ch('cancels (map e (seq 0 n)) u.','cancels (map e (seq 0 n)) (1%nat :: u).')),
('BigBang','the energy is said to be -2',['BigBang'],ch('energy q t = -1) /\\\n    big_bang','energy q t = -2) /\\\n    big_bang')),
('BigBang','the triangle at the two ends is said to have one side twice as long as another',['BigBang'],ch('/ distance q j (nx j) t - 1) < e','/ distance q j (nx j) t - 2) < e')),
('BigBang','the second collision is said to happen at the time 2T',['BigBang'],ch('big_crunch q T /\\ starts_in','big_crunch q (2 * T) /\\ starts_in')),
('MotsC','the first letter of the word that undoes the way in is removed',['MotsC'],ch('Definition de1 : list nat := red (rev f_++rev a0).','Definition de1 : list nat := tl (red (rev f_++rev a0)).')),
('MotsC','the last letter of the word that undoes the way out is removed',['MotsC'],ch('Definition de2 : list nat := red (rev phi++f_).','Definition de2 : list nat := removelast (red (rev phi++f_)).')),
('MotsC','the piece that closes the path when the word has odd length is removed',['MotsC'],ch('if b then [] else E12','if b then [] else []')),
('LetC','two neighbouring letters of the path are exchanged',['LetC','MotsC','Tout','AtlasC','Mot'],echange),
('VC133','the last box of the path is made 8 % narrower in one direction',['VC133'],etroit),
('VA','the way in is asked to reach a triangle four times smaller than it does',['VA'],lambda s:ch('pD pE0 vA','pD pE1 vA',2)(s)),
('VE3','one step is asked to jump two sizes at once',['VE3'],lambda s:ch('pE3 pE4 vE3','pE3 pE5 vE3',2)(s)),
('VEt','the common step is asked to be valid for energies 256 times larger',['VEt'],ch('Definition hEt := mk Sc_ (-324518553658426726783156020576256) 324518553658426726783156020576256.','Definition hEt := mk Sc_ (-83076749736557242056487941267521536) 83076749736557242056487941267521536.'))]
def essai(k):
    global n_acc
    f,quoi,suite,mod=T[k]; d=f'{P}/t{k}'; subprocess.run(['rm','-rf',d]); os.makedirs(d)
    for x in glob.glob(S+'/*.vo'):
        if os.path.basename(x)[:-3] not in suite: os.symlink(x,f'{d}/{os.path.basename(x)}')
    n=0
    for m in suite:
        s=src(m); s2=mod(s) if m==f else s; assert m!=f or s2!=s; open(f'{d}/{m}.v','w').write(s2)
        r=subprocess.run(['coqc','-R',R+'/10-every-family/coq','','-R',R+'/12-from-rest-to-rest/coq','','-R','.','',m+'.v'],cwd=d,capture_output=True,text=True)
        if r.returncode:
            e=[l for l in (r.stdout+r.stderr).split('\n') if l.strip() and 'coercion' not in l.lower() and 'Warning' not in l]; i=max([j for j,l in enumerate(e) if l.startswith('Error')],default=0); print(f'REJECTED ({f}.v): {quoi}.   '+' '.join(e[i:i+3])[:110],flush=True); return
    print('ACCEPTED, THIS IS A PROBLEM:',quoi,flush=True); n_acc+=1
for k in range(len(T)): essai(k)
sys.exit(1 if n_acc else 0)
