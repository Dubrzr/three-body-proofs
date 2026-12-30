import os,re,subprocess,sys,glob
# Altered versions of the proof of result XLII: Coq must reject each of them. python3 altered.py FOLDER_OF_THE_COMPILED_PROOF WORK
S=os.path.abspath(sys.argv[1]); P=os.path.abspath(sys.argv[2]); n_acc=0
src=lambda m: open(f'{S}/{m}.v').read()
def ch(*ab,n=1):
    def f(s):
        for a,b in ab: assert s.count(a)>=n,(a,s.count(a)); s=s.replace(a,b)
        return s
    return f
def lien(fich,nom,mod):
    """only the altered link is kept in the file"""
    s=src(fich); tete=s[:s.index('Definition ')]; i=s.index('Definition '+nom+' :='); j=s.index('\n',s.index('Lemma v'+nom[1:],i)); d=s[i:j]; e=mod(d); assert e!=d; return tete+e+'\n'
F='FiveOrbits'
T=[(F,'the first speed of p is changed by one millionth',ch(('-18912676500','-18912686500'),('-1.89126765','-1.89126865'))),
(F,'the first position of q4 is changed by one millionth',ch(('-5988378900','-5988388900'),('-0.59883789','-0.59883889'))),
(F,'K is said to come back to the same place after one period of the suns, instead of the opposite place',ch(('x q (E+2*PI) = -x q E','x q (E+2*PI) = x q E'))),
(F,'r is said to be symmetric like p, instead of going back on its path',ch(('retraced r /\\','symmetric r /\\'))),
(F,'the attraction of the suns becomes a repulsion',ch(('(-(1+cos E)/2*((x q E+a)','((1+cos E)/2*((x q E+a)'))),
(F,'the suns are said to be at rest when they are together',ch(('let a := (1+cos E)/2 in','let a := (1-cos E)/2 in'))),
(F,'one link is skipped before the middle of p',ch(('danse 39 96 31','danse 39 95 31'))),
(F,'q3 is said to come from K one turn earlier',ch(('(danse 135 60 15 (-1)%bigZ 9)','(danse 135 60 15 (-1)%bigZ 8)'))),
('Theoreme','the star is said to turn in the other sense around the suns at one collision',lambda s: s.replace('neg_ (Lb F)) [','neg_ (Lb F)) ['+re.search(r'pos_ \(Lb F\)\) \[([a-z0-9_]+)',s).group(1)+';',1)),
('Sums','two stars are said to dance q3 together while only one waits, with the suns still turning in the direct sense',ch(('(plus Sc (Lb F) (Lb n_hub_4))','(plus Sc (Lb F) (plus Sc (Lb F) (Lb n_hub_4)))'),('moment F x+moment n_hub_4 y < 0','moment F x+(moment F x+moment n_hub_4 y) < 0'))),
('D_p1_9','one step is removed from a link of p',None),('D_b2_5','in one link q3 is said to pass on the other side of K',None),('D_hub_2','the cone of the slow direction is made six times narrower in one link of K',None),('D_bz_5','the separation of two stars which take r together is said to be in the opposite half plane in one link',None)]
DAT={'D_p1_9':lambda: lien('D_p1_9',re.search(r'Definition (m_p1_\d+)',src('D_p1_9')).group(1),lambda d: re.sub(r'\[(\d+);(\d+);',r'[\2;',d,count=1)),
'D_b2_5':lambda: lien('D_b2_5','m_b2_30',lambda d: re.sub(r'\(Cod (true|false) 2 ',lambda q:'(Cod %s 3 '%q.group(1),d,count=1)),
'D_hub_2':lambda: lien('D_hub_2','m_hub_4',lambda d: d.replace('(Bras (Cst 13300 634)','(Bras (Cst 2200 634)',1).replace('((Cst 9303 456)','((Cst 1500 456)',1)),
'D_bz_5':lambda: lien('D_bz_5','m_bz_30',lambda d: d.replace('((2,3)%nat','((2,2)%nat',1))}
def essai(k):
    global n_acc
    f,quoi,mod=T[k]; d=f'{P}/t{k}'; os.makedirs(d,exist_ok=True)
    for x in glob.glob(S+'/*.vo'):
        b=os.path.basename(x)
        if b[:-3] not in (f,'FiveOrbits') and not os.path.lexists(f'{d}/{b}'): os.symlink(os.path.realpath(x),f'{d}/{b}')
    s2=DAT[f]() if mod is None else mod(src(f)); assert mod is None or s2!=src(f),quoi; open(f'{d}/{f}.v','w').write(s2)
    r=subprocess.run(['coqc','-R','.','',f+'.v'],cwd=d,capture_output=True,text=True)
    if r.returncode:
        e=[l for l in (r.stdout+r.stderr).split('\n') if l.strip() and 'coercion' not in l.lower() and 'Warning' not in l]; i=max([j for j,l in enumerate(e) if l.startswith('Error')],default=0); print(f'REJECTED ({f}.v): {quoi}.   '+' '.join(e[i:i+2])[:120],flush=True); return
    print('ACCEPTED, THIS IS A PROBLEM:',quoi,flush=True); n_acc+=1
for k in range(len(T)):
    if len(sys.argv)>3 and str(k) not in sys.argv[3].split(','): continue
    essai(k)
sys.exit(1 if n_acc else 0)
