import os,re,subprocess,sys,glob
# Altered versions of the proof of result XLI: Coq must reject each of them. python3 altered.py FOLDER WORK
S=os.path.abspath(sys.argv[1]); P=os.path.abspath(sys.argv[2]); n_acc=0
O=['Expo41','Ecarts41','Images41','Bilan41','Fractions41','Coeur41','Densite41','Miroir41','Tri41','Plan41','Chenciner41','Reciproque41','Statement41']
def ch(a,b,n=1):
    def f(s): assert s.count(a)==n,(a,s.count(a)); return s.replace(a,b)
    return f
T=[('Statement41','masses equal to zero are allowed',ch('(i < n)%nat -> 0 < m i.','(i < n)%nat -> 0 <= m i.')),
('Statement41','two bodies may be at the same place',ch('i <> k -> (x i, y i) <> (x k, y k).','i <> k -> m i = m i.') if False else ch('Definition distinct_points (n : nat) (x y : nat -> R) := forall i k, (i < n)%nat -> (k < n)%nat -> i <> k -> (x i, y i) <> (x k, y k).','Definition distinct_points (n : nat) (x y : nat -> R) := forall i k, (i < n)%nat -> (k < n)%nat -> i <> k -> x i = x i.')),
('Statement41','the centre of the circle is no longer the centre of mass',ch('(x i - centre n m x) ^ 2 + (y i - centre n m y) ^ 2 = r ^ 2.','(x i - 0) ^ 2 + (y i - 0) ^ 2 = r ^ 2.')),
('Statement41','the attraction decreases like the distance, not like its square',ch('/ distance x y i k ^ 3)','/ distance x y i k ^ 2)')),
('Statement41','the polygon is said to have one more vertex',ch('2 * PI * INR k / INR n) /\\ y (s k) = centre n m y + r * sin (a + 2 * PI * INR k / INR n).','2 * PI * INR k / INR (S n)) /\\ y (s k) = centre n m y + r * sin (a + 2 * PI * INR k / INR (S n)).')),
('Ecarts41','each mass is only compared with the gap on one side',ch('P (S k)-P k<=m (S k) /\\ P (S (S k))-P (S k)<=m (S k).','P (S k)-P k<=m (S k) /\\ 0<=m (S k).')),
('Coeur41','the gap before the first body may be larger than the chosen one',ch("Hypothesis al' : P (S j)-P j<=l.","Hypothesis al' : 0<=l.")),
('Densite41','the equation across the circle is dropped',ch("som (fun k=>w (i+1+#k)%Z*fd (t (i+1+#k)%Z-t i)) (S j) = 0.","som (fun k=>w (i+1+#k)%Z*fd (t (i+1+#k)%Z-t i)) (S j) = som (fun k=>w (i+1+#k)%Z*fd (t (i+1+#k)%Z-t i)) (S j)."))]
for f,quoi,mod in T:
    d=f'{P}/t'; subprocess.run(['rm','-rf',d]); os.makedirs(d); suite=O[O.index(f):]
    for x in O:
        if x not in suite: os.symlink(f'{S}/{x}.vo',f'{d}/{x}.vo')
    for m in suite:
        s=open(f'{S}/{m}.v').read(); s=mod(s) if m==f else s; open(f'{d}/{m}.v','w').write(s)
        r=subprocess.run(['coqc','-R','.','',m+'.v'],cwd=d,capture_output=True,text=True)
        if r.returncode:
            e=[l for l in (r.stdout+r.stderr).split('\n') if l.strip()]; i=max([j for j,l in enumerate(e) if l.startswith('Error')],default=0); print(f'REJECTED ({f}.v): {quoi}.   [by {m}] '+' '.join(e[i:i+3])[:100],flush=True); break
    else: print('ACCEPTED, THIS IS A PROBLEM:',quoi,flush=True); n_acc+=1
sys.exit(1 if n_acc else 0)
