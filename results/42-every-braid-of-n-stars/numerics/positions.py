# Writes positions.csv.xz from the data checked by Coq: for each dance, the points where the steps of integration begin
# (first half only: the second half is the mirror image). Columns: dance, E (0 at the centre of the dance), Re q, Im q, Re K, Im K.
import pickle, lzma, sys
D = pickle.load(open(sys.argv[1], 'rb')); out = []
for name, key in (('p', 'p1'), ('q3', 'b2'), ('q4', 'b4')):
    E, q, K, _ = D[key]; n = len(E)//2 + 1
    for e, a, k in zip(E[:n], q[:n], K[:n]): out.append('%s,%.9f,%.10f,%.10f,%.10f,%.10f' % (name, e - E[n-1], a.real, a.imag, k.real, k.imag))
lzma.open('positions.csv.xz', 'wt').write('\n'.join(out) + '\n'); print(len(out), 'points')
