# Exact check that the certified boxes cover all the masses. Usage: python3 cover.py file [file ...] m_min m_max, or python3 cover.py tiny.txt.xz
# Each line "OK m dm rho drho ..." is a certified rectangle |m2 - m| <= dm, |m3/m2 - rho| <= drho.
# All the rectangles come from halving dyadic intervals, so dm and drho are dyadic, and m and rho are odd multiples of dm and drho.
# The programs print 17 digits with upward rounding, and the number read again can be wrong by one unit in the last place of the binary number:
# we take the odd multiple which is next to it, and check that the correction is smaller than 1e-16. The rest of the arithmetic is exact.
import sys, lzma
from fractions import Fraction as Q
from collections import defaultdict
def lit(x, d):
    x, d = Q(float(x)), Q(float(d)); k = (x/d-1)/2; c = (2*round(k)+1)*d
    assert abs(c-x) <= Q(1, 10**16), (float(x), float(d)); return c, d
if len(sys.argv) == 2:   # the file tiny.txt.xz: intervals |m3/m2 - rho| <= drho, each one for all the masses m2 <= 1/8192
    I = []
    for l in lzma.open(sys.argv[1], 'rt'):
        t = l.split()
        if t and t[0] == 'OK':
            assert Q(float(t[2])) == Q(1, 8192) and t[3] == 'ro'; r, dr = Q(float(t[4])), Q(float(t[5])); I.append((r-dr, r+dr))
    y = Q(0)
    for lo, hi in sorted(I):
        if lo > y: break
        y = max(y, hi)
    print('%d intervals of m3/m2, m2 <= 1/8192: %s' % (len(I), 'ALL COVERED' if y >= 1 else 'hole after %.9f' % float(y))); sys.exit()
files, a, b = sys.argv[1:-2], Q(sys.argv[-2]), Q(sys.argv[-1])
B = set(); E = defaultdict(int)
for f in files:
    for l in (lzma.open(f, 'rt') if f.endswith('.xz') else open(f)):
        if l.startswith('OK '):
            t = l.split(); m, dm = lit(t[1], t[2]); r, dr = lit(t[3], t[4]); k = (m-dm, m+dm, r-dr, r+dr)
            if k not in B:
                B.add(k)
                if t[5] in ('E2', 'E3'): E[t[5]] += 1
# sweep in m: between two consecutive abscissas the set of boxes is constant; their intervals in rho must cover [0,1]
xs = sorted({x for k in B for x in k[:2]})
deb = defaultdict(list); fin = defaultdict(list)
for k in B: deb[k[0]].append(k); fin[k[1]].append(k)
actifs = set(); bad = 0; zone = 0
for i, x in enumerate(xs[:-1]):
    for k in fin[x]: actifs.discard(k)
    for k in deb[x]: actifs.add(k)
    if xs[i+1] <= a or x >= b: continue
    y = Q(0)
    for lo, hi in sorted((k[2], k[3]) for k in actifs):
        if lo > y: break
        y = max(y, hi)
    if y < 1:
        bad += 1; zone += xs[i+1]-x
        if bad < 4: print('hole at m in [%.17g, %.17g], rho > %.9f' % (float(x), float(xs[i+1]), float(y)))
print('%d rectangles%s, m from %s to %s: %s' % (len(B), ' ('+', '.join('%s %d' % e for e in sorted(E.items()))+')' if E else '', xs[0], xs[-1], 'ALL COVERED' if bad == 0 and xs[0] <= a and xs[-1] >= b else '%d strips with holes, total width %.6f' % (bad, float(zone))))
