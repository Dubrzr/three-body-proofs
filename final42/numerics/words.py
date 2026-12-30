"""Reads the braids of the dances p, q3, q4, and checks the loops of Table 2 of the paper, and the words
of star 1 when it is alone (N = 3).

Input: positions.csv.xz, the points where the steps checked by Coq begin. During each step the differences q-K, q+a, q-a,
K+a, K-a stay in given half planes, so the polygonal line through these points has the same braid as the exact solution.
Method: the braid of the dance, brought back to the time 0 by a waiting time, is compared with the braid of a path drawn by hand
which follows the word around fixed points. Two braids are equal when their quotient is trivial; this is decided by the
handle reduction of Dehornoy. No library is needed except numpy. Run: python3 words.py  (a few seconds)"""
import lzma, os, numpy as np
TILT = np.exp(-0.3j)                       # we look at the plane from a direction in general position
CLOSE = 0.02                               # near a collision, |E - pi| < CLOSE, the suns make their full turn

def load():
    d = {}
    for line in lzma.open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'positions.csv.xz'), 'rt'):
        name, *v = line.split(','); d.setdefault(name, []).append([float(x) for x in v])
    out = {}
    for name, rows in d.items():
        r = np.array(rows); E, q, K = r[:, 0], r[:, 1] + 1j*r[:, 2], r[:, 3] + 1j*r[:, 4]
        out[name] = tuple(np.concatenate([a, b[-2::-1]]) for a, b in ((E, -E), (q, q.conj()), (K, K.conj())))
    return out

DANCE = load(); E0, _, K0 = DANCE['p']; one = (E0 >= -8*np.pi - 1e-6) & (E0 <= -4*np.pi + 1e-6); E0, K0 = E0[one] + 8*np.pi, K0[one]

def orbit_K(E):
    e = np.mod(E, 4*np.pi); return np.interp(e, E0, K0.real) + 1j*np.interp(e, E0, K0.imag)

def braid(points):
    """word of the braid drawn by the rows of `points`: +i when the i-th strand from the left passes below the next one"""
    P = np.asarray(points)*TILT; order = list(np.argsort(P[0].real)); word = []
    for a, b in zip(P[:-1], P[1:]):
        events = []
        for i in range(len(a)):
            for j in range(i):
                x, y = a[i].real - a[j].real, b[i].real - b[j].real
                if x*y < 0: t = x/(x - y); events.append((t, i, j, (1-t)*(a[i].imag - a[j].imag) + t*(b[i].imag - b[j].imag)))
        for t, i, j, h in sorted(events):
            k = min(order.index(i), order.index(j)); assert abs(order.index(i) - order.index(j)) == 1
            word.append((k+1) if (h < 0) == (order[k] == i) else -(k+1)); order[k], order[k+1] = order[k+1], order[k]
    return word

def handles(w):
    """handle reduction; the braid is trivial if and only if the result is empty"""
    w = list(w)
    while True:
        out, found = [], False
        for j, x in enumerate(w):
            # look for the first closed handle  s_i^e v s_i^-e  with v free of s_i and s_(i-1)
            for i in range(j-1, -1, -1):
                if abs(w[i]) == abs(x):
                    if w[i] == -x: found = True
                    break
                if abs(w[i]) == abs(x) - 1: break
            if found: break
        if not found: return w
        e, m = (1 if w[i] > 0 else -1), abs(x); mid = []
        for y in w[i+1:j]:
            if abs(y) == m+1: s = 1 if y > 0 else -1; mid += [-e*(m+1), s*m, e*(m+1)]
            else: mid.append(y)
        w = w[:i] + mid + w[j+1:]

inv = lambda w: [-x for x in reversed(w)]
def positions(E, star, group, turn, fixed):
    """rows (A, C, B, star) if group is given, else (A, B, star); turn(n) = +-1: sense of the turn of the suns at the collision n.
    fixed: the suns do not turn, and the star turns the other way (frame of the suns)"""
    rows, done = [], set()
    for k, e in enumerate(E):
        n = int(round((e - np.pi)/(2*np.pi))); d = e - np.pi - 2*np.pi*n
        if abs(d) >= CLOSE: a = (1 + np.cos(e))/2; steps = [0.]
        elif n in done: continue
        else: done.add(n); a = (1 - np.cos(CLOSE))/2; steps = np.linspace(0, 2*np.pi*turn(n), 48)
        for t in steps:
            s, g = np.exp(1j*t), np.exp(-1j*t)
            if fixed: rows.append((-a, a, star[k]*g))
            else: rows.append((-a*s, group[k], a*s, star[k]))
    return rows
def rest(x, y, fixed, side=1):
    """waiting from E=x to E=y (backwards if y<x): the star stays close to K, on its right (side=1) or on its left (side=-1)"""
    if x == y: return []
    e = np.linspace(min(x, y), max(x, y), int(abs(y-x)/6.28*4000) + 1); K = orbit_K(e); w = braid(positions(e, K if fixed else K + side*2e-3, K, lambda n: 1, fixed)); return w if y > x else inv(w)
def turns(name):
    """sense of the turns of the suns when the star is alone: opposite to its angular momentum"""
    E, q, _ = DANCE[name]; t = {}
    for n in range(-7, 7): j = int(np.argmin(abs(E - np.pi - 2*np.pi*n))); t[n] = -1 if (np.conj(q[j-3])*(q[j+3] - q[j-3])).imag > 0 else 1
    return t
def dance(name, c, fixed, side=1):
    E, q, K = DANCE[name]; s = -1 if c % 2 else 1; e = E + 2*np.pi*c; t = turns(name) if fixed else {}
    return rest(0, e[0], fixed, side) + braid(positions(e, s*q, s*K, lambda n: t.get(n - c, 1), fixed)) + rest(e[-1], 0, fixed, side)
def drawn(word, fixed, side=1):
    """the path which follows the word, read from right to left; a, b, c are the inverses of A, B, C"""
    o = .15 if fixed else .15 + side*.1
    L = {'A': [o, .15-.2j, -.4-.1j, -.5+.3j, -1.3+.3j, -1.3-.3j, -.5-.3j, .15-.2j, o], 'B': [o, .7-.3j, 1.3-.3j, 1.3+.3j, .7+.3j, o], 'C': [o, .15+.1j, .05, .15-.1j, o]}
    if fixed or side < 0: L['A'] = [o, -.5+.3j, -1.3+.3j, -1.3-.3j, -.5-.3j, o]    # no group in this case
    pts = [o]
    for x in reversed(word): pts += (L[x] if x in L else L[x.upper()][::-1])[1:]
    path = np.concatenate([u + (v-u)*np.linspace(0, 1, 40, endpoint=False) for u, v in zip(pts[:-1], pts[1:])] + [[o]])
    return braid([(-1, 1, z) if fixed else (-1, .15, 1, z) for z in path])
if __name__ == '__main__':
    tests = [('star at the right end, p at time 1', 'p', 1, 'cBABABababC'), ('star at the right end, q3 at time 0', 'q3', 0, 'cBABAAACBcACBc'), ('star at the right end, q4 at time 0', 'q4', 0, 'cBABAAAACBcACBc')]
    for text, name, c, word in tests: print(text, word, 'equal:', handles(dance(name, c, False) + inv(drawn(word, False))) == [])
    print('star at the left end, p at time 0', 'A', 'equal:', handles(dance('p', 0, False, -1) + inv(drawn('A', False, -1))) == [])
    print('one star alone, rest of length 4 pi', 'babaabab', 'equal:', handles(rest(0, 4*np.pi, True) + inv(drawn('babaabab', True))) == [])
    for text, name, c, word in [('one star alone, p at time 0', 'p', 0, 'A'), ('one star alone, p at time 1', 'p', 1, 'BABABabab'), ('one star alone, q3 at time 0', 'q3', 0, 'BABABABAAABABABAB'), ('one star alone, q4 at time 0', 'q4', 0, 'BABABABAAAABABABAB')]:
        print(text, word, 'equal:', handles(dance(name, c, True) + inv(drawn(word, True))) == [])
    print('a wrong word is refused:', handles(dance('q3', 0, False) + inv(drawn('cBABAAACBcACB', False))) != [])
