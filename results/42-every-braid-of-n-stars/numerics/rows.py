"""Two more tests of Sections 4 and 5 of the paper, not used in the proof. The masses of the stars are 0 here: each star moves alone in the
field of the two suns, and its orbit is computed by multiple shooting.

1. The rule of the game. Two or three stars dance p at even times. The braid of their orbits is compared with the one that the rule
   predicts: a star which comes back on the left passes below the stars which will leave before it.
2. Inverses. Two stars dance near K, pass by r to the mirror image of K, do the same things backwards, and pass back. The passages are
   the middle of palindromes. The braid of the two suns and the two stars must be trivial.
Needs numpy and scipy. Run: python3 rows.py  (about ten minutes)"""
import numpy as np
import four_bodies as f
from words import braid, handles, inv, CLOSE
ZERO = np.array([0.]); START = dict(f.P0, r=(-0.0439939447863+0.755041021031j, 0j))
step = lambda X: f.turn(X[None], ZERO)[0][0]
back = lambda X: step(X*np.array([1, -1]))*np.array([1, -1])

def star(events, T, mirrored=lambda k: False):
    """periodic orbit of one star; events: (dance, centre, mirror image or not); mirrored(k): a waiting star is near the mirror image of K"""
    X = np.array([(np.conj(f.K0) if mirrored(k) else f.K0)*(-1.)**k for k in range(T)])
    for name, c, m in events:
        s = np.array(START[name])*(-1.)**c; s = np.conj(s) if m else s; u = v = s; X[c % T] = s
        for j in range(1, 4): u, v = step(u), back(v); X[(c+j) % T], X[(c-j) % T] = u, v
    X, error = f.newton(X[:, None], ZERO, 10); return X[:, 0], error
def track(X, points):
    """positions and velocities along the orbit, turn by turn"""
    s = np.linspace(0, 2*np.pi, points+1)[:-1]; out = []
    for k in range(len(X)): Z = f.turn(X[k][None], ZERO, True)[1].sol(s); y = Z[0::2] + 1j*Z[1::2]; out.append((y[0].real**2, y[3], y[4]))
    return out

def rule(events, T, n):
    """order of the row just before the first dance, and braid word: +i when the i-th star passes below the next one"""
    delay = lambda i, t: min((c-t) % T or T for j, c in events if j == i)
    row = sorted(range(n), key=lambda i: delay(i, events[0][1]-1)); word = []
    for i, c in events:
        assert row[0] == i; rest = row[1:]; k = sum(delay(j, c) < delay(i, c) for j in rest); word += range(1, k+1); row = rest[:k] + [i] + rest[k:]
    return word
def test_rule(T, events, n):
    S = [star([('p', c, False) for j, c in events if j == i], T) for i in range(n)]; P = np.stack([np.concatenate([t[1] for t in track(X, 4000)]) for X, _ in S], 1)
    first = (T-1)*4000; Q = np.vstack([P[first:], P[:first+1]]); word = rule(events, T, n)
    print('rule of the game', T, events, 'closes up within %.0e' % max(e for _, e in S), '| predicted', word, '| same braid:', handles(braid(Q) + inv(word)) == [], flush=True)
def test_inverse(events, c, T):
    """events: (star, dance, centre) near K; passages at the times c and c+T/2"""
    S = [star([(d, t % T, False) for j, d, t in events if j == i] + [('r', c, False)] + [(d, (2*c-t) % T, True) for j, d, t in events if j == i] + [('r', c+T//2, True)], T, lambda k: c < k < c+T//2) for i in (1, 2)]
    A, B = (track(X, 6000) for X, _ in S); rows = []; b = (1 - np.cos(CLOSE))/2
    for (r, x, u), (_, y, _) in zip(A, B):
        i = int(np.argmin(r)); sense = -1 if f.wedge(x[i], u[i]) > 0 else 1; done = False
        for j in range(len(r)):
            if r[j] >= 2*b: rows.append((-r[j]/2, r[j]/2, x[j], y[j]))
            elif not done: done = True; rows += [(-b*np.exp(1j*t), b*np.exp(1j*t), x[j], y[j]) for t in np.linspace(0, 2*np.pi*sense, 48)]
    W = braid(rows + rows[:1]); print('inverse', events, 'passages at', (c, c+T//2), 'closes up within %.0e' % max(e for _, e in S), '| crossings', len(W), '| trivial braid:', handles(W) == [], flush=True)
if __name__ == '__main__':
    test_rule(12, [(0, 0), (1, 6)], 2); test_rule(24, [(0, 0), (1, 6), (0, 12), (2, 18)], 3); test_rule(36, [(0, 0), (1, 6), (2, 12), (0, 18), (2, 24), (1, 30)], 3)
    test_inverse([(1, 'p', 0)], 6, 24); test_inverse([(2, 'p', 0)], 6, 24); test_inverse([(1, 'q3', 0)], 6, 24); test_inverse([(1, 'p', -2), (2, 'q4', 4)], 10, 36)
