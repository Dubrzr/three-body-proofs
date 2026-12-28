#!/usr/bin/env python3
"""Numerical look at result XXXV, without Coq (equal masses, zero angular momentum, energy -1).

    python3 margins.py          python3 margins.py 13          needs numpy and scipy, and ../../10-every-family/numerics

1. Along the 414 flights between box centres of result X, from which every orbit of the theorem is built: the smallest and the largest distance.
2. With a word u (non-empty, even length, letters 1, 2, 3): a true periodic orbit for the figures of result XXXV (laps T around every stop F, in numbers
   0, 1, 2, 0, 1, 2...), found by Newton's method, with its smallest and largest distance. Plain floating point: this is a look, not a proof."""
import os, sys, time
import numpy as np
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', '10-every-family', 'numerics'))
import check as X

def recipe(u):                                  # the three letters: coq/Blocs38.v
    stop = lambda e: 'T'*e+'F'+'T'*e
    three = 'A'+stop(0)+stop(1)+stop(2); one = 'A'+stop(0)+'B'+stop(1)+'A'+stop(2)
    two = 'A'+stop(0)+'T'*17+stop(1)+'A'+stop(2)+'B'+stop(0)+'A'+stop(1)+'T'*17+stop(2)+three
    return ''.join({'1': one, '2': two, '3': three}[c] for c in u)
def look(W, S, n):                              # smallest and largest distance, smallest kinetic energy, for every flight
    y = X.lift(W); small = np.full(W.shape[1], 9.); large = 0*small; slow = 9+0*small
    for i in range(n+1):
        d = np.sqrt(np.array([y[j]**2+y[j+1]**2 for j in (0, 2, 4)])); small = np.minimum(small, d.min(0)); large = np.maximum(large, d.max(0)); slow = np.minimum(slow, (y[6:12]**2).sum(0)/6)
        if i < n: y = X.step(y, S/n)
    return small, large, slow
def main():
    B = X.load(); names = {'T': 'one lap of the merry-go-round', 'F': 'the way to a stop and back', 'A': 'first figure', 'B': 'second figure'}
    for b in 'TFAB':
        W = np.array(B[b][1]).T; small, large, slow = look(W, X.first_guess(W), 256); s = np.sort(slow)
        print('%s (%s, %d flights): distances between %.4f and %.2f, kinetic energy at least %s' % (b, names[b], W.shape[1], small.min(), large.max(), '%.3f, except in the flight of the stop' % s[1] if b == 'F' else '%.3f' % s[0]))
    if len(sys.argv) < 2: return
    u = sys.argv[1]; t0 = time.time(); K, W0 = X.chain(recipe(u), B); print('word %s: chain of %d flights, %d of them near a stop' % (u, len(K), recipe(u).count('F')))
    W, S = X.solve(K, W0, 128); y = X.flow(W, S, 256); err = abs(X.arrival(y, K)-np.roll(W, -1, 1)).max(); small, large, slow = look(W, S, 256)
    dot = lambda i, j: y[i]*y[j]+y[i+1]*y[j+1]; mid = np.where(dot(0, 2) > 0, 1, np.where(dot(2, 4) < 0, 2, 3)); v, perm = X.letters(mid); r = X.reduce_cyclic(v); w = X.reduce_cyclic(u)
    ok = err < 1e-6 and perm == [1, 2, 3] and bool((mid == K).all()) and len(r) == len(w) and w in r+r
    print('a periodic orbit: closing error %.1e, period %.1f, %d syzygies, reduced word %s' % (err, y[12].sum(), len(v), r or 'empty'))
    print('its distances stay between %.4f and %.2f' % (small.min(), large.max())); print('%d flights have a kinetic energy below 0.01: these are the near stops, too close to rest to be measured in this precision' % (slow < .01).sum())
    print('CHECK PASSED' if ok else 'CHECK FAILED', '(%.0f s)' % (time.time()-t0)); sys.exit(0 if ok else 1)
if __name__ == '__main__': main()
