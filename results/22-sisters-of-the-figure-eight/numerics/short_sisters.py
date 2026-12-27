#!/usr/bin/env python3
"""Short sisters of the figure eight, integrated with ordinary floating point numbers. This is a check, not a proof, and these orbits are not
used by the proof in ../coq. For each line of short_sisters.csv, the program integrates Newton's equations and prints
  - how far the triangle at the time T/6 is from a mirror image of the triangle at the time 0, with the bodies renamed;
  - how far the bodies are, at the time T/3, from the places of the bodies at the time 0 (they follow one closed curve);
  - the bodies met in the middle during a sixth of the period.
Needs numpy and scipy. Usage: python3 short_sisters.py      (a few seconds)"""
import csv, os
import numpy as np
from scipy.integrate import solve_ivp

def field(t, y):
    x, v = y[:6].reshape(3, 2), y[6:]
    a = np.zeros((3, 2))
    for i, j in ((0, 1), (0, 2), (1, 2)):
        d = x[j] - x[i]
        f = d / np.dot(d, d) ** 1.5
        a[i] += f
        a[j] -= f
    return np.concatenate([v, a.ravel()])

def area(t, y):
    (x1, y1), (x2, y2), (x3, y3) = y[:6].reshape(3, 2)
    return (x2 - x1) * (y3 - y1) - (y2 - y1) * (x3 - x1)

def middle(x):
    return min(range(3), key=lambda k: np.dot(x[(k + 1) % 3] - x[k], x[(k + 2) % 3] - x[k])) + 1

here = os.path.dirname(os.path.abspath(__file__))
rows = csv.DictReader(l for l in open(os.path.join(here, 'short_sisters.csv')) if not l.startswith('#'))
for r in rows:
    v1, v2, T = float(r['v1']), float(r['v2']), float(r['T'])
    y0 = np.array([-1, 0, 1, 0, 0, 0, v1, v2, v1, v2, -2 * v1, -2 * v2], dtype=float)
    s = solve_ivp(field, (0, T / 3), y0, method='DOP853', rtol=2.3e-14, atol=1e-15, events=area, dense_output=True)
    start, sixth, third = y0[:6].reshape(3, 2), s.sol(T / 6)[:6].reshape(3, 2), s.sol(T / 3)[:6].reshape(3, 2)
    # best mirror image: complex numbers, w = u * conjugate(z), for the two cyclic renamings
    z, w = start @ [1, 1j], sixth @ [1, 1j]
    mirror = min(np.abs(np.roll(w, -k) - np.vdot(np.conj(z), np.roll(w, -k)) / np.vdot(z, z) * np.conj(z)).max() for k in (1, 2))
    close = min(np.abs(np.roll(third, -k, axis=0) - start).max() for k in (1, 2))
    word = [3] + [middle(y[:6].reshape(3, 2)) for t, y in zip(s.t_events[0], s.y_events[0]) if 1e-6 < t < T / 6 - 1e-6]
    print(f"v = ({v1:.6f}, {v2:.6f})  T = {T:9.4f}   mirror {mirror:.0e}   same curve {close:.0e}   middle bodies {''.join(map(str, word))}")
