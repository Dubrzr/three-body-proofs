#!/usr/bin/env python3
"""The picture digits.png: the game with 31 crossings, found with Newton's equations (see count.py), and the half turn cut into steps of 1/10. Needs numpy, scipy and matplotlib."""
import numpy as np
import matplotlib; matplotlib.use('Agg')
import matplotlib.pyplot as plt
import count

m, N, n, shocks, r = count.play(1, 1e-4); assert n == 31
u, v, P, Q, t = r.y; a, b = u * u, v * v; M = 2 + m; x0 = -(m * a + a + b) / M; x1, x2 = x0 + a, x0 + a + b
t = t - t[np.argmin(a + b)]; ink, red, blue = '#222222', '#c2410c', '#1d4ed8'
fig, (A, B) = plt.subplots(1, 2, figsize=(11, 4.6), width_ratios=[1.55, 1]); T = 14
s = abs(t) < T * 1.6; A.plot(t[s], x0[s], color=blue, lw=2.6); A.plot(t[s], x2[s], color=blue, lw=2.6); A.plot(t[s], x1[s], color=red, lw=.8)
A.set_xlim(-T, T); h = x2[abs(t) < T].max(); A.set_ylim(-h * 1.02, h * 1.02); A.set_yticks([]); A.set_xticks([]); A.set_xlabel('time', color=ink); A.set_ylabel('position on the line', color=ink)
A.set_title('Two big stars (blue) and a light one (red): 31 crossings', color=ink, fontsize=11)
for q in A.spines.values(): q.set_visible(False)
th = np.linspace(0, np.pi, 300); B.plot(np.cos(th), np.sin(th), color=ink, lw=1.2); B.plot([-1, 1], [0, 0], color=ink, lw=1.2); al = (np.pi - 3.1) / 2
for j in range(32): w = al + j * .1; B.plot([0, np.cos(w)], [0, np.sin(w)], color=red, lw=.8)
for j in range(1, 32): w = al + (j - .5) * .1; B.text(1.07 * np.cos(w), 1.07 * np.sin(w), str(j), ha='center', va='center', fontsize=6.5, color=ink)
B.set_aspect('equal'); B.axis('off'); B.set_ylim(-.12, 1.2); B.set_title('Half a turn holds 31 steps of 1/10, because pi = 3.14...', color=ink, fontsize=11)
fig.tight_layout(); fig.savefig('digits.png', dpi=150, facecolor='white')
