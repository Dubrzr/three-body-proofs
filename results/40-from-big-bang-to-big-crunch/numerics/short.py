#!/usr/bin/env python3
"""Short motions which start and end at an equilateral triple collision (three equal masses, zero angular momentum, energy -1).

An ordinary computation, without error bounds: the proof of result XL does not use it. Each motion of short.txt is symmetric in time around
its middle instant, and two numbers p, q give the positions and the velocities at this instant:
  type A: the bodies are on a line, at p, q and -p-q, and the velocities are perpendicular to the line;
  type B: body k is at the middle of the two others, at distances p; these two have the same velocity, of direction q (in radians);
  type C: an isosceles triangle, apex k, half base p, height 3q; the velocity of the apex is parallel to the base.
The program starts from the middle, follows Newton's law until the triangle is a hundred times smaller than one unit, writes the numbers of the
bodies in the middle at the alignments, and draws the motions.      python3 short.py [picture.png]      Needs numpy, scipy, matplotlib."""
import sys, os
import numpy as np
from scipy.integrate import solve_ivp

def middle(kind, k, p, q):
    """positions and velocities (complex numbers) at the instant of symmetry"""
    i, j = k % 3, (k + 1) % 3; k -= 1; z = np.zeros(3, complex); v = np.zeros(3, complex)      # indices of the two other bodies
    if kind == 'A': x = np.array([p, q, -p - q]); z[:] = x; v[:] = 1j * np.array([x[1] - x[2], x[2] - x[0], x[0] - x[1]])
    if kind == 'B': z[i], z[j] = p, -p; v[i] = v[j] = np.exp(1j * q); v[k] = -2 * v[i]
    if kind == 'C': z[i], z[j], z[k] = -p - 1j * q, p - 1j * q, 2j * q; b = 3 * q / p; v[i], v[j], v[k] = 1 + 1j * b, 1 - 1j * b, -2
    potential = sum(1 / abs(z[a] - z[b]) for a, b in ((0, 1), (1, 2), (2, 0)))
    return z, v * np.sqrt(2 * (potential - 1) / (abs(v) ** 2).sum())                            # energy -1

def law(t, y):
    z = y[:3] + 1j * y[3:6]; d = z[:, None] - z[None, :]; r = abs(d); np.fill_diagonal(r, 1); a = -(d / r ** 3).sum(1)
    return np.concatenate([y[6:12], a.real, a.imag])
def sides(y): z = y[:3] + 1j * y[3:6]; return np.array([abs(z[1] - z[2]), abs(z[2] - z[0]), abs(z[0] - z[1])])

def fall(z, v, size=.01):
    """from the middle to the triple collision"""
    small = lambda t, y: sides(y).max() - size
    small.terminal = True; small.direction = -1
    line = lambda t, y: (y[1] - y[0]) * (y[5] - y[3]) - (y[4] - y[3]) * (y[2] - y[0])
    return solve_ivp(law, (0, 60), np.concatenate([z.real, z.imag, v.real, v.imag]), method='DOP853', rtol=1e-13, atol=1e-15, events=(small, line), dense_output=True)

def mirror(kind, k):
    """the symmetry of the motion: what it does to the plane, and to the three bodies"""
    i, j = k % 3, (k + 1) % 3; perm = [0, 1, 2]
    if kind != 'A': perm[i], perm[j] = j, i
    return {'A': np.conj, 'B': lambda z: -z, 'C': lambda z: -np.conj(z)}[kind], perm

def word(kind, k, s):
    """the numbers of the bodies in the middle, over the whole motion"""
    half = [1 + int(np.argmax(sides(s.sol(t)))) for t in s.t_events[1] if t > 1e-9]; perm = mirror(kind, k)[1]
    return ''.join(map(str, [1 + perm[a - 1] for a in half[::-1]] + ([k] if kind != 'C' else []) + half))

if __name__ == '__main__':
    here = os.path.dirname(os.path.abspath(__file__)); L = [l.split() for l in open(os.path.join(here, 'short.txt')) if l.strip() and l[0] != '#']; curves = []
    for w, kind, k, p, q in L:
        k = int(k); z, v = middle(kind, k, float(p), float(q)); s = fall(z, v); c = sides(s.y[:, -1]); f, perm = mirror(kind, k)
        print(f'{w:>16}  lasts {2 * s.t[-1]:.4f}, ends with the sides {c[0]:.5f} {c[1]:.5f} {c[2]:.5f}, word read again: {word(kind, k, s) == w}')
        t = s.t[-1] * (1 - (1 - np.linspace(0, 1, 1500)) ** 3); y = s.sol(t); Z = (y[:3] + 1j * y[3:6]).T; curves.append((w, np.concatenate([f(Z[::-1][:, perm]), Z])))
    if len(sys.argv) > 1:
        import matplotlib; matplotlib.use('Agg'); import matplotlib.pyplot as plt
        C = [c for c in curves if c[0] in sys.argv[2:]] or curves; m = -(-len(C) // 4); fig, ax = plt.subplots(m, 4, figsize=(9.2, 2.05 * m), facecolor='white')
        for a in ax.ravel(): a.axis('off')
        for a, (w, Z) in zip(ax.ravel(), C):
            u = np.exp(-.5j * np.angle((Z ** 2).sum())); r = 1.04 * abs((u * Z).real).max()              # turned so that its longest side is horizontal
            a.set_aspect('equal'); a.set_title(w, fontsize=10); a.set_xlim(-r, r); a.set_ylim(-.72 * r, .72 * r)
            for b, col in enumerate(('#c8102e', '#1240be', '#e08f00')): a.plot((u * Z[:, b]).real, (u * Z[:, b]).imag, color=col, lw=1)
            a.plot(0, 0, 'o', color='black', ms=4.5)
        fig.tight_layout(); fig.savefig(sys.argv[1], dpi=110)
