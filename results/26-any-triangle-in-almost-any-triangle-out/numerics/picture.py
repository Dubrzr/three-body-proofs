#!/usr/bin/env python3
"""The picture paths.png: a motion of three equal stars which comes from an equilateral triangle and leaves on a straight line, with the star 1 in the middle.
The start is found by aim.py, for a rather strong attraction, so that the two encounters can be seen. Needs numpy, scipy and matplotlib. Half a minute."""
import numpy as np
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
import aim

w = np.exp(2j * np.pi / 3)
A, B = np.array([1, w, w * w]) / np.sqrt(3), np.array([1, 0, -1]) / np.sqrt(2) + 0j
eps, near, far = 0.06, 3.4, 300
q, u, (i, j, k), error, turn = aim.aim(A, B, eps)
print('first the stars', i, k, 'then the stars', j, k, '. Largest error on the final velocities:', error)
t = np.concatenate([np.linspace(0, near, 6000), np.linspace(near, far, 3000)[1:]])
after, before = aim.follow(q, u, eps, path=t), aim.follow(q, -u, eps, path=t)
colors, back, light = ['#ffc446', '#8cc8ff', '#ff7f6e'], '#0b0d14', '#c9cedb'
fig, axes = plt.subplots(1, 3, figsize=(15, 5.6), dpi=110, facecolor=back)
def triangle(ax, p, size):
    c = p[[0, 1, 2, 0]]
    ax.plot(c.real, c.imag, color=light, lw=1.3, zorder=2)
    for n in range(3): ax.plot(p[n].real, p[n].imag, 'o', ms=size, color=colors[n], mec=back, mew=2, zorder=4)
for ax, title in zip(axes, ('long before: an equilateral triangle', 'the two encounters', 'long after: a straight line')):
    ax.set_aspect('equal'); ax.axis('off'); ax.set_title(title, color=light, fontsize=15, pad=12)
for ax, path in ((axes[0], before), (axes[2], after)):
    for n in range(3): ax.plot(path[n].real, path[n].imag, color=colors[n], lw=1.6, zorder=3)
    triangle(ax, path[:, -1], 13)
n = 6000
path = np.concatenate([before[:, n - 1::-1], after[:, 1:n]], axis=1)
for s in range(3):
    axes[1].plot(path[s].real, path[s].imag, color=colors[s], lw=2.6, zorder=3)
    axes[1].annotate('', xy=(path[s, -1].real, path[s, -1].imag), xytext=(path[s, -60].real, path[s, -60].imag), arrowprops=dict(arrowstyle='-|>', color=colors[s], lw=2.6, mutation_scale=22), zorder=4)
for step, (a, b) in enumerate(((i, k), (j, k))):       # where the two encounters take place
    side = path[:, :n - 1] if step == 0 else path[:, n - 1:]
    m = np.argmin(abs(side[a] - side[b])); c = (side[a, m] + side[b, m]) / 2
    axes[1].add_patch(plt.Circle((c.real, c.imag), .3, fill=False, ec=light, lw=1.3, ls=(0, (4, 3)), zorder=5))
    axes[1].text(c.real - .38, c.imag + (.12 if step else -.3), 'second' if step else 'first', color=light, fontsize=13, va='center', ha='right')
fig.subplots_adjust(wspace=.08)
fig.savefig('paths.png', facecolor=back, bbox_inches='tight', pad_inches=.25)
