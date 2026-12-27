#!/usr/bin/env python3
"""The picture pingpong.png: two equal stars and a light one, ten times lighter, which plays ping-pong between them. They come from an equilateral triangle and leave on a straight line,
with the light star in the middle. The motion is found by pingpong.py. Needs numpy, scipy and matplotlib. Less than a minute."""
import numpy as np
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
import pingpong as pp

m, w = np.array([1, .1, 1]), np.exp(2j * np.pi / 3)
def normal(v): v = np.array(v, complex); v -= (m * v).sum() / m.sum(); return v / np.sqrt((m * abs(v) ** 2).sum())
A, B, eps = normal([1, w, w * w]), normal([1, 0, -1]), .012
chain = [c for c in pp.chains(m, A, B) if c[3] == 4 and c[0] == 0][0]
r = pp.aim(m, A, B, chain, eps); (i, c, k), M, at, x = r['order'], r['masses'], r['at'], r['start']
print('largest error, all conditions together:', r['error'])
def positions(z):                                      # from relative positions to positions, the centre of mass at rest
    q = np.zeros((3, z.shape[1]), complex); q[c] = -(M[0] * z[0] + M[2] * z[1]) / M.sum(); q[i], q[k] = q[c] + z[0], q[c] + z[1]; return q
def piece(z, t): return positions(pp.flow(z, M, eps, t[-1], path=t))
near, far = np.linspace(0, 1, 6000)[1:], np.concatenate([np.linspace(0, 12, 4000), np.linspace(12, 400, 2000)[1:]])
before = piece(x[0] * np.array([1, 1, -1, -1]), far); after = piece(x[-1], far)
middle = [piece(x[q], np.concatenate([[0], near]) * (at[q + 1] - at[q])) for q in range(len(at) - 1)]
colors, back, light = ['#ffc446', '#8cc8ff', '#ff7f6e'], '#0b0d14', '#c9cedb'; size = [17, 10, 17]
fig = plt.figure(figsize=(15, 6.4), dpi=110, facecolor=back); axes = [fig.add_axes(p) for p in ([.01, .06, .25, .78], [.27, .02, .47, .86], [.75, .06, .24, .78])]
for ax in axes:
    ax.set_aspect('equal'); ax.axis('off')
for x0, title in ((.135, 'long before: an equilateral triangle'), (.505, 'five encounters, one after the other'), (.87, 'long after: a straight line')): fig.text(x0, .93, title, color=light, fontsize=16, ha='center')
for ax, path in ((axes[0], before), (axes[2], after)):
    p = path[[0, 1, 2, 0], -1]; ax.plot(p.real, p.imag, color=light, lw=1.3, zorder=2)
    for n in range(3): ax.plot(path[n].real, path[n].imag, color=colors[n], lw=1.6, zorder=3); ax.plot(path[n, -1].real, path[n, -1].imag, 'o', ms=size[n], color=colors[n], mec=back, mew=2, zorder=4, clip_on=False)
    ax.margins(.08)
cut = lambda path, T: path[:, :np.searchsorted(far, T)]
whole = np.concatenate([cut(before, 2.6)[:, ::-1]] + middle + [cut(after, 4.6)], axis=1)
for n in (0, 2, 1):
    axes[1].plot(whole[n].real, whole[n].imag, color=colors[n], lw=2.6 if n != 1 else 1.9, zorder=3 + (n == 1))
    if n == c: axes[1].plot(whole[n, -1].real, whole[n, -1].imag, 'o', ms=9, color=colors[n], zorder=5); continue   # at the end, the light star stays in the middle
    axes[1].annotate('', xy=(whole[n, -1].real, whole[n, -1].imag), xytext=(whole[n, -25].real, whole[n, -25].imag), arrowprops=dict(arrowstyle='-|>', color=colors[n], lw=2.4, mutation_scale=20), zorder=5)
pieces = [cut(before, 2.6)] + middle + [cut(after, 4.6)]
for e in range(5):                                     # where the encounters take place
    s = i if e % 2 == 0 else k; q = pieces[e]; d = np.argmin(abs(q[s] - q[c])); z = (q[s, d] + q[c, d]) / 2
    axes[1].add_patch(plt.Circle((z.real, z.imag), .15, fill=False, ec=light, lw=1.2, ls=(0, (4, 3)), zorder=6)); out = np.sign(z.imag)
    axes[1].text(z.real, z.imag + out * .36, str(e + 1), color=light, fontsize=16, ha='center', va='center', zorder=6)
fig.savefig('pingpong.png', facecolor=back)
