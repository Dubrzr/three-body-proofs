"""The picture table.png: the sixteen motions of motions.json, in a table. The row says which star comes, the column says which star leaves. Needs numpy, scipy and matplotlib. A few seconds."""
import os
import numpy as np
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
from motions import HERE, MOTIONS, go, start

colors, back, light = ['#ff7f6e', '#8cc8ff', '#ffc446'], '#0b0d14', '#c9cedb'
VIEW = 2.9


def path(y, T, inside=True):
    s, _ = go(y, T)
    t = np.arange(0, s.t[-1], .01)
    y = s.sol(t)
    q = y[:3] + 1j * y[3:6]
    if inside:                                                 # until a star is out of the picture
        out = np.nonzero(abs(q).max(0) > 1.55 * VIEW)[0]
        q = q[:, :out[0]] if len(out) else q
    return q


fig, axes = plt.subplots(4, 4, figsize=(15, 15), dpi=92, facecolor=back)
for ax, m in zip(axes.flat, MOTIONS):
    if 'middle' in m:
        after, before = path(start(m['middle']), 300), path(start(m['middle'], -1), 300)
    else:
        ring = path(start(m['periodic']), m['period'], False)
        ring = np.concatenate([ring, ring[:, :1]], axis=1)
        way = path(start(m['start']), 300) if 'start' in m else ring[:, :1]
        after, before = (ring, way) if m['leaves'] is None else (way, ring)
    # we turn the picture: the star that comes enters on the left, otherwise the star that leaves goes out on the right
    if m['comes'] or m['leaves']:
        z = (before if m['comes'] else after)[(m['comes'] or m['leaves']) - 1, -1]
        turn = np.exp(1j * ((np.pi * .9 if m['comes'] else .45) - np.angle(z)))
        after, before = after * turn, before * turn
    for s in range(3):
        ax.plot(before[s].real, before[s].imag, color=colors[s], lw=1.3, alpha=.5, zorder=2)
        ax.plot(after[s].real, after[s].imag, color=colors[s], lw=1.9, zorder=3)
    ax.set_xlim(-VIEW, VIEW); ax.set_ylim(-VIEW, VIEW); ax.set_aspect('equal'); ax.axis('off')
fig.subplots_adjust(left=.085, right=.995, top=.93, bottom=.005, wspace=.02, hspace=.02)
for k in range(4):
    b = axes[0, k].get_position()
    fig.text((b.x0 + b.x1) / 2, .957, f'{k+1} leaves' if k < 3 else 'nobody leaves', color=colors[k] if k < 3 else light, ha='center', va='center', fontsize=24)
    b = axes[k, 0].get_position()
    fig.text(.04, (b.y0 + b.y1) / 2, f'{k+1} comes' if k < 3 else 'nobody comes', color=colors[k] if k < 3 else light, ha='center', va='center', rotation=90, fontsize=24)
fig.savefig(os.path.join(HERE, 'table.png'), facecolor=back)
