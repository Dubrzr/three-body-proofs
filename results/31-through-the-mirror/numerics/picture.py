"""The picture mirror.png: eight motions of three equal stars. They come from the corners of the same dotted triangle, and go to the corners of its image in a mirror (the thin line), which is turned each time.
The camera moves back when the stars are far apart, so that each path can be seen from one end to the other.   Needs numpy, scipy and matplotlib. A few seconds."""
import os
import numpy as np
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
from mirror import A, HERE, S, go, image, start

colors, back, light, gold = ['#ffc446', '#8cc8ff', '#ff7f6e'], '#0b0d14', '#c9cedb', '#ffd98a'
FAR = np.arccosh(1500.)                                        # the pictures stop when the three stars are 1500 times farther apart than at the closest moment
def zoom(w): return .15 + .85 * (np.sqrt(w * w + 1.2) - np.sqrt(1.2)) / (np.sqrt(FAR ** 2 + 1.2) - np.sqrt(1.2))


def seen(q):
    """The path as the camera sees it: the shape of the triangle, times a factor which grows slowly from the closest moment to the farthest one."""
    size = np.sqrt((abs(q) ** 2).sum(0))
    w = np.arccosh(np.maximum(1, size / size[0]))
    keep = w <= FAR
    return (q / size * zoom(w))[:, keep]


R = .8
fig, axes = plt.subplots(2, 4, figsize=(16, 8.2), dpi=100, facecolor=back)
for ax, p_ in zip(axes.flat, S['mirrors']):
    B = image(p_['angle'])
    q, v = start(p_['start'])
    r0 = np.sqrt((abs(q) ** 2).sum())
    t = r0 ** 1.5 * np.concatenate([[0], np.geomspace(1e-3, 1e7 / r0 ** 1.5, 4000)])
    f, _ = go(q, v, t[-1], t_eval=t)
    p, _ = go(q, -v, t[-1], t_eval=t)
    f, p = seen(f.y[:3] + 1j * f.y[3:6]), seen(p.y[:3] + 1j * p.y[3:6])
    ax.set_xlim(-R, R); ax.set_ylim(-R, R); ax.set_aspect('equal'); ax.axis('off')
    k = [0, 1, 2, 0]
    X, Y = -A[k] / np.sqrt((abs(A) ** 2).sum()), B[k] / np.sqrt((abs(B) ** 2).sum())
    m = np.exp(1j * (np.radians(p_['angle']) / 2 + np.pi / 2))    # the mirror which exchanges the two triangles
    ax.plot([-R * m.real, R * m.real], [-R * m.imag, R * m.imag], '-', color='#7fe3c4', lw=1.1, alpha=.8, zorder=1)
    ax.plot(X.real, X.imag, ':', color=light, lw=1.8, zorder=2)
    ax.plot(Y.real, Y.imag, '-', color=gold, lw=1.8, zorder=2)
    for s in range(3):
        ax.plot(p[s].real, p[s].imag, color=colors[s], lw=1.7, alpha=.55, zorder=3)
        ax.plot(f[s].real, f[s].imag, color=colors[s], lw=2.8, zorder=4)
        ax.plot(Y[s].real, Y[s].imag, 'o', ms=14, color=colors[s], mec=back, mew=1.5, zorder=6)
        ax.plot(X[s].real, X[s].imag, 'o', ms=7, color=back, mec=colors[s], mew=1.8, zorder=5)
fig.subplots_adjust(left=.01, right=.99, top=.985, bottom=.015, wspace=.03, hspace=.04)
fig.savefig(os.path.join(HERE, 'mirror.png'), facecolor=back)
