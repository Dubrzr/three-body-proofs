"""The picture turned.png: eight motions of the same three stars (masses 3, 2, 1). They come from the corners of the dotted triangle, and go to the corners of the golden one:
the same triangle, turned by the angle which is written. The camera moves back when the stars are far apart, so that each path can be seen from one end to the other.
An arriving star moves towards the centre and a leaving star moves away from it, so the velocities turn by this angle plus half a turn.
Needs numpy, scipy and matplotlib. A few seconds."""
import json, os
import numpy as np
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
from turn import A, HERE, M, S, go, start

ANGLES = [30, 75, 120, 165, 195, 240, 285, 330]                # between the two triangles, as they are seen in the sky
colors, back, light, gold = ['#ffc446', '#8cc8ff', '#ff7f6e'], '#0b0d14', '#c9cedb', '#ffd98a'
FAR = np.arccosh(1500.)                                        # the pictures stop when the three stars are 1500 times farther apart than at the closest moment
def zoom(w): return .15 + .85 * (np.sqrt(w * w + 1.2) - np.sqrt(1.2)) / (np.sqrt(FAR ** 2 + 1.2) - np.sqrt(1.2))


def seen(q):
    """The path as the camera sees it: the shape of the triangle, times a factor which grows slowly from the closest moment to the farthest one."""
    size = np.sqrt((M[:, None] * abs(q) ** 2).sum(0))
    w = np.arccosh(np.maximum(1, size / size[0]))
    keep = w <= FAR
    return (q / size * zoom(w))[:, keep]


size = np.sqrt((M * abs(A) ** 2).sum())
R = abs(A).max() / size * 1.13                                 # half the width of a picture
fig, axes = plt.subplots(2, 4, figsize=(16, 8.2), dpi=100, facecolor=back)
for ax, angle in zip(axes.flat, ANGLES):
    phi = (angle + 180) % 360                                  # the angle by which the velocities turn
    q, v = start(S['starts'][str(phi)])
    r0 = np.sqrt((M * abs(q) ** 2).sum())
    t = r0 ** 1.5 * np.concatenate([[0], np.geomspace(1e-3, 1e7 / r0 ** 1.5, 4000)])
    f, _ = go(q, v, t[-1], t_eval=t)
    p, _ = go(q, -v, t[-1], t_eval=t)
    f, p = seen(f.y[:3] + 1j * f.y[3:6]), seen(p.y[:3] + 1j * p.y[3:6])
    ax.set_xlim(-R, R); ax.set_ylim(-R, R); ax.set_aspect('equal'); ax.axis('off')
    k = [0, 1, 2, 0]
    X, Y = -A[k] / size, (A * np.exp(1j * np.radians(phi)))[k] / size
    ax.plot(X.real, X.imag, ':', color=light, lw=1.8, zorder=2)
    ax.plot(Y.real, Y.imag, '-', color=gold, lw=1.8, zorder=2)
    for s in range(3):
        ax.plot(p[s].real, p[s].imag, color=colors[s], lw=1.7, alpha=.55, zorder=3)
        ax.plot(f[s].real, f[s].imag, color=colors[s], lw=2.8, zorder=4)
        ax.plot(Y[s].real, Y[s].imag, 'o', ms=6 + 9 * np.cbrt(M[s] / M.max()), color=colors[s], mec=back, mew=1.5, zorder=6)
        ax.plot(X[s].real, X[s].imag, 'o', ms=7, color=back, mec=colors[s], mew=1.8, zorder=5)
    ax.text(-R, R, f'{angle}°', color='white', fontsize=23, va='top', ha='left')
fig.subplots_adjust(left=.01, right=.99, top=.985, bottom=.015, wspace=.03, hspace=.04)
fig.savefig(os.path.join(HERE, 'turned.png'), facecolor=back)
