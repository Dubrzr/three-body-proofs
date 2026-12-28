"""The picture exact.png: eight motions of three stars of different masses (3, 2 and 1 above; 1, 4 and 1 below). They come from the corners of the dotted triangle, and go to the corners of its
exact image in a mirror (the thin green line), which is turned each time. At the same instant, the three stars cross this line at right angles: the future is the image of the past.
The camera moves back when the stars are far apart, so that each path can be seen from one end to the other.   Needs numpy, scipy and matplotlib. A few seconds."""
import os
import numpy as np
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
from exact_mirror import HERE, S, go, image, start

colors, back, light, gold = ['#ff7f6e', '#8cc8ff', '#ffc446'], '#0b0d14', '#c9cedb', '#ffd98a'
FAR = np.arccosh(1500.)                                        # the pictures stop when the three stars are 1500 times farther apart than at the closest moment
def zoom(w): return .15 + .85 * (np.sqrt(w * w + 1.2) - np.sqrt(1.2)) / (np.sqrt(FAR ** 2 + 1.2) - np.sqrt(1.2))


R = .72
fig, axes = plt.subplots(2, 4, figsize=(16, 8.2), dpi=100, facecolor=back)
for row, c in zip(axes, S['sets']):
    m, A = np.array(c['masses'], float), np.array([complex(*v) for v in c['arrival']])
    n = np.sqrt(m.sum() * (abs(A) ** 2).sum() / 3)
    for ax, p_ in zip(row, c['mirrors']):
        line = p_['line']
        q, v = start(m, p_['start'], line)
        size = lambda z: np.sqrt((m[:, None] * abs(z) ** 2).sum(0))
        r0 = np.sqrt((m * abs(q) ** 2).sum())
        t = r0 ** 1.5 * np.concatenate([[0], np.geomspace(1e-3, 1e7 / r0 ** 1.5, 4000)])

        def seen(sol):
            """The path as the camera sees it: the shape of the triangle, times a factor which grows slowly from the closest moment to the farthest one."""
            z = sol.y[:3] + 1j * sol.y[3:6]
            w = np.arccosh(np.maximum(1, size(z) / size(z)[0]))
            keep = w <= FAR
            return (z / size(z) * zoom(w))[:, keep] * np.sqrt((m * abs(A) ** 2).sum()) / n
        f, p = seen(go(m, q, v, t[-1], t_eval=t)), seen(go(m, q, -v, t[-1], t_eval=t))
        ax.set_xlim(-R, R); ax.set_ylim(-R, R); ax.set_aspect('equal'); ax.axis('off')
        k = [0, 1, 2, 0]
        X, Y = -A / n, image(A, line) / n
        e = np.exp(1j * np.radians(line))
        ax.plot([-R * e.real, R * e.real], [-R * e.imag, R * e.imag], '-', color='#7fe3c4', lw=1.1, alpha=.8, zorder=1)
        ax.plot(X[k].real, X[k].imag, ':', color=light, lw=1.8, zorder=2)
        ax.plot(Y[k].real, Y[k].imag, '-', color=gold, lw=1.8, zorder=2)
        for s in range(3):
            ms = 10.5 * np.sqrt(m[s])
            ax.plot(p[s].real, p[s].imag, color=colors[s], lw=1.7, alpha=.55, zorder=3)
            ax.plot(f[s].real, f[s].imag, color=colors[s], lw=2.8, zorder=4)
            ax.plot(Y[s].real, Y[s].imag, 'o', ms=ms, color=colors[s], mec=back, mew=1.5, zorder=6)
            ax.plot(X[s].real, X[s].imag, 'o', ms=.6 * ms, color=back, mec=colors[s], mew=1.8, zorder=5)
fig.subplots_adjust(left=.01, right=.99, top=.985, bottom=.015, wspace=.03, hspace=.04)
fig.savefig(os.path.join(HERE, 'exact.png'), facecolor=back)
