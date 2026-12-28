"""The picture road.png. Left: three equal stars on the figure eight, on the same road with the same timetable. Right: the same start, with one star 20 % heavier.
Needs numpy, scipy and matplotlib. A few seconds."""
import os
import numpy as np
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
from follow import LAP, run

HERE = os.path.dirname(os.path.abspath(__file__))
back, light, rail = '#0b0d14', '#c9cedb', '#4a5265'
colors = ['#ff7f6e', '#8cc8ff', '#ffc446']
fig, axes = plt.subplots(1, 2, figsize=(13, 5.2), dpi=100, facecolor=back)
eight = run([1, 1, 1], LAP)(np.linspace(0, LAP, 2000))
for ax, m, title, laps in ((axes[0], [1, 1, 1], 'three equal stars', 1), (axes[1], [1, 1, 1.2], 'the yellow star is 20 % heavier', 0.60)):
    ax.set_facecolor(back)
    sol = run(m, laps * LAP)
    ax.plot(eight[0], eight[1], color=rail, lw=9, solid_capstyle='round', zorder=1)
    t = np.linspace(0, laps * LAP, 3000)
    end = 0.30 * LAP if m[2] == 1 else laps * LAP
    for b in range(3):
        if m[2] != 1:
            ax.plot(*sol(t)[2 * b:2 * b + 2], color=colors[b], lw=2, zorder=2)
        x, y = sol(end)[2 * b:2 * b + 2]
        ax.scatter([x], [y], s=330 if not (b == 2 and m[2] > 1) else 480, color=colors[b], zorder=4, edgecolors=back, linewidths=1.5)
    if m[2] == 1:
        for b in range(3):                                              # a short trail behind each star
            for k in range(40):
                s = np.linspace(end - 0.09 * LAP * (k + 1) / 40, end - 0.09 * LAP * k / 40, 6)
                ax.plot(*sol(s)[2 * b:2 * b + 2], color=colors[b], lw=5 * (1 - k / 40) + 0.4, alpha=1 - k / 40, zorder=3, solid_capstyle='butt')
    ax.set_title(title, color=light, fontsize=17, pad=12)
    ax.set_aspect('equal'); ax.set_xlim(-1.72, 1.72); ax.set_ylim(-1.2, 1.2); ax.axis('off')
fig.subplots_adjust(left=0.01, right=0.99, top=0.88, bottom=0.02, wspace=0.03)
fig.savefig(os.path.join(HERE, 'road.png'), facecolor=back)
