"""The picture grip.png: how tightly the three stars are packed (their potential U, compared with the twins alone), around the first passage of three visitors which leave no trace.
The lighter and slower the visitor, the less U goes below the line; but it always does.   Needs numpy, scipy and matplotlib. A few seconds."""
import os
import numpy as np
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
from scipy.integrate import solve_ivp
from grip import passage, reduced, start, tight, until

HERE = os.path.dirname(os.path.abspath(__file__))
back, light = '#0b0d14', '#c9cedb'
cases = [(0.134572, 0.01, '#ff7f6e', '13 %'), (0.040372, 0.001, '#8cc8ff', '4 %'), (0.012837, 0.0001, '#ffc446', '1.3 %')]          # mass and energy above that of the pair (from grip.py)
fig, ax = plt.subplots(figsize=(13, 6.4), dpi=100, facecolor=back)
ax.set_facecolor(back)
for mu, gap, color, name in cases:
    y0 = start(mu, gap, 200.0)
    t0 = until(y0, mu, passage).t[-1]
    s = solve_ivp(reduced, (0, t0 + 110), y0, method='DOP853', rtol=1e-10, atol=1e-12, args=(mu,), dense_output=True)
    t = np.linspace(t0 - 40, t0 + 105, 6000)
    r, p, z, w, a = s.sol(t)
    ax.plot((a - s.sol(t0)[4]) / (2 * np.pi), 100 * tight(r, z, mu), color=color, lw=2.6, label=f'visitor weighing {name} of a twin')
ax.axhline(100, color=light, lw=1.4, ls=(0, (6, 4)), zorder=1)
ax.set_xlim(-2.2, 4.6); ax.set_ylim(70, 168)
ax.text(-2.15, 98.6, 'the twins alone', color=light, ha='left', va='top', fontsize=15)
ax.set_xlabel('turns of the twins since the visitor went through', color=light, fontsize=15)
ax.set_ylabel('how tightly the three stars are packed (%)', color=light, fontsize=15)
ax.tick_params(colors=light, labelsize=13)
for k in ax.spines.values(): k.set_color('#3a4152')
leg = ax.legend(loc='upper right', frameon=False, fontsize=15)
for x in leg.get_texts(): x.set_color(light)
fig.tight_layout()
fig.savefig(os.path.join(HERE, 'grip.png'), facecolor=back)
