#!/usr/bin/env python3
"""Draws the square of launches of the proof (square.png), for three equal masses or for the mass given on the command line. An illustration, not a proof.

Inside the white curve, the three bodies separate both in the past and in the future. Along a yellow line the shape of arrival is the same, along a blue line the shape
of departure is the same; the thick lines are the flat triangles. Needs numpy, scipy and matplotlib. Usage: python3 square.py [mu]      (about a minute)"""
import sys
import numpy as np
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
import pathlib

arguments, sys.argv = sys.argv[1:], ['aim.py', '1', '0', '0']          # read the class Square of aim.py without running its examples
code = (pathlib.Path(__file__).parent / 'aim.py').read_text().split("if len(sys.argv) == 4:")[0]
exec(code)
mu, n = float(arguments[0]) if arguments else 1.0, 280
square, x = Square(mu, 1 / 256), np.linspace(-1, 1, n + 1)
seen = np.concatenate([square.shapes([(a, b) for a in x]) for b in x]).reshape(n + 1, n + 1, 2)
arrival, departure = seen[..., 0], seen[..., 1]
fastest = np.minimum(np.maximum(abs(arrival), abs(departure)), 1.02)     # above 1, the third body leaves the twins together
inside = fastest < 1

picture = plt.figure(figsize=(6, 6), dpi=150, facecolor='black')
ax = picture.add_axes([.04, .04, .92, .92])
ax.imshow(np.where(inside[..., None], (.067, .067, .078), (.25, .243, .227)), origin='lower', extent=(-1, 1, -1, 1))
for shape in (-.85, -.6, -.35, -.15, -.05, -.02, 0, .02, .05, .15, .35, .6, .85):
    for what, color in ((arrival, '#ffc446'), (departure, '#9fd0ff')):
        ax.contour(x, x, np.where(inside, what, np.nan), [shape], colors=[color], linewidths=.75 if shape else 2, linestyles='solid')
ax.contour(x, x, fastest, [1 - 1e-4], colors='white', linewidths=1.6)
ax.axis('off')
frame = picture.add_axes([0, 0, 1, 1])
frame.axis('off'); frame.set_xlim(-1, 1); frame.set_ylim(-1, 1)
e = .945                                                                # one colour for each of the four sides of the turn
for corner, color in ((((e, 0), (e, e), (0, e)), '#e8a33a'), (((0, e), (-e, e), (-e, 0)), '#3f8fd0'), (((-e, 0), (-e, -e), (0, -e)), '#d2503f'), (((0, -e), (e, -e), (e, 0)), '#8b7fd6')):
    frame.plot(*zip(*corner), color=color, lw=9, solid_capstyle='butt', solid_joinstyle='miter')
picture.savefig('square.png', facecolor='black')
print("square.png")
