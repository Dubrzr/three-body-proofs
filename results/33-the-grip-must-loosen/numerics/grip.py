#!/usr/bin/env python3
"""The grip must loosen, with ordinary floating point numbers. This is a check and an illustration, not a proof: the proof in ../coq does not use these numbers.

Units: G = 1, the two bodies of the pair have the mass 1, and their circle has the radius 1. The circular pair alone has the potential 1/2 and the energy -1/4.
  1. For masses of the visitor from 0.01 to 1000, the program sends the visitor from far below towards the circular pair, and measures when the potential U
     of the three bodies goes below 1/2 after the first passage: always, sooner or later.
  2. For energies closer and closer to -1/4, that is for slower and slower visitors, it looks for a light visitor which leaves no trace (the pair neither opens
     nor closes at the instant when the visitor stops, so that the future is the past played backwards), and prints the lowest value of U on the whole motion.
Needs numpy and scipy. Usage: python3 grip.py      (less than a minute)"""
import numpy as np
from scipy.integrate import solve_ivp

def reduced(t, y, mu):                                 # r = distance of the pair to the axis, z = height of the visitor above the pair, a = angle of the pair
    r, p, z, w, a = y
    k3 = (r * r + z * z) ** -1.5
    return p, 0.25 / r**3 - 0.25 / r**2 - mu * r * k3, w, -(2 + mu) * z * k3, 0.5 / r**2

def tight(r, z, mu): return 1 / r + 4 * mu / np.sqrt(r * r + z * z)          # U divided by its value for the circular pair alone

def start(mu, gap, far):                               # the pair on its circle, the visitor far below, the total energy is -1/4 + gap
    v = np.sqrt(gap * (2 + mu) / mu)
    return [1 - 4 * mu / far**3, -12 * mu * v / far**4, -far, np.sqrt(v * v + 2 * (2 + mu) / far), 0]

def until(y, mu, *events, step=np.inf):                # follows the motion until one of the events
    for event in events: event.terminal = True
    return solve_ivp(reduced, (0, 1e7), y, method='DOP853', rtol=1e-10, atol=1e-12, args=(mu,), events=events, max_step=step)

def passage(t, y, mu): return y[2]
def looser(t, y, mu): return tight(y[0], y[2], mu) - 1
def stop(t, y, mu): return y[3]
def high(t, y, mu): return y[2] - 100
looser.direction = stop.direction = -1

def escapes(mu, gap, far):
    y = until(start(mu, gap, far), mu, stop, high).y[:, -1]
    return y[2] > 99 and y[3] ** 2 / 2 > (2 + mu) / y[2]

def at_the_stop(mu, gap, far, step=np.inf):            # the state when the visitor stops, and the lowest U until then
    s = until(start(mu, gap, far), mu, stop, step=step)
    return s.y[:, -1], tight(s.y[0], s.y[2], mu).min()

if __name__ == '__main__':
    print("1. After the first passage, U goes below its value for the circular pair alone")
    for mu in (0.01, 0.1, 0.5, 2, 10, 100, 1000):
        line = []
        for speed in (0.2, 1, 5):
            y = until(start(mu, speed**2 * mu / (2 + mu), 200.0), mu, passage).y[:, -1]
            s = until(y, mu, looser, step=0.5)
            line.append(f"{(s.y[4, -1] - y[4]) / (2 * np.pi):.2f}{'' if (s.y[2] >= -1e-9).all() else ' (after another passage)'}")
        print(f"   visitor of mass {mu:<5} coming with the speed 0.2, 1 or 5: after " + ", ".join(line) + " turn(s) of the pair")

    print("2. Light and slow visitors which leave no trace")
    for gap in (0.01, 0.001, 0.0001):
        lo, hi, far = 0.5 * np.sqrt(gap), 2 * np.sqrt(gap), 200.0
        while hi / lo > 1.001:                             # the critical mass: a lighter visitor leaves for ever, a heavier one falls back
            mid = np.sqrt(lo * hi)
            if escapes(mid, gap, far): lo = mid
            else: hi = mid
        b, last = 1.32 * hi, None
        while True:                                        # the first mass, below 1.32 times the critical one, for which the pair is at rest radially at the stop
            p = at_the_stop(b, gap, far)[0][1]
            if last is not None and last * p < 0: break
            last, b = p, b * 0.99
        a, b = b, b / 0.99
        for _ in range(30):
            mid = (a + b) / 2
            if at_the_stop(mid, gap, far)[0][1] * p > 0: a = mid
            else: b = mid
        y, low = at_the_stop(a, gap, far, 1.0)
        print(f"   energy {gap - 0.25:+.4f}: visitor of mass {a:.6f}, it stops at the height {y[2]:.0f} after {y[4] / (2 * np.pi):.0f} turns of the pair (radial speed of the pair: {y[1]:+.0e});"
              f" the lowest U is {100 * low:.2f} % of its value for the pair alone")
