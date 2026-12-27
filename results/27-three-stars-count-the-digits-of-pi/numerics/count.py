#!/usr/bin/env python3
"""Three stars count the digits of pi. This is a check with ordinary floating point numbers, not a proof: the proof is in ../coq.

Two stars of mass 1, and between them a light one of mass 1/cos(1/10^k) - 1. The three stars are on a line, and we solve Newton's equations. When the light star falls on a big one, it goes
straight back: this is the limit of the motions of the theorem, in which it passes beside the big star, closer and closer. (Near a shock the equations are written with the square roots of the
two distances, as Levi-Civita did: then nothing is infinite.) The program counts how many times the light star goes from one big star to the other during the meeting.

Usage: python3 count.py           k = 0, 1 and 2: it finds 3, 31 and 314 (half a minute)
       python3 count.py 1         only k = 1
Needs numpy and scipy."""
import sys
import numpy as np
from scipy.integrate import solve_ivp

def start(k, G):
    """The three stars just before the light one meets the first big one. Without attraction, the motion is a straight line in the plane of the shapes; the game which
    lasts as long as possible begins at the angle (pi - N g)/2, where g = 1/10^k is the price of one crossing and N the number of crossings."""
    g = 10.0 ** -k; m = 1 / np.cos(g) - 1; N = int(np.pi / g); al = (np.pi - N * g) / 2; M = 2 + m; ms = np.array([1, m, 1])
    dot = lambda x, y: (ms * x * y).sum(); e = np.array([-1, -1, 1 + m]); e = e / np.sqrt(dot(e, e)); f = np.array([-(1 + m), 1, 1]); f = f / np.sqrt(dot(f, f)); f = f - dot(e, f) * e; f /= np.sqrt(dot(f, f))
    d = min(al, g) / 2; th = al - d; r = 1 / np.sin(th); er, et = np.cos(d) * e + np.sin(d) * f, -np.sin(d) * e + np.cos(d) * f
    q, w = r * er, -np.cos(th) * er - np.sin(th) * et                 # positions and velocities ; the speed is 1
    a, b = q[1] - q[0], q[2] - q[1]; E = dot(w, w) / 2 - G * (m / a + m / b + 1 / (a + b))
    return m, N, E, np.array([np.sqrt(a), np.sqrt(b), -2 * np.sqrt(a) * w[0], 2 * np.sqrt(b) * w[2], 0.0])

def field(m, G, E):
    A = 1 + 1 / m
    def f(s, y):                                                      # a = u^2, b = v^2 are the two distances ; dt = a b ds
        u, v, P, Q, t = y; a, b = u * u, v * v; S = (a + b) ** 2
        return [b * P * A / 4 - u * v * Q / (4 * m), a * Q * A / 4 - u * v * P / (4 * m),
                -(u * Q * Q * A / 4 - v * P * Q / (4 * m) - G * (2 * m * u + 2 * u * b * b / S) - 2 * E * u * b),
                -(v * P * P * A / 4 - u * P * Q / (4 * m) - G * (2 * m * v + 2 * v * a * a / S) - 2 * E * v * a), a * b]
    return f

def play(k, G=1e-5):
    m, N, E, y = start(k, G); M = 2 + m
    size = lambda y: (m * y[0] ** 4 + m * y[1] ** 4 + (y[0] ** 2 + y[1] ** 2) ** 2) / M           # the moment of inertia
    over = lambda s, y: y[0] * y[2] + y[1] * y[3] - 2 * np.sqrt(2 * E * size(y))                   # zero when dr/dt = sqrt(2E)
    over.terminal = True; far = lambda s, y: size(y) - 1e4 * size0; far.terminal = True; far.direction = 1
    size0 = size(y); f = field(m, G, E); one, two = (lambda s, y: y[0] * f(s, y)[0]), (lambda s, y: y[1] * f(s, y)[1])   # an encounter: a distance stops decreasing
    one.direction = two.direction = 1
    r = solve_ivp(f, (0, 1e12), y, method='DOP853', rtol=1e-11, atol=1e-13, events=[one, two, over, far], first_step=1e-6)
    near = lambda y, i: y[i] ** 2 < (y[0] ** 2 + y[1] ** 2) / 100                                  # next to the star, with the precision 1/100
    shocks = sorted([(s, 0) for s, z in zip(r.t_events[0], r.y_events[0]) if near(z, 0)] + [(s, 2) for s, z in zip(r.t_events[1], r.y_events[1]) if near(z, 1)])
    return m, N, sum(p[1] != q[1] for p, q in zip(shocks, shocks[1:])), len(shocks), r

if __name__ == '__main__':
    for k in ([int(x) for x in sys.argv[1:]] or [0, 1, 2]):
        m, N, n, shocks, _ = play(k, 1e-4 if k < 2 else 1e-5)
        print(f'light star {m:.8g}, one crossing costs 1/{10 ** k}: {n} crossings ({shocks} encounters) ; pi x {10 ** k} = {np.pi * 10 ** k:.4f}')
