#!/usr/bin/env python3
"""The visitor that leaves no trace, with ordinary floating point numbers. This is a check and an illustration, not a proof: the proof in ../coq
does not use these numbers.

Units: G = 1, the two bodies of the pair have the mass 1, and their circle has the radius 1. The energy of this circular pair alone is -1/4.
For three values of the total energy -h, the program
  1. sends the visitor from far below towards the circular pair, and looks for its critical mass: a lighter visitor leaves for ever, a heavier one is stopped;
  2. finds the first masses, above the critical one, for which the pair neither opens nor closes at the instant when the visitor stops;
  3. checks one of these motions with Newton's equations for three bodies in space, starting from the instant of the stop, towards the future AND
     towards the past, and prints how far the pair finally is from a circular motion.
Needs numpy and scipy. Usage: python3 visitor.py      (about a minute)"""
import numpy as np
from scipy.integrate import solve_ivp

FAR = 400.0                                            # the visitor starts at this depth, where the pair is taken circular

def reduced(t, y, mu):                                 # r = distance of the pair to the axis, z = height of the visitor above the pair
    r, p, z, w = y
    k3 = (r * r + z * z) ** -1.5
    return p, 0.25 / r**3 - 0.25 / r**2 - mu * r * k3, w, -(2 + mu) * z * k3

def stop(t, y, mu): return y[3]                        # the visitor stops
stop.terminal, stop.direction = True, -1
def gone(t, y, mu): return y[2] - 3 * FAR              # the visitor is far above the pair
gone.terminal = True

def arrival(mu, h):                                    # does the visitor escape? and the state at the instant of the stop, if it stops before going very far
    v = np.sqrt((0.25 - h) * (2 + mu) / mu)            # speed of the visitor (relative to the pair) at infinity, given by the energy
    y = [1 - 4 * mu / FAR**3, -12 * mu * v / FAR**4, -FAR, np.sqrt(v * v + 2 * (2 + mu) / FAR)]
    s = solve_ivp(reduced, (0, 1e7), y, method='DOP853', rtol=1e-11, atol=1e-13, args=(mu,), events=(stop, gone))
    if len(s.t_events[0]): return False, s.y_events[0][0]
    r, p, z, w = s.y[:, -1]
    return w * w / 2 > (2 + mu) / z, None              # is there enough speed to leave for ever?

def critical(h):
    lo, hi = 0.02, 2.0                                 # escape, stop
    while hi - lo > 1e-4:
        mid = (lo + hi) / 2
        if arrival(mid, h)[0]: lo = mid
        else: hi = mid
    return hi

def masses(h, mu0, count):                             # zeros of the radial speed of the pair at the stop, from the heaviest to the lightest
    out, grid = [], mu0 + (2 - mu0) * np.linspace(1, 0, 90)[:-1] ** 2.5
    b, q = None, None
    for mu in grid:
        s = arrival(mu, h)[1]
        if s is None: break
        if q is not None and q * s[1] < 0:
            lo, hi, ql = mu, b, s[1]
            for _ in range(44):
                mid = (lo + hi) / 2
                pm = arrival(mid, h)[1][1]
                if pm * ql > 0: lo = mid
                else: hi = mid
            out.append((lo + hi) / 2)
            if len(out) == count: break
        b, q = mu, s[1]
    return out

def newton(t, y, m):                                   # three bodies in space
    x, a = y[:9].reshape(3, 3), np.zeros((3, 3))
    for i, j in ((0, 1), (0, 2), (1, 2)):
        d = x[j] - x[i]
        f = d / np.dot(d, d) ** 1.5
        a[i] += m[j] * f
        a[j] -= m[i] * f
    return np.concatenate([y[9:], a.ravel()])

def energy(y, m):
    x, v = y[:9].reshape(3, 3), y[9:].reshape(3, 3)
    return sum(m[i] * v[i] @ v[i] for i in range(3)) / 2 - sum(m[i] * m[j] / np.linalg.norm(x[i] - x[j]) for i, j in ((0, 1), (0, 2), (1, 2)))

for h in (0.075, 0.125, 0.2):
    mu0 = critical(h)
    found = masses(h, mu0, 3)
    print(f"energy -{h}   critical mass about {mu0:.3f}   masses found: " + "  ".join(f"{m:.6f}" for m in found))
    mu = found[0]
    r, p, z, w = arrival(mu, h)[1]
    m, c = np.array([1, 1, mu]), z / (2 + mu)
    x = np.array([[r, 0, -mu * c], [-r, 0, -mu * c], [0, 0, 2 * c]])
    v = np.array([[0, 0.5 / r, 0], [0, -0.5 / r, 0], [0, 0, 0]])
    y0 = np.concatenate([x.ravel(), v.ravel()])
    print(f"   mass {mu:.6f}: the visitor stops at the height {z:.4f} above the pair, which is then on a radius {r:.4f}; energy {energy(y0, m):+.9f}")
    for name, sign in (("future", 1), ("past", -1)):
        s = solve_ivp(newton, (0, sign * 2500), y0, method='DOP853', rtol=1e-12, atol=1e-14, args=(m,), dense_output=True)
        times = np.linspace(2300, 2500, 4001) * sign
        Y = s.sol(times)
        radius = np.hypot(Y[0], Y[1])
        turn = np.unwrap(np.arctan2(Y[1], Y[0]))
        print(f"   {name:6}: at the time {sign * 2500:+d} the visitor is at the height {Y[8, -1] - Y[2, -1]:.1f}; the radius of the pair stays between "
              f"{radius.min():.6f} and {radius.max():.6f}, its angular speed is {(turn[-1] - turn[0]) / (times[-1] - times[0]):.6f} (circle: 1 and 0.5)")
