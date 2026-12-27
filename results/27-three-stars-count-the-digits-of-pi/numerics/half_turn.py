#!/usr/bin/env python3
"""Half a turn: during a meeting, the shape of a group of stars turns by less than 180 degrees in all. This is a check with ordinary floating point numbers, not a proof: the proof is in ../coq.

All the positions, weighted by the square roots of the masses, make one vector q in a space of dimension 3N. Let r = |q| be the size of the group, h its energy (positive), V = sqrt(2h).
The meeting is the time when |dr/dt| < V. During the meeting, the direction q/r of the vector draws a curve on a sphere; the program measures the length of this curve, for motions taken at random.

Usage: python3 half_turn.py              60 motions of three stars in space, with Newton's law
       python3 half_turn.py 40 5         40 motions of five stars
       python3 half_turn.py 40 3 1.5     the same with a potential which decreases like 1/d^1.5 instead of 1/d: here the length can be more than 180 degrees.
                                         Newton's exponent 1 is exactly the border: up to it the rule is always true, beyond it it is false when the attraction is weak.
Needs numpy and scipy."""
import sys
import numpy as np
from scipy.integrate import solve_ivp

def meeting(m, x, v, a=1.0):
    """The length of the curve drawn on the sphere during the meeting, for the potential sum of m_i m_k / d^a ; None if the energy is not positive."""
    N = len(m); pairs = [(i, k) for i in range(N) for k in range(i)]
    U = lambda x: sum(m[i] * m[k] / np.linalg.norm(x[i] - x[k]) ** a for i, k in pairs)
    h = (m[:, None] * v ** 2).sum() / 2 - U(x)
    if h <= 0: return None
    V = np.sqrt(2 * h)
    def field(t, y):
        x, v = y[:3 * N].reshape(N, 3), y[3 * N:6 * N].reshape(N, 3); f = np.zeros((N, 3))
        for i, k in pairs:
            d = x[k] - x[i]; s = a * d / np.linalg.norm(d) ** (a + 2); f[i] += m[k] * s; f[k] -= m[i] * s
        size, swell, speed = (m[:, None] * x * x).sum(), (m[:, None] * x * v).sum(), (m[:, None] * v * v).sum()
        return np.concatenate([v.ravel(), f.ravel(), [np.sqrt(max(0, speed * size - swell ** 2)) / size]])
    def end(t, y):                                                    # zero when dr/dt = V
        x, v = y[:3 * N].reshape(N, 3), y[3 * N:6 * N].reshape(N, 3)
        return (m[:, None] * x * v).sum() - V * np.sqrt((m[:, None] * x * x).sum())
    end.terminal = True; length = 0
    for side in (1, -1):                                              # the future, then the past
        y = np.concatenate([x.ravel(), side * v.ravel(), [0]])
        if end(0, y) >= 0: return None                                # not during the meeting
        length += solve_ivp(field, (0, 1e9), y, method='DOP853', rtol=1e-10, atol=1e-12, events=end).y[-1, -1]
    return length

if __name__ == '__main__':
    count = int(sys.argv[1]) if len(sys.argv) > 1 else 60; N = int(sys.argv[2]) if len(sys.argv) > 2 else 3; a = float(sys.argv[3]) if len(sys.argv) > 3 else 1.0
    rng = np.random.default_rng(3); found = []
    while len(found) < count:
        m = np.exp(rng.normal(size=N)); x = rng.normal(size=(N, 3)); v = np.exp(1.2 * rng.normal()) * rng.normal(size=(N, 3))
        x -= (m[:, None] * x).sum(0) / m.sum(); v -= (m[:, None] * v).sum(0) / m.sum()
        L = meeting(m, x, v, a)
        if L is not None: found.append(np.degrees(L))
    print(f'{count} motions of {N} stars, potential 1/d^{a:g}: total turn of the shape during the meeting, in degrees: smallest {min(found):.3f}, average {np.mean(found):.3f}, largest {max(found):.3f}. Above 180: {sum(f > 180 + 1e-6 for f in found)}')
