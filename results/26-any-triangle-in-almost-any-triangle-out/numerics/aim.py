#!/usr/bin/env python3
"""Any triangle in, almost any triangle out, with ordinary floating point numbers. This is a check and an illustration, not a proof: the proof in ../coq
does not use these numbers.

Three stars in a plane. Units: G = 1, and the sum of the m |v|^2 is 1 when the stars are far apart. A triangle is given by the velocities of its three corners,
written as complex numbers, with sum of the m v equal to 0. For each example (triangle of arrival A, triangle of departure B), the program
  1. looks for a triangle U "in the middle", as in the proof: a star j arrives with its velocity in A and keeps it during the first encounter, a star i leaves with
     its velocity in B and keeps it during the second encounter. There are at most twelve choices, and the program takes the most comfortable one;
  2. starts from the three stars between the two encounters, and corrects this start until the motion, followed with Newton's equations towards the past and
     towards the future, draws exactly A at one end and B, turned by some angle, at the other end.
Needs numpy and scipy. Usage: python3 aim.py                 from an equilateral triangle to a straight line, then five pairs of triangles taken at random, for three equal masses
                               python3 aim.py 8 1 0.7 0.5     eight pairs taken at random, for the masses 1, 0.7 and 0.5
The product of two masses must not be greater than the third one multiplied by the sum of the three; beyond this limit, some pairs of triangles need more than two encounters: see pingpong.py."""
import sys
import numpy as np
from scipy.integrate import solve_ivp
from scipy.optimize import fsolve

ONES = np.ones(3)

def random_triangle(rng, m=ONES):
    v = (rng.normal(size=3) + 1j * rng.normal(size=3)) / np.sqrt(m)
    v -= (m * v).sum() / m.sum()
    return v / np.sqrt((m * abs(v) ** 2).sum())

def comfort(start, speed):                             # how close to the origin a point comes when it starts at `start` and moves straight ahead, compared with its first distance
    s = max(0.0, -(start * speed.conjugate()).real / abs(speed) ** 2)
    return abs(start + s * speed) / abs(start)

def cosine(m, i, j, k, a, b):                          # the cosine of the angle between U_i and U_j when |U_j| = a, |U_i| = b, for the energy 1/2
    return (m[k] * (1 - m[i] * b * b - m[j] * a * a) - (m[i] * b) ** 2 - (m[j] * a) ** 2) / (2 * m[i] * m[j] * a * b)

def middles(A, B, m=ONES):                             # the triangles U between the two encounters: U_j = A_j, |U_i| = |B_i|, and the right energy
    found = []
    for j in range(3):
        for i in range(3):
            if i == j: continue
            k = 3 - i - j; a, b = abs(A[j]), abs(B[i])
            if min(a, b) < 1e-9: continue
            c = cosine(m, i, j, k, a, b)
            if abs(c) >= 1: continue
            for side in (1, -1):
                U = np.zeros(3, complex); U[j] = A[j]; U[i] = b * A[j] / a * (c + 1j * side * np.sqrt(1 - c * c)); U[k] = -(m[i] * U[i] + m[j] * U[j]) / m[k]
                C = B * U[i] / B[i]                    # the triangle of departure, turned so that the star i keeps its velocity
                t1, t2 = abs(np.angle((U[i] - U[k]) / (A[i] - A[k]))), abs(np.angle((C[j] - C[k]) / (U[j] - U[k])))
                after = min(comfort(2 * (U[i] - U[k]), U[i] - C[j]), comfort(2 * (U[i] - U[k]), U[i] - C[k]))
                before = min(comfort(-2 * (U[j] - U[k]), A[i] - A[j]), comfort(-2 * (U[j] - U[k]), A[k] - A[j]))
                found.append((min(np.sqrt(1 - c * c), t1, np.pi - t1, t2, np.pi - t2, after, before), i, j, k, U, C))
    return sorted(found, key=lambda x: -x[0])

def pull(q, eps, m=ONES):
    a = np.zeros(3, complex)
    for i in range(3):
        for j in range(3):
            if i != j: a[i] += eps * m[j] * (q[j] - q[i]) / abs(q[j] - q[i]) ** 3
    return a

def follow(q, v, eps, m=ONES, T=1e5, path=None):       # final velocities ; with `path`, the positions at these times
    f = lambda t, y: np.concatenate([y[6:], (lambda a: np.concatenate([a.real, a.imag]))(pull(y[:3] + 1j * y[3:6], eps, m))])
    s = solve_ivp(f, (0, T if path is None else path[-1]), np.concatenate([q.real, q.imag, v.real, v.imag]), t_eval=path, method='DOP853', rtol=1e-12, atol=1e-14)
    if path is not None: return s.y[:3] + 1j * s.y[3:6]
    y = s.y[:, -1]; q, v = y[:3] + 1j * y[3:6], y[6:9] + 1j * y[9:]
    return v + T * pull(q, eps, m)                     # what the attraction still adds after the time T, when the stars go straight ahead

def aim(A, B, eps=1e-3, m=ONES, choice=0):             # eps: size of the attraction when the triangle of the motion has a size of about 1 (a change of units brings it back to 1)
    _, i, j, k, U, C = middles(A, B, m)[choice]
    side = np.sign((U[i] / U[j]).imag)
    def start(x):                                      # x[0] and x[1] change the triangle in the middle, x[2] and x[3] say by how much the stars miss each other
        a, b = abs(A[j]) * (1 + x[0]), abs(B[i]) * (1 + x[1]); c = cosine(m, i, j, k, a, b)
        u = np.zeros(3, complex); u[j] = A[j] * (1 + x[0]); u[i] = b * u[j] / a * (c + 1j * side * np.sqrt(1 - c * c)); u[k] = -(m[i] * u[i] + m[j] * u[j]) / m[k]
        q = np.zeros(3, complex); q[i] = (u[i] - u[k]) * (1 + 1j * eps * x[2]); q[j] = -(u[j] - u[k]) * (1 - 1j * eps * x[3]); q -= (m * q).sum() / m.sum()
        return q, u
    shape = lambda v, s, r, t: (abs(v[s]) ** 2 / (m * abs(v) ** 2).sum(), np.angle((v[r] - v[t]) / v[s]))
    a0, b0 = shape(A, j, i, k), shape(B, i, j, k)
    def miss(x):
        q, u = start(x); a, b = shape(-follow(q, -u, eps, m), j, i, k), shape(follow(q, u, eps, m), i, j, k); turn = lambda z: np.angle(np.exp(1j * z))
        return [a[0] - a0[0], b[0] - b0[0], turn(a[1] - a0[1]), turn(b[1] - b0[1])]
    bend = lambda pair, turn, speed: pair / np.tan(turn / 2) / abs(speed) ** 3   # the bend of a two-body encounter
    x0 = [0, 0, bend(m[i] + m[k], np.angle((A[i] - A[k]) / (U[i] - U[k])), U[i] - U[k]), -bend(m[j] + m[k], np.angle((C[j] - C[k]) / (U[j] - U[k])), U[j] - U[k])]
    x, info, ok, _ = fsolve(miss, x0, full_output=True, epsfcn=1e-9)
    q, u = start(x); past, future = -follow(q, -u, eps, m), follow(q, u, eps, m)
    e = np.sqrt((m * abs(past) ** 2).sum()); r = past[j] / A[j]; r /= abs(r)
    s = future[i] / B[i]; s /= abs(s)
    error = max(abs(past / e / r - A).max(), abs(future / e / s - B).max())
    return q, u, (i, j, k), error, np.angle(s / r)

if __name__ == '__main__':
    w = np.exp(2j * np.pi / 3)
    examples = [('from an equilateral triangle to a straight line', np.array([1, w, w * w]) / np.sqrt(3), np.array([1, 0, -1]) / np.sqrt(2) + 0j)]
    rng, n, m = np.random.default_rng(2026), 5, ONES
    if len(sys.argv) > 1: examples, n = [], int(sys.argv[1])
    if len(sys.argv) > 4: m = np.array([float(x) for x in sys.argv[2:5]])
    if any(m[(k + 1) % 3] * m[(k + 2) % 3] > m[k] * m.sum() for k in range(3)): print('Warning: these masses are not comparable, some pairs may have no triangle in the middle.')
    examples += [(f'random pair number {t + 1}', random_triangle(rng, m), random_triangle(rng, m)) for t in range(n)]
    for name, A, B in examples:
        if not middles(A, B, m): print(f'{name}: no triangle in the middle'); continue
        q, u, (i, j, k), error, turn = aim(A, B, 1e-3, m)
        print(f'{name}: first the stars {i} and {k} graze each other, then the stars {j} and {k}. Largest error on the six final velocities: {error:.1e}. The triangle of departure is turned by {np.degrees(turn):.1f} degrees')
