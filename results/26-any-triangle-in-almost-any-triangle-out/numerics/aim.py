#!/usr/bin/env python3
"""Any triangle in, almost any triangle out, with ordinary floating point numbers. This is a check and an illustration, not a proof: the proof in ../coq
does not use these numbers.

Three equal stars in a plane. Units: G = 1, and the sum of the squares of the final speeds is 1. A triangle is given by the velocities of its three corners,
written as complex numbers, with sum 0 and sum of squares 1. For each example (triangle of arrival A, triangle of departure B), the program
  1. looks for a triangle U "in the middle", as in the proof: a star j arrives with its velocity in A and keeps it during the first encounter, a star i leaves with
     its velocity in B and keeps it during the second encounter. There are at most twelve choices, and the program takes the most comfortable one;
  2. starts from the three stars between the two encounters, and corrects this start until the motion, followed with Newton's equations towards the past and
     towards the future, draws exactly A at one end and B, turned by some angle, at the other end.
Needs numpy and scipy. Usage: python3 aim.py            from an equilateral triangle to a straight line, then five pairs of triangles taken at random (one minute)
                               python3 aim.py 12        twelve pairs taken at random"""
import sys
import numpy as np
from scipy.integrate import solve_ivp
from scipy.optimize import fsolve

def random_triangle(rng):
    v = rng.normal(size=3) + 1j * rng.normal(size=3)
    v -= v.mean()
    return v / np.sqrt((abs(v) ** 2).sum())

def comfort(start, speed):                             # how close to the origin a point comes when it starts at `start` and moves straight ahead, compared with its first distance
    s = max(0.0, -(start * speed.conjugate()).real / abs(speed) ** 2)
    return abs(start + s * speed) / abs(start)

def middles(A, B):                                     # the triangles U between the two encounters: U_j = A_j, |U_i| = |B_i|, sum 0, sum of the squares 1
    found = []
    for j in range(3):
        for i in range(3):
            if i == j: continue
            k = 3 - i - j; a, b = abs(A[j]), abs(B[i])
            if b < 1e-9 or abs(1 - 2 * a * a - 2 * b * b) >= 2 * a * b: continue
            c = (1 - 2 * a * a - 2 * b * b) / (2 * a * b)
            for side in (1, -1):
                U = np.zeros(3, complex); U[j] = A[j]; U[i] = b * A[j] / a * (c + 1j * side * np.sqrt(1 - c * c)); U[k] = -U[i] - U[j]
                C = B * U[i] / B[i]                    # the triangle of departure, turned so that the star i keeps its velocity
                t1, t2 = abs(np.angle((U[i] - U[k]) / (A[i] - A[k]))), abs(np.angle((C[j] - C[k]) / (U[j] - U[k])))
                after = min(comfort(2 * (U[i] - U[k]), U[i] - C[j]), comfort(2 * (U[i] - U[k]), U[i] - C[k]))
                before = min(comfort(-2 * (U[j] - U[k]), A[i] - A[j]), comfort(-2 * (U[j] - U[k]), A[k] - A[j]))
                found.append((min(np.sqrt(1 - c * c), t1, np.pi - t1, t2, np.pi - t2, after, before), i, j, k, U, C))
    return sorted(found, key=lambda x: -x[0])

def pull(q, eps):
    a = np.zeros(3, complex)
    for i in range(3):
        for j in range(3):
            if i != j: a[i] += eps * (q[j] - q[i]) / abs(q[j] - q[i]) ** 3
    return a

def follow(q, v, eps, T=1e5, path=None):               # final velocities ; with `path`, the positions at these times
    f = lambda t, y: np.concatenate([y[6:], (lambda a: np.concatenate([a.real, a.imag]))(pull(y[:3] + 1j * y[3:6], eps))])
    s = solve_ivp(f, (0, T if path is None else path[-1]), np.concatenate([q.real, q.imag, v.real, v.imag]), t_eval=path, method='DOP853', rtol=1e-12, atol=1e-14)
    if path is not None: return s.y[:3] + 1j * s.y[3:6]
    y = s.y[:, -1]; q, v = y[:3] + 1j * y[3:6], y[6:9] + 1j * y[9:]
    return v + T * pull(q, eps)                        # what the attraction still adds after the time T, when the stars go straight ahead

def aim(A, B, eps=1e-3, choice=0):                     # eps: size of the attraction when the triangle of the motion has a size of about 1 (a change of units brings it back to 1)
    _, i, j, k, U, C = middles(A, B)[choice]
    def start(x):                                      # x[0] and x[1] change the triangle in the middle, x[2] and x[3] say by how much the stars miss each other
        a, b = abs(A[j]) * (1 + x[0]), abs(B[i]) * (1 + x[1]); c = (1 - 2 * a * a - 2 * b * b) / (2 * a * b)
        side = np.sign((U[i] / U[j]).imag); u = np.zeros(3, complex); u[j] = A[j] * (1 + x[0]); u[i] = b * u[j] / a * (c + 1j * side * np.sqrt(1 - c * c)); u[k] = -u[i] - u[j]
        q = np.zeros(3, complex); q[i] = (u[i] - u[k]) * (1 + 1j * eps * x[2]); q[j] = -(u[j] - u[k]) * (1 - 1j * eps * x[3]); q -= q.sum() / 3
        return q, u
    shape = lambda v, s, r, t: (abs(v[s]) ** 2 / (abs(v) ** 2).sum(), np.angle((v[r] - v[t]) / v[s]))
    a0, b0 = shape(A, j, i, k), shape(B, i, j, k)
    def miss(x):
        q, u = start(x); a, b = shape(-follow(q, -u, eps), j, i, k), shape(follow(q, u, eps), i, j, k); turn = lambda z: np.angle(np.exp(1j * z))
        return [a[0] - a0[0], b[0] - b0[0], turn(a[1] - a0[1]), turn(b[1] - b0[1])]
    l = lambda turn, speed: 2 / np.tan(turn / 2) / abs(speed) ** 3   # the bend of a two-body encounter
    x0 = [0, 0, l(np.angle((A[i] - A[k]) / (U[i] - U[k])), U[i] - U[k]), -l(np.angle((C[j] - C[k]) / (U[j] - U[k])), U[j] - U[k])]
    x, info, ok, _ = fsolve(miss, x0, full_output=True, epsfcn=1e-9)
    q, u = start(x); past, future = -follow(q, -u, eps), follow(q, u, eps)
    e = np.sqrt((abs(past) ** 2).sum()); r = past[j] / A[j]; r /= abs(r)
    s = future[i] / B[i]; s /= abs(s)
    error = max(abs(past / e / r - A).max(), abs(future / e / s - B).max())
    return q, u, (i, j, k), error, np.angle(s / r)

if __name__ == '__main__':
    w = np.exp(2j * np.pi / 3)
    examples = [('from an equilateral triangle to a straight line', np.array([1, w, w * w]) / np.sqrt(3), np.array([1, 0, -1]) / np.sqrt(2) + 0j)]
    rng, n = np.random.default_rng(2026), 5
    if len(sys.argv) > 1: examples, n = [], int(sys.argv[1])
    examples += [(f'random pair number {t + 1}', random_triangle(rng), random_triangle(rng)) for t in range(n)]
    for name, A, B in examples:
        q, u, (i, j, k), error, turn = aim(A, B)
        print(f'{name}: first the stars {i} and {k} graze each other, then the stars {j} and {k}. Largest error on the six final velocities: {error:.1e}. The triangle of departure is turned by {np.degrees(turn):.1f} degrees')
