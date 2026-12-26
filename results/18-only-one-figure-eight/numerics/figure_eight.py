"""The figure eight, seen without Coq (about one minute; needs numpy and scipy).
1. Integrates the motion from its two numbers p and q, and checks that it closes up.
2. Sweeps the whole map of starts: for each one, stops when the triangle stops growing, and looks at the conditions that an eight should satisfy there.
   They are met at one place only."""
import numpy as np
from scipy.integrate import solve_ivp
from scipy.optimize import fsolve

def newton(t, z):                      # z = x1 y1 x2 y2 x3 y3 and the velocities
    q, v = z[:6].reshape(3, 2), z[6:]
    a = np.zeros((3, 2))
    for i in range(3):
        for j in range(3):
            if i != j:
                d = q[j] - q[i]
                a[i] += d / (d @ d) ** 1.5
    return np.concatenate([v, a.ravel()])

def start(p, q):                       # bodies at -1, 1 and 0; the two outer ones have the same velocity (p, q)
    return np.array([-1, 0, 1, 0, 0, 0, p, q, p, q, -2 * p, -2 * q], float)

cross = lambda a, b: a[0] * b[1] - a[1] * b[0]
def growth(t, z):                      # derivative of twice the area of the triangle
    q, v = z[:6].reshape(3, 2), z[6:].reshape(3, 2)
    return cross(v[1] - v[0], q[2] - q[0]) + cross(q[1] - q[0], v[2] - v[0])
growth.terminal = True

def end(p, q):                         # when the triangle stops growing: the time, then three conditions for each body to be the apex of an eight:
    growth.direction = -np.sign(growth(0, start(p, q)))
    s = solve_ivp(newton, (0, 3), start(p, q), events=growth, rtol=1e-9, atol=1e-10, method='DOP853')
    z = s.y_events[0][0]
    x, v = z[:6].reshape(3, 2), z[6:].reshape(3, 2)
    side = lambda i, j: (x[i] - x[j]) @ (x[i] - x[j])
    inertia = np.sum(x * v)            # the moment of inertia is not changing; the two sides are equal; the base is not changing
    return s.t_events[0][0], [(inertia, side(k, i) - side(k, j), (x[i] - x[j]) @ (v[i] - v[j])) for k, i, j in ((0, 1, 2), (1, 0, 2), (2, 0, 1))]

if __name__ == '__main__':
    p, q = fsolve(lambda u: end(*u)[1][1][:2], [.35, .53], xtol=1e-12)
    T = end(p, q)[0]
    s = solve_ivp(newton, (0, 12 * T), start(p, q), rtol=1e-12, atol=1e-13, method='DOP853')
    print(f'the eight: p = {p:.8f}, q = {q:.8f}, period = {12*T:.7f}')
    print(f'after one period, distance to the start: {np.abs(s.y[:, -1] - start(p, q)).max():.1e}')
    # the map: p from 0 to 0.91, q from 0.03 to 0.91, negative energy
    n = 60
    P, Q = np.linspace(0, .905, n), np.linspace(.03, .905, n)
    F = np.full((n, n, 3, 3), np.nan)
    for i, a in enumerate(P):
        for j, b in enumerate(Q):
            if 3 * (a * a + b * b) < 2.5:
                F[i, j] = end(a, b)[1]
    for k in range(3):
        found = []
        for i in range(n - 1):
            for j in range(n - 1):
                c = F[i:i + 2, j:j + 2, k].reshape(4, 3)
                if not np.isnan(c).any() and all(c[:, m].min() < 0 < c[:, m].max() for m in range(3)):
                    found.append((round(float(P[i]), 3), round(float(Q[j]), 3)))
        print(f'body {k + 1} as the apex, squares of the grid where the three conditions change sign:', found or 'none')
