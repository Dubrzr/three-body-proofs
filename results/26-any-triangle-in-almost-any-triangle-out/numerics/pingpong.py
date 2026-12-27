#!/usr/bin/env python3
"""Any triangle in, almost any triangle out, for ANY three masses, with ordinary floating point numbers. This is a check and an illustration, not a proof: the proof in ../coq
does not use these numbers.

When a star is much lighter than the two others, two encounters are not always enough. The light star then plays ping-pong between the two others: it grazes one, then the other, then
the first one again, as many times as needed. For two triangles A and B, given by the velocities of their three corners (complex numbers, sum of the m v = 0, sum of the m |v|^2 = 1), the program
  1. finds how many encounters are needed, and which star the light star meets first, with the rule of the proof: on the sphere of shapes, let D be the distance between the two points where
     the light star touches the others, r the distance from A to the point of the first encounter, s the distance from B to the point of the last one. A chain of n + 1 encounters exists as soon as
     |r - s| < n D < 2 pi - r - s (and r + s > D if n = 1);
  2. computes this chain, first as if the stars went straight ahead between the encounters, then exactly, with Newton's equations: all the pieces of the motion are corrected together
     until they fit, and until the motion draws exactly A at one end, and B, turned by some angle, at the other end.
Needs numpy and scipy. Usage: python3 pingpong.py                  five pairs of triangles taken at random, for the masses 1, 0.1 and 1
                               python3 pingpong.py 8 1 0.03 0.6    eight pairs, for the masses 1, 0.03 and 0.6"""
import sys
import numpy as np
from scipy.integrate import solve_ivp

def random_triangle(rng, m):
    v = (rng.normal(size=3) + 1j * rng.normal(size=3)) / np.sqrt(m)
    v -= (m * v).sum() / m.sum()
    return v / np.sqrt((m * abs(v) ** 2).sum())

def light(m):                                          # the star which touches the two others at the points that are the closest, on the sphere of shapes
    return max(range(3), key=lambda j: m[(j + 1) % 3] * m[(j + 2) % 3] - m[j] * m.sum())

def distance(m, i, j, v):                              # on the sphere of shapes, the distance from v to the point where the stars i and j touch
    return 2 * np.arcsin(np.sqrt(min(1, m[i] * m[j] / (m[i] + m[j]) * abs(v[i] - v[j]) ** 2)))

def half_step(m, i, c, k):                             # sin(D / 2)
    return np.sqrt(m[c] * m.sum() / ((m[c] + m[i]) * (m[c] + m[k])))

def chains(m, A, B, most=60):                          # all the chains in which the light star meets the two others in turn: first partner, light star, second partner, number n of steps, margin
    c = light(m); others = [k for k in range(3) if k != c]; D = 2 * np.arcsin(half_step(m, others[0], c, others[1])); found = []
    for i, k in (others, others[::-1]):
        r = distance(m, i, c, A)
        for n in range(1, most):
            s = distance(m, i if n % 2 == 0 else k, c, B)
            margin = min(n * D - abs(r - s), 2 * np.pi - r - s - n * D)
            if n == 1: margin = min(margin, r + s - D)
            if margin > 0: found.append((i, c, k, n, margin))
    return sorted(found, key=lambda x: -x[4])

def straight(m, A, B, i, c, k, n):
    """The chain, as if the stars went straight ahead: the times of the encounters, and in the middle of each piece between two encounters the time and (a, b, w, u),
    where a and w are the relative position and velocity of the star i with respect to the light star c, b and u those of the star k."""
    mu = m[i] / (m[i] + m[c]); y = A[i] - A[c]; g = A[k] - A[c] - mu * y      # g does not change during the first encounter
    sd = half_step(m, i, c, k); last = i if n % 2 == 0 else k
    size = lambda p, z: np.sqrt(m[p] * m[c] / (m[p] + m[c])) * abs(z) / sd    # normalized lengths
    p, q = size(i, y), size(last, B[last] - B[c])
    if n == 1: length = q
    else:                                              # all along the chain, the normalized lengths are sin(x + j angle) / sin(angle)
        f = lambda x: 2 * np.arctan(np.sin(x) / p / (1 + np.sqrt(max(0, 1 - (np.sin(x) / p) ** 2))))
        lo, hi = np.arcsin(p * sd), np.pi - np.arcsin(p * sd)
        for _ in range(200):
            x = (lo + hi) / 2
            if np.sin(min(x + n * f(x), np.pi)) * p > q * np.sin(x): lo = x
            else: hi = x
        length = np.sin(x + f(x)) / np.sin(f(x))
    P = length * sd / np.sqrt(m[k] * m[c] / (m[k] + m[c]))                     # the relative speed at the second encounter
    t = (P * P - abs(g) ** 2 - mu ** 2 * abs(y) ** 2) / (2 * mu); w = (t + 1j * np.sqrt(max(0, abs(g * y) ** 2 - t * t))) / g.conjugate()
    u, a, now, times, pieces, partners = g + mu * w, 0j, -1.0, [-1.0], [], [i, k]; b = -2 * u
    for step in range(n):                              # here a, w belong to the pair which has just met, b, u to the pair which will meet next
        wait = -(b / u).real; half = (a + w * wait / 2, b + u * wait / 2, w, u); pieces.append((now + wait / 2, *(half if step % 2 == 0 else (half[1], half[0], u, w))))
        now += wait; times.append(now); a, b = a + w * wait, 0j
        z = u - 2 * ((u * w.conjugate()).real / abs(w) ** 2) * w; nu = m[partners[1]] / (m[partners[1]] + m[c])   # the image in a mirror: the light star comes back to the first partner
        a, b, w, u, partners = b, a, z, w - nu * u + nu * z, partners[::-1]
    return times, pieces

def pull(z, m, eps):                                   # Newton's equations for the relative positions a, b ; m = masses of the stars i, c, k
    a, b, w, u = z; d = a - b; fa, fb, fd = a / abs(a) ** 3, b / abs(b) ** 3, d / abs(d) ** 3
    return np.array([w, u, -eps * ((m[0] + m[1]) * fa + m[2] * (fd + fb)), -eps * ((m[1] + m[2]) * fb + m[0] * (fa - fd))])

def flow(z, m, eps, T, path=None):
    f = lambda t, y: (lambda d: np.concatenate([d.real, d.imag]))(pull(y[:4] + 1j * y[4:], m, eps)); z = np.asarray(z)
    s = solve_ivp(f, (0, T), np.concatenate([z.real, z.imag]), t_eval=path, method='DOP853', rtol=1e-11, atol=1e-13)
    return s.y[:4] + 1j * s.y[4:] if path is not None else s.y[:4, -1] + 1j * s.y[4:, -1]

def limit(z, m, eps, side, T=3e4):                     # the final relative velocities, with what the attraction still adds after the time T
    z = flow(z * np.array([1, 1, side, side]), m, eps, T); d = pull(z, m, eps)
    return side * (z[2] + T * d[2]), side * (z[3] + T * d[3])

def aim(m, A, B, chain, eps=3e-3, rounds=40, verbose=False):   # eps: size of the attraction when the first piece of the motion has a size of about 1
    i, c, k, n, _ = chain; M = np.array([m[i], m[c], m[k]]); times, pieces = straight(m, A, B, i, c, k, n)
    x, at = np.array([p[1:] for p in pieces]), [p[0] for p in pieces]; own = lambda s: M[s] / (M[s] + M[1])
    l = 0 if n % 2 == 0 else 2; f = 2 - l; T = {0: B[i] - B[c], 2: B[k] - B[c]}; V = {0: x[-1][2], 2: x[-1][3]}   # l: the partner of the last encounter, f: the star which is then far away
    turn = (V[f] - own(l) * V[l]) / (T[f] - own(l) * T[l]); turn /= abs(turn)
    speeds = [(A[i] - A[c], A[k] - A[c])] + [(p[2], p[3]) for p in x] + [(T[0] * turn, T[2] * turn)]
    for e in range(n + 1):                             # by how much the two stars miss each other, for the right deflection
        p = e % 2; before, after = speeds[e][p], speeds[e + 1][p]; spin = (M[1] + M[2 * p]) / np.tan(np.angle(after / before) / 2) / abs(before)
        if e > 0: x[e - 1][p] -= 1j * before * eps * spin / abs(before) ** 2
        if e < n: x[e][p] -= 1j * after * eps * spin / abs(after) ** 2
    def shape(w, u, l):                                # seen from the pair of the star l: the ratio of the two speeds, and the angle
        far, near = (u - own(0) * w, w) if l == 0 else (w - own(2) * u, u); return np.log(near / far)
    a0, b0 = shape(*speeds[0], 0), shape(*speeds[-1], l); turned = lambda z: z.real + 1j * np.angle(np.exp(1j * z.imag))
    real = lambda z: np.atleast_1d(z).view(float)
    def parts(q, z):                                   # what depends on the piece number q only: where it goes, and the two ends of the motion
        return (real(flow(z, M, eps, at[q + 1] - at[q])) if q < n - 1 else None, real(turned(shape(*limit(z, M, eps, -1), 0) - a0)) if q == 0 else None, real(turned(shape(*limit(z, M, eps, 1), l) - b0)) if q == n - 1 else None)
    def miss(y, p=None):
        z = y.view(complex).reshape(n, 4); p = p or [parts(q, z[q]) for q in range(n)]; return np.concatenate([p[q][0] - real(z[q + 1]) for q in range(n - 1)] + [p[0][1], p[-1][2]]), p
    y = x.view(float).ravel().copy(); e, p = miss(y)
    for _ in range(rounds):
        J = np.zeros((len(e), len(y)))
        for q in range(n):
            for s in range(8): z = y.copy(); z[8 * q + s] += 1e-8; J[:, 8 * q + s] = (miss(z, p[:q] + [parts(q, z.view(complex).reshape(n, 4)[q])] + p[q + 1:])[0] - e) / 1e-8
        d = np.linalg.lstsq(J, e, rcond=1e-13)[0]; step = 1.0
        while step > 1e-3:
            z = y - step * d; g, pz = miss(z)
            if abs(g).max() < abs(e).max() * (1 - step / 4): break
            step /= 2
        else: break
        y, e, p = z, g, pz
        if verbose: print(step, abs(e).max())
        if abs(e).max() < 1e-9: break
    return dict(eps=eps, start=y.view(complex).reshape(n, 4), at=at, times=times, order=(i, c, k), masses=M, error=abs(e).max())

if __name__ == '__main__':
    rng, count, m = np.random.default_rng(2026), 5, np.array([1, .1, 1])
    if len(sys.argv) > 1: count = int(sys.argv[1])
    if len(sys.argv) > 4: m = np.array([float(x) for x in sys.argv[2:5]])
    for t in range(count):
        A, B = random_triangle(rng, m), random_triangle(rng, m); found = chains(m, A, B)
        if not found: print(f'pair {t + 1}: no chain of this kind'); continue
        i, c, k, n, _ = found[0]; r = aim(m, A, B, found[0])
        print(f'pair {t + 1}: the star {c} grazes the stars {" ".join(str(i if e % 2 == 0 else k) for e in range(n + 1))}, one after the other ({n + 1} encounters). Largest error, all conditions together: {r["error"]:.1e}')
