#!/usr/bin/env python3
"""The Pythagorean three-body problem, by an ordinary computation (no error bounds, no Coq).

Masses 3, 4, 5 released from rest at the corners of the 3-4-5 right triangle. Taylor series of order 40,
integers with 220 bits after the point, a step which follows the closest pair. Needs only Python 3.
Prints the close encounters, then the state at the time 62.03 used by the proof, and some checks.
"""
import math, sys, time

BITS, N = 220, 40
ONE = 1 << BITS
M = (3, 4, 5)
PAIRS = ((0, 1), (0, 2), (1, 2))
END = 62.026428293

def fixed(v): return int(v * (1 << 60)) << (BITS - 60)
def real(z): return z / ONE

def product(a, b, n):
    """coefficient n of the product of two series"""
    return sum(map(int.__mul__, a[:n + 1], b[n::-1])) >> BITS

def series(q, v, h):
    """Taylor coefficients of the positions, the time being measured in steps h"""
    X = [[c] for c in q]; V = [[c] for c in v]
    D = [[[X[2*j + c][0] - X[2*i + c][0]] for c in (0, 1)] for i, j in PAIRS]
    S = []; G = []                                   # squared distances, and their powers -3/2
    for d in D:
        s = (d[0][0]**2 + d[1][0]**2) >> BITS
        S.append([s]); r = math.isqrt(s << BITS)
        G.append([(ONE << (2*BITS)) // (r * s)])
    for n in range(N):
        A = [0] * 6
        for k, (i, j) in enumerate(PAIRS):
            for c in (0, 1):
                f = product(D[k][c], G[k], n)
                A[2*i + c] += M[j] * f; A[2*j + c] -= M[i] * f
        for c in range(6):
            X[c].append(h * V[c][n] // ((n + 1) << BITS)); V[c].append(h * A[c] // ((n + 1) << BITS))
        for k, (i, j) in enumerate(PAIRS):
            for c in (0, 1): D[k][c].append(X[2*j + c][n + 1] - X[2*i + c][n + 1])
            S[k].append(product(D[k][0], D[k][0], n + 1) + product(D[k][1], D[k][1], n + 1))
            m = n + 1                                # S G' = -3/2 S' G
            t = sum((-3*l - 2*(m - l)) * S[k][l] * G[k][m - l] for l in range(1, m + 1))
            G[k].append(t // (2 * m * S[k][0]))
    return X, V

def value(p, s):
    r = 0
    for c in reversed(p): r = ((r * s) >> BITS) + c
    return r

def energy(q, v):
    q = [real(c) for c in q]; v = [real(c) for c in v]
    e = sum(M[i] * (v[2*i]**2 + v[2*i + 1]**2) / 2 for i in range(3))
    return e - sum(M[i]*M[j] / math.hypot(q[2*j] - q[2*i], q[2*j + 1] - q[2*i + 1]) for i, j in PAIRS)

def main():
    began = time.time()
    q = [c * ONE for c in (1, 3, -2, -1, 1, -1)]; v = [0] * 6
    t, steps, before = 0.0, 0, {}
    print("close encounters (distance below 0.1):")
    while t < END:
        r = [math.hypot(real(q[2*j] - q[2*i]), real(q[2*j + 1] - q[2*i + 1])) for i, j in PAIRS]
        for k in range(3):
            a, b = before.get(k, (9, 9))
            if b < a and b < r[k] and b < .1:
                print("  t = %9.6f   bodies %d and %d   distance %.6f" % (last, M[PAIRS[k][0]], M[PAIRS[k][1]], b))
            before[k] = (b, r[k])
        last = t
        h = min(.35 * x * math.sqrt(x / (M[i] + M[j])) for x, (i, j) in zip(r, PAIRS))
        h = min(h, END - t)
        if h < 1e-15: break
        H = fixed(h); X, V = series(q, v, H)
        # keep only the part of the step where the last terms are negligible
        big = max(abs(real(X[c][N])) for c in range(6)); lam = 1.0 if big == 0 else min(1.0, (1e-45 / big) ** (1 / N))
        s = fixed(lam)
        q = [value(p, s) for p in X]; v = [value(p, s) for p in V]
        t += h * lam; steps += 1
    Q = [real(c) for c in q]; W = [real(c) for c in v]
    away = [Q[c] - (4*Q[2 + c] + 5*Q[4 + c]) / 9 for c in (0, 1)]; speed = [W[c] - (4*W[2 + c] + 5*W[4 + c]) / 9 for c in (0, 1)]
    d = [Q[4 + c] - Q[2 + c] for c in (0, 1)]; e = [W[4 + c] - W[2 + c] for c in (0, 1)]
    print("\nat t = %.6f, after %d steps:" % (t, steps))
    print("  distance from the body 3 to the centre of mass of 4 and 5: %.6f, growing at the speed %.6f" % (math.hypot(*away), (away[0]*speed[0] + away[1]*speed[1]) / math.hypot(*away)))
    print("  distance between 4 and 5: %.6f; angular momentum of the pair: %.6f (never zero again: they cannot touch)" % (math.hypot(*d), d[0]*e[1] - d[1]*e[0]))
    print("  energy %.12f (exact value -769/60 = %.12f)" % (energy(q, v), -769/60))
    kinetic = sum(c*c for c in speed) / 2 - 12 / math.hypot(*away)
    print("  escape energy %.6f > 0: limit speed about %.3f" % (kinetic, math.sqrt(2 * kinetic)))
    print("done in %.0f s" % (time.time() - began))

if __name__ == "__main__":
    main()
