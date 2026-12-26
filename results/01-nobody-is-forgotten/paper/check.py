#!/usr/bin/env python3
"""Checks the computation in paper.pdf (three equal masses, zero angular momentum: no letter can be omitted).
Plain Python 3, no library.   python3 check.py

1. EXACT   integer polynomials in t1, t2, t3: B, N11, N11 N22 - N12^2 and det N have no negative coefficient once t1 = t2 + x.
2. NUMERIC the formula for dF/dt used in part 1 is compared with Newton's equations, in ordinary coordinates, at random states."""
import math, random, time

# ---------- polynomials in (t1, t2, t3): dictionaries {(i, j, k): integer} ----------
class Poly:
    def __init__(self, c): self.c = {m: a for m, a in c.items() if a}
    def __add__(self, o):
        o = poly(o); r = dict(self.c)
        for m, a in o.c.items(): r[m] = r.get(m, 0) + a
        return Poly(r)
    __radd__ = __add__
    def __neg__(self): return Poly({m: -a for m, a in self.c.items()})
    def __sub__(self, o): return self + (-poly(o))
    def __mul__(self, o):
        o = poly(o); r = {}
        for (i, j, k), a in self.c.items():
            for (l, m, n), b in o.c.items():
                e = (i + l, j + m, k + n); r[e] = r.get(e, 0) + a * b
        return Poly(r)
    __rmul__ = __mul__
    def __pow__(self, n): return self if n == 1 else self * self ** (n - 1)
    def d(self, v):  # partial derivative with respect to t_(v+1)
        return Poly({tuple(e - (w == v) for w, e in enumerate(m)): a * m[v] for m, a in self.c.items() if m[v]})
    def over_t3(self):  # exact division by t3
        assert all(m[2] for m in self.c); return Poly({(i, j, k - 1): a for (i, j, k), a in self.c.items()})
    def shifted(self):  # t1 = t2 + x ; the new variables are (x, t2, t3)
        r = {}
        for (i, j, k), a in self.c.items():
            for l in range(i + 1):
                e = (l, j + i - l, k); r[e] = r.get(e, 0) + a * math.comb(i, l)
        return Poly(r)
    def at(self, t): return sum(a * t[0] ** i * t[1] ** j * t[2] ** k for (i, j, k), a in self.c.items())
def poly(x): return x if isinstance(x, Poly) else Poly({(0, 0, 0): x})

t1, t2, t3 = Poly({(1, 0, 0): 1}), Poly({(0, 1, 0): 1}), Poly({(0, 0, 1): 1})
r12, r13, r23, s = t1 + t2, t1 + t3, t2 + t3, t1 + t2 + t3
I = range(3)

# kinetic energy K = P^T M P / (2 D), potential U = V / D
def square(c, a): return [[c * (a[i] * a[j]) for j in I] for i in I]
terms = [square(r23 * t2 * t3, (0, 1, -1)), square(r23 * s * t1, (1, 0, 0)), square(r13 * t1 * t3, (1, 0, -1)),
         square(r13 * s * t2, (0, 1, 0)), square(r12 * t1 * t2, (1, -1, 0)), square(r12 * s * t3, (0, 0, 1))]
M = [[sum((A[i][j] for A in terms), poly(0)) for j in I] for i in I]
D, V = r12 * r13 * r23, r12 * r13 + r12 * r23 + r13 * r23

# the function F = sqrt(s/t3) (n1 P1 + n2 P2 + n3 P3) / s^3
n = [-(t1 * (12 * t2 * s + 20 * t1 * t2 + 9 * t1 ** 2)), -(t2 * (12 * t1 * s + 20 * t1 * t2 + 9 * t2 ** 2)),
     s * (6 * s ** 2 - 3 * r12 * s + 18 * t1 * t2 + 2 * (t1 ** 2 + t2 ** 2))]

# -dF/dt = sqrt(s/t3) (P^T Q P + 4 s B) / (4 s^4 D^2)
B = n[0] * r23 ** 2 * (r12 ** 2 + r13 ** 2) + n[1] * r13 ** 2 * (r12 ** 2 + r23 ** 2) + n[2] * r12 ** 2 * (r13 ** 2 + r23 ** 2)
E = [[s * n[i].d(j) - 3 * n[i] for j in I] for i in I]
EM = [[sum((E[i][j] * M[j][k] for j in I), poly(0)) for k in I] for i in I]
W = [[sum((n[l] * (D * M[i][k].d(l) - M[i][k] * D.d(l)) for l in I), poly(0)) for k in I] for i in I]
g = [M[0][k] + M[1][k] + M[2][k] - s * M[2][k].over_t3() for k in I]
Q = [[-2 * D * (EM[i][k] + EM[k][i]) + 2 * s * W[i][k] - D * (g[i] * n[k] + g[k] * n[i]) for k in I] for i in I]
# where K <= U :  P^T Q P + 4 s B >= P^T N P / V
N = [[V * Q[i][k] + 2 * s * B * M[i][k] for k in I] for i in I]

def exact():
    print('1. exact part'); good = True
    m2 = N[0][0] * N[1][1] - N[0][1] * N[0][1]
    det = N[2][2] * m2 - N[0][0] * N[1][2] * N[1][2] - N[1][1] * N[0][2] * N[0][2] + 2 * N[0][1] * N[0][2] * N[1][2]
    swap = lambda p: Poly({(j, i, k): a for (i, j, k), a in p.c.items()})
    p = (1, 0, 2); sym = all((swap(N[i][j]) - N[p[i]][p[j]]).c == {} for i in I for j in I) and (swap(B) - B).c == {}
    print('   exchanging the bodies 1 and 2 changes nothing:', sym)
    for name, q in (('B', B), ('N11', N[0][0]), ('N11 N22 - N12^2', m2), ('det N', det)):
        h = q.shifted(); neg = sum(a < 0 for a in h.c.values()); inside = any(m[0] == 0 for m in h.c)  # a term without x: positive also when x = 0
        print('   %-16s degree %2d, %3d terms in x, t2, t3, negative coefficients: %d' % (name, max(map(sum, h.c)), len(h.c), neg)); good &= neg == 0 and inside
    return good and sym

# ---------- ordinary coordinates ----------
def state():
    q = [[random.gauss(0, 1) for _ in 'xy'] for _ in I]; p = [[random.gauss(0, 1) for _ in 'xy'] for _ in I]
    for a in (q, p):
        c = [sum(v[j] for v in a) / 3 for j in (0, 1)]
        for v in a: v[0] -= c[0]; v[1] -= c[1]
    w = sum(q[i][0] * p[i][1] - q[i][1] * p[i][0] for i in I) / sum(x * x + y * y for x, y in q)  # angular momentum -> 0
    return q, [[p[i][0] + w * q[i][1], p[i][1] - w * q[i][0]] for i in I]
def sides(q): return [math.dist(q[1], q[2]), math.dist(q[0], q[2]), math.dist(q[0], q[1])]
def F(q, p):  # t_i P_i = p_i . (q_i - J), J = centre of the inscribed circle
    a, b, c = sides(q); S = (a + b + c) / 2; t = (S - a, S - b, S - c)
    J = [(a * q[0][j] + b * q[1][j] + c * q[2][j]) / (2 * S) for j in (0, 1)]
    P = [(p[i][0] * (q[i][0] - J[0]) + p[i][1] * (q[i][1] - J[1])) / t[i] for i in I]
    return math.sqrt(S / t[2]) * sum(n[i].at(t) * P[i] for i in I) / S ** 3, t, P, S
def numeric(count=2000):
    print('2. numerical part'); worst = 0; decreasing = 0; low = 0
    for _ in range(count):
        q, p = state(); f, t, P, S = F(q, p)
        if min(t) < 1e-3 * S: continue
        acc = [[sum((q[k][j] - q[i][j]) / math.dist(q[i], q[k]) ** 3 for k in I if k != i) for j in (0, 1)] for i in I]
        h = 1e-4 * min(t) / (1 + max(abs(x) for v in p for x in v))
        go = lambda e: F([[q[i][j] + e * p[i][j] for j in (0, 1)] for i in I], [[p[i][j] + e * acc[i][j] for j in (0, 1)] for i in I])[0]
        newton = (go(-2 * h) - 8 * go(-h) + 8 * go(h) - go(2 * h)) / (12 * h)
        form = sum(Q[i][k].at(t) * P[i] * P[k] for i in I for k in I) + 4 * S * B.at(t)
        formula = -math.sqrt(S / t[2]) * form / (4 * S ** 4 * D.at(t) ** 2)
        size = math.sqrt(S / t[2]) * (sum(abs(Q[i][k].at(t) * P[i] * P[k]) for i in I for k in I) + 4 * S * B.at(t)) / (4 * S ** 4 * D.at(t) ** 2)
        worst = max(worst, abs(newton - formula) / size)
        K = sum(x * x + y * y for x, y in p) / 2; U = sum(1 / r for r in sides(q))
        if K <= U: low += 1; decreasing += newton < 0
    print('   dF/dt from Newton against the formula: relative difference at most %.0e' % worst)
    print('   states with K <= U: %d, of which F decreases in %d' % (low, decreasing)); return worst < 1e-5 and low == decreasing

if __name__ == '__main__':
    t0 = time.time(); random.seed(1); ok = exact(); ok &= numeric()
    print('%s (%.0f s)' % ('EVERYTHING AGREES' if ok else 'PROBLEM', time.time() - t0)); raise SystemExit(not ok)
