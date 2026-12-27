#!/usr/bin/env python3
"""Any shape in, any shape out, with ordinary floating point numbers. This is a check and an illustration, not a proof: the proof in ../coq
does not use these numbers.

Units: G = 1, the twins have the mass 1. The third body has the mass mu <= 1. The energy h is positive and the angular momentum J is small enough: h J^2 <= mu/512.
An isosceles triangle of energy h is given by one number c between -1 and 1: the third body climbs, with respect to the twins, at c times the greatest speed
which the energy allows, and the twins share what is left. c = 0 is a flat triangle, c close to 1 or to -1 a very tall one.
For each example (shape of arrival, shape of departure), the program
  1. looks for the launch in the square of the proof: a and b between -1 and 1 give the state of the three bodies at the time 0. As in the proof, it uses the
     fact that the pair (shape of arrival, shape of departure) makes a complete turn around the goal when the launch goes around the square;
  2. follows this motion with Newton's equations for three bodies in space, towards the past and towards the future, until the bodies are very far from each other,
     and compares the triangles which they draw with the triangles which were asked for.
Needs numpy and scipy. Usage: python3 aim.py          (less than a minute)
                               python3 aim.py mu c c'  (one example with your numbers)"""
import sys
import numpy as np
from scipy.integrate import solve_ivp

FAR = 1e7

class Square:                                          # the launches of the proof, in the units of the proof (time s = t/2, circle of radius 1)
    def __init__(self, m, eps):                        # m = mass of the third body divided by the mass of a twin, eps = reduced energy (at most 1/256)
        self.m, self.eps = m, eps
        self.gB, self.p1 = (2994 + 1185 * m + 1047 * m * m) / 1024, (731 + 341 * m) / 1024
        self.g1, self.w1, self.gP = (80 + 191 * m) / 1024, (3994 + 1521 * m) / 1024, -922 / 1024
        self.z1 = np.sqrt(self.K(self.g1, self.w1) ** -2 - (1 + self.V(self.p1, self.g1)) ** -2)
        self.gM = 8 * (1 + 4 * m + np.sqrt(16 * m * m + 8 * m + 1 + 2 * m * eps)) + 2 * eps
        self.W = np.sqrt(2 * eps * (2 + m))            # greatest speed which the energy leaves to the third body at infinity
    def V(self, p, g): return np.sqrt(max(0.0, 1 - p * p + self.m * g))
    def K(self, g, w): return (g - 2 * self.eps + w * w / (2 + self.m)) / 8
    def state(self, a, b):                             # r, r', z, z' : distance of the twins to the axis, height of the third body above the twins
        m, eps, c, l, sb = self.m, self.eps, abs(b), abs(a), 1 if b >= 0 else -1
        if c <= 0.5: AP, AG, AW = self.p1 * 2 * c, self.gB + (self.g1 - self.gB) * 2 * c, self.w1 * 2 * c
        else:
            t = 2 - 2 * c
            AP, AG = self.p1 * t, self.gP + (self.g1 - self.gP) * t
            AW = np.sqrt((2 + m) * (8 * ((1 + self.V(AP, AG)) ** -2 + (self.z1 * t) ** 2) ** -0.5 + 2 * eps - AG))
        CG = self.gM - (self.gM - self.gP) * c
        CW = np.sqrt(max(0.0, (2 + m) * (8 * (1 + self.V(0, CG)) + 2 * eps - CG)))
        p, g, w = -a * sb * AP, l * AG + (1 - l) * CG, sb * (l * AW + (1 - l) * CW)
        u = 1 + self.V(p, g)
        return np.array([1 / u, p, np.copysign(np.sqrt(max(0.0, self.K(g, w) ** -2 - u ** -2)), a), w])
    def last_speeds(self, Y, pace=0.02):               # final speed of the third body, divided by W, for many starts at once (one per column)
        m = self.m
        def f(y):
            r, p, z, w = y
            k3 = (r * r + z * z) ** -1.5
            return np.array([p, r ** -3 - r ** -2 - 4 * m * r * k3, w, -4 * (2 + m) * z * k3])
        y = np.array(Y, float)
        for step in range(int(600 / pace)):
            q = np.hypot(y[0], y[2])
            left = y[3] ** 2 / 2 - 4 * (2 + m) / np.abs(y[2] + 1e-99)      # when this is greater than W^2/2 the third body has escaped, and the twins stay together
            lost = (y[2] * y[3] > 0) & (left > self.W ** 2 / 2)
            over = lost | (q > FAR)
            if over.all(): break
            s = pace * np.min([y[0] ** 2, y[0] ** 1.5, q ** 1.5 / np.sqrt(8 + 4 * m), y[0] / (np.abs(y[1]) + 1e-9), q / (np.abs(y[3]) + 1e-9)], axis=0) * ~over
            k1 = f(y); k2 = f(y + s / 2 * k1); k3 = f(y + s / 2 * k2); k4 = f(y + s * k3)
            y += s / 6 * (k1 + 2 * k2 + 2 * k3 + k4)
        return np.where(lost, np.sign(y[3]) * np.sqrt(2 * np.abs(left)), np.where(q > FAR, y[3], np.inf)) / self.W
    def shapes(self, ab, pace=0.02):                   # shapes of arrival and shapes of departure of many launches (a, b)
        Y = np.array([self.state(*q) for q in ab]).T
        back = Y * np.array([[1], [-1], [1], [-1]])
        w = self.last_speeds(np.hstack([back, Y]), pace)
        return np.array([-w[:len(ab)], w[len(ab):]]).T
    def turns(self, goal, a0, a1, b0, b1, n=60):       # how many turns the pair (arrival, departure) makes around the goal along the edge of a rectangle of launches
        t = np.linspace(0, 1, n + 1)[:-1]
        edge = [(a0 + (a1 - a0) * s, b0) for s in t] + [(a1, b0 + (b1 - b0) * s) for s in t] + [(a1 - (a1 - a0) * s, b1) for s in t] + [(a0, b1 - (b1 - b0) * s) for s in t]
        d = self.shapes(edge) - goal
        angle = np.arctan2(d[:, 1], d[:, 0])
        return round(np.sum(np.angle(np.exp(1j * (np.roll(angle, -1) - angle)))) / (2 * np.pi))
    def aim(self, arrival, departure):                 # the idea of the proof: a rectangle whose edge makes a complete turn contains a launch which hits the goal, so cut it in two and start again
        goal, (a0, a1, b0, b1), e = np.array([arrival, departure]), (-1, 1, -1, 1), 1e-6
        assert self.turns(goal, a0, a1, b0, b1, 400) != 0
        while max(a1 - a0, b1 - b0) > 1e-3:
            if a1 - a0 >= b1 - b0:
                c = a0 + 0.46 * (a1 - a0)
                a0, a1 = (a0, c) if self.turns(goal, a0, c, b0, b1) else (c, a1)
            else:
                c = b0 + 0.46 * (b1 - b0)
                b0, b1 = (b0, c) if self.turns(goal, a0, a1, b0, c) else (c, b1)
        x, launch = np.array([a0 + a1, b0 + b1]) / 2, lambda q: np.abs(q) * q
        q = np.sign(x) * np.sqrt(np.abs(x))            # the state varies like the square root of a near a = 0, and like the square root of b near b = 0
        for _ in range(20):                            # the last digits, with Newton's method
            s = self.shapes([launch(q + e * np.array(d)) for d in ((0, 0), (1, 0), (-1, 0), (0, 1), (0, -1))], 0.004)
            if np.hypot(*(s[0] - goal)) < 1e-7: break
            q = q - np.linalg.solve(np.array([s[1] - s[2], s[3] - s[4]]).T / (2 * e), s[0] - goal)
        return launch(q)

def newton(t, y, m):                                   # three bodies in space
    x, a = y[:9].reshape(3, 3), np.zeros((3, 3))
    for i, j in ((0, 1), (0, 2), (1, 2)):
        d = x[j] - x[i]
        f = d / np.dot(d, d) ** 1.5
        a[i] += m[j] * f
        a[j] -= m[i] * f
    return np.concatenate([y[9:], a.ravel()])

def triangle(v):                                       # half base V, climb C, shape c, for three velocities (or for three positions divided by the time)
    V, C = np.hypot(*(v[0] - v[1])[:2]) / 2, v[2, 2] - v[0, 2]
    h = V * V + mu / (2 + mu) * C * C
    return V, C, C / np.sqrt(h * (2 + mu) / mu)

def show(mu, arrival, departure, square, h=1.0):
    a, b = square.aim(arrival, departure)
    J = np.sqrt(mu * square.eps / 2 / h)               # h J^2 = mu eps/2
    size, rate = J * J, np.sqrt(1 / (4 * J ** 6))      # radius and angular speed of the circle of angular momentum J
    r, p, z, w = square.state(a, b)
    s = size * rate
    x = np.array([[size * r, 0, -mu / (2 + mu) * size * z], [-size * r, 0, -mu / (2 + mu) * size * z], [0, 0, 2 / (2 + mu) * size * z]])
    v = np.array([[s * p, s / r, -mu / (2 + mu) * s * w], [-s * p, -s / r, -mu / (2 + mu) * s * w], [0, 0, 2 / (2 + mu) * s * w]])
    m = np.array([1, 1, mu])
    print(f"mass {mu:g}, energy {h:g}, angular momentum {J:.4f}; arrival {arrival:+.2f}, departure {departure:+.2f}: launch a = {a:+.6f}, b = {b:+.6f}")
    for name, T, goal in (("   arrival  ", -1e6, arrival), ("   departure", 1e6, departure)):
        y = solve_ivp(newton, (0, T), np.concatenate([x.ravel(), v.ravel()]), method='DOP853', rtol=1e-12, atol=1e-14, args=(m,)).y[:, -1]
        V, C, c = triangle(y[9:].reshape(3, 3))
        print(f"{name} drawn by the three bodies at t = {T:+.0e}: V = {V:.4f}, C = {C:+.4f}, shape {c:+.4f} (asked for: {goal:+.4f})")

if len(sys.argv) == 4:
    mu, c1, c2 = map(float, sys.argv[1:])
    show(mu, c1, c2, Square(mu, 1 / 256))
else:
    for mu, examples in ((1.0, ((0.70710678, 0.0), (0.0, 0.0), (0.8, -0.8), (-0.3, 0.95))), (0.1, ((0.5, -0.9), (0.0, 0.7)))):
        square = Square(mu, 1 / 256)
        for c1, c2 in examples: show(mu, c1, c2, square)
