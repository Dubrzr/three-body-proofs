#!/usr/bin/env python3
"""The only computation of the proof, done here with ordinary numbers (no error bounds): a few seconds, plain Python.

Bodies 1 and 2 turn around each other in a horizontal plane, always symmetric with respect to a vertical axis; body 3 moves on this axis.
r = half of the distance between 1 and 2, z = height of 3 above the plane of 1 and 2, p and w = their speeds (in the time s, with t = 2 s for G = m = 1).
Body 3 arrives at the height -142 and crosses the pair once. We only change p, the speed at which the pair opens or closes at that instant.
"""
from math import sqrt
p0, P, rc = 13235474925/2**40, 220492385/2**40, 8200741443654/2**40      # centre of the window, half-width in p, centre in r (the same numbers as in Coq)

def field(y):                       # clock E of the pair: ds = 2 r dE
    r, p, z, w = y
    k3 = (r*r + z*z)**-1.5
    return (2*r*p, 2/r**2 - 2/r - 8*r*r*k3, 2*r*w, -24*r*z*k3)

def step(y, h):                     # classical Runge-Kutta
    a = field(y)
    b = field(tuple(u + h/2*v for u, v in zip(y, a)))
    c = field(tuple(u + h/2*v for u, v in zip(y, b)))
    d = field(tuple(u + h*v for u, v in zip(y, c)))
    return tuple(u + h/6*(q + 2*s + 2*t + v) for u, q, s, t, v in zip(y, a, b, c, d))

def passage(r, p):
    z = -142.0
    w = sqrt(6*(4/sqrt(r*r + z*z) - (p*p/2 + 1/(2*r*r) - 1/r + 1/8)))    # the energy is fixed
    y = (r, p, z, w)
    for _ in range(20000): y = step(y, 47/20000)                          # the passage: the part that Coq computes, with error bounds
    out = y
    while y[2] < 1200: y = step(y, 0.02)                                  # then the way out, where the proof uses inequalities only
    return out, y[3]**2/6 - 4/y[2]                                        # the energy left to body 3 once the pull of the pair is paid

print("  p - p0    height and speed after the passage   energy of body 3   what follows")
for a in (-1, -0.5, -0.2, -0.1, -0.05, 0, 0.5, 1):
    (r, p, z, w), e = passage(rc, p0 + a*P)
    print(f"{a*P:+.6f}        {z:7.3f}     {w:7.5f}             {e:+.3e}       ", end="")
    print("leaves for ever" if e > 0 else f"comes back, after climbing to about {-4/e:,.0f}")
print("\nFrom one end of the window to the other, the future changes from a return to an escape. Everything else in the proof is reasoning.")
