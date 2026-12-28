#!/usr/bin/env python3
"""Replays an orbit written by check.py --save, with nothing but Newton's law in the plane and a standard integrator.

    python3 check.py 12 --save orbit.csv        then        python3 replay.py orbit.csv

For each line of the file: start from the positions and velocities of the three bodies, integrate up to the time of the next line, compare."""
import sys, numpy as np
if len(sys.argv) != 2: sys.exit(__doc__)
from scipy.integrate import solve_ivp
head = open(sys.argv[1]).readline().replace(',', ' ').split(); P, turn, m = float(head[2]), float(head[-1]), np.array([float(x) for x in head[4:7]])
D = np.loadtxt(sys.argv[1], delimiter=',', skiprows=2); t = np.append(D[:, 0], P); mid = D[:, 1].astype(int); S = D[:, 2:]
def newton(_, s):
    q = s[:6].reshape(3, 2); a = np.zeros((3, 2))
    for i in range(3):
        for j in range(3):
            if i != j: d = q[j]-q[i]; a[i] += m[j]*d/(d@d)**1.5
    return np.concatenate([s[6:], a.ravel()])
def area(_, s): return (s[2]-s[0])*(s[5]-s[1])-(s[3]-s[1])*(s[4]-s[0])
c, s_ = np.cos(turn), np.sin(turn); last = (S[0].reshape(6, 2)@np.array([[c, s_], [-s_, c]])).ravel()      # the first state, rotated: the state after one period
worst = worst_v = 0.; extra = 0; bad = 0; mom = 0.; ene = 0.
for l in range(len(S)):
    r = solve_ivp(newton, (t[l], t[l+1]), S[l], method='DOP853', rtol=3e-14, atol=1e-15, events=area); end = S[l+1] if l+1 < len(S) else last
    worst = max(worst, abs(r.y[:6, -1]-end[:6]).max()); worst_v = max(worst_v, abs(r.y[6:, -1]-end[6:]).max()); w = t[l+1]-t[l]; extra += sum(t[l]+1e-6*w < e < t[l+1]-1e-6*w for e in r.t_events[0])
    q, v = S[l, :6].reshape(3, 2), S[l, 6:].reshape(3, 2); k = mid[l]-1; i, j = (k+1) % 3, (k+2) % 3; d = q[j]-q[i]; x = (q[k]-q[i])@d/(d@d)
    bad += not (0 < x < 1 and abs(q[k]-q[i]-x*d).max() < 1e-9); mom = max(mom, abs((m*(q[:, 0]*v[:, 1]-q[:, 1]*v[:, 0])).sum()))
    ene = max(ene, abs((m*(v**2).sum(1)).sum()/2-sum(m[a]*m[b]/np.linalg.norm(q[a]-q[b]) for a, b in ((0, 1), (0, 2), (1, 2)))+1))
print('%d flights replayed. Largest gap between the end of a flight and the next line: %.1e in position, %.1e in velocity' % (len(S), worst, worst_v))
print('lines where the announced body is not in the middle: %d, syzygies missing from the file: %d' % (bad, extra))
print('largest angular momentum %.1e, largest deviation of the energy from -1: %.1e' % (mom, ene)); r = []
for a in mid:
    if r and r[-1] == a: r.pop()
    else: r.append(a)
while len(r) > 1 and r[0] == r[-1]: r = r[1:-1]
print('period %.3f, rotation after one period %.4f rad, reduced word: %s' % (P, np.angle(np.exp(1j*turn)), ''.join(map(str, r)) or '(empty)'))
