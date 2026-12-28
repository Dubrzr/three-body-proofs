#!/usr/bin/env python3
"""Rough estimate (floating point, linearised flow, about 10 seconds) of the smallest kinetic energy in the middles of the pieces F. This is not a proof.

    python3 near_brakes.py [folder results/10-every-family/numerics]        needs numpy and scipy

Around the middle of an F, the chain and its reversal coincide up to some flight on each side. The difference of the two solutions is known there (from the
box centres). It is carried back to the middle by the derivatives of the flights, along the unstable directions from the future and along the stable ones from
the past. Half of it is the velocity left near the brake; its part along the acceleration only changes the time of the minimum."""
import itertools, os, sys
sys.dont_write_bytecode = True
sys.path.insert(0, sys.argv[1] if len(sys.argv) > 1 else os.path.join(os.path.dirname(os.path.abspath(__file__)), '../../10-every-family/numerics'))
import numpy as np, check as X
B = X.load(); R, M, STEPS, SEEN = X.R, X.M, 64, 1e-4; h = 1e-30j
names = [(b, m) for b in 'TFAB' for m in (0, 1)]; Ks = []; Ws = []                       # m = 1 : the piece reflected, names 1 and 2 exchanged
for b, m in names:
    k, w, _ = B[b]; Ks.append(np.array([X.rk[j] for j in k] if m else k)); Ws.append(np.array([R(M(np.array(x))) if m else np.array(x) for x in w]).T)
K = np.concatenate(Ks); W = np.concatenate(Ws, 1); S = X.first_guess(W); D = {}; o = 0
for (b, m), k in zip(names, Ks): D[b, m] = (o, o+len(k)); o += len(k)
for _ in range(3): y = X.flow(W, S, STEPS); S = S-X.area(y)/X.darea(y, X.field(y))
y = X.flow(W, S, STEPS); f = X.field(y); da = X.darea(y, f); Es = X.arrival(y+h*f, K).imag/h.imag; J = np.zeros((len(K), 4, 4))      # derivative of every flight
for j in range(4): d = W+0j; d[j] += h; z = X.flow(d, S, STEPS); J[:, :, j] = ((X.arrival(z, K).imag-Es*X.area(z).imag/da)/h.imag).T
STOP = []                                                                                  # velocities at half time of the flight of the brake, derivative, acceleration
for m in (0, 1):
    i = D['F', m][0]+132; w = W[:, i:i+1]; s = S[i:i+1]/2; G = np.zeros((6, 4))
    for j in range(4): d = w+0j; d[j] += h; G[:, j] = (X.flow(d, s, 256).imag/h.imag)[6:12, 0]
    STOP.append((G, X.field(X.flow(w, s, 256))[6:12, 0]))
def energy(idx, p, m):                                                                     # idx : the flights of the chain ; p : the flight of the brake
    C = W[:, idx]; L = min(p, len(idx)-p-2); diff = np.array([C[:, p+l]-R(C[:, p+1-l]) for l in range(1, L)]); n = np.where(abs(diff).max(1) > SEEN)[0][0]+1
    a, b = max(p+1-n-40, 0), min(p+n+40, len(idx)-1); rnd = np.random.default_rng(1); Q = {a: np.linalg.qr(rnd.normal(size=(4, 2)))[0]}; V = {b: np.linalg.qr(rnd.normal(size=(4, 2)))[0]}; Ru = {}; Rs = {}
    for l in range(a, p+n): Q[l+1], Ru[l] = np.linalg.qr(J[idx[l]]@Q[l])
    for l in range(b-1, p-n, -1): V[l], Rs[l] = np.linalg.qr(np.linalg.solve(J[idx[l]], V[l+1]))
    e = p+n; cu = np.linalg.solve(np.hstack([Q[e], V[e]]), diff[n-1])[:2]; s = p+1-n; cs = np.linalg.solve(np.hstack([Q[s], V[s]]), C[:, s]-R(C[:, p+n]))[2:]
    for l in range(e-1, p-1, -1): cu = np.linalg.solve(Ru[l], cu)
    for l in range(s, p): cs = np.linalg.solve(Rs[l], cs)
    G, A = STOP[m]; v = G@(Q[p]@cu+V[p]@cs)/2; v = v-A*(v@A)/(A@A); return (v@v)/6
def scan(title, X_, contexts):
    res = []
    for u in contexts:
        m = 0; idx = []; marks = []; mid = len(u)//2
        for q, a in enumerate(u):
            for b in X_[a]:
                lo, hi = D[b, m]
                if b == 'F' and q == mid: marks.append((len(idx)+132, m))
                idx += range(lo, hi); m ^= B[b][2]
        idx = np.array(idx); res += [(energy(idx, p, mm), u) for p, mm in marks]
    print('%s: kinetic energy in the middles of F between %.1e (in %s) and %.1e' % ((title,)+min(res)+(max(res)[0],)), flush=True)
T = 'T'*17; st = lambda e: 'T'*e+'F'+'T'*e
x = {'3': 'AF', '1': 'AFBFAF', '2': 'AF'+T+'FAFBFAF'+T+'FAF'}
scan('chains of the paper (result X), u without equal neighbours', x, ['12121', '21212', '13131', '31313', '23232', '32323'])
c = {'3': 'A'+st(0)+st(1)+st(2), '1': 'A'+st(0)+'B'+st(1)+'A'+st(2)}; c['2'] = 'A'+st(0)+T+st(1)+'A'+st(2)+'B'+st(0)+'A'+st(1)+T+st(2)+c['3']
scan('chains of the Coq proof (result XXXV), any u', c, [''.join(u) for u in itertools.product('123', repeat=3)])
