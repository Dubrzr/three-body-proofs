#!/usr/bin/env python3
"""Numerical check, without Coq: for a word u in the letters 1, 2, 3 (non-empty, even length), compute a periodic orbit
(up to a rotation) of the planar three-body problem, masses 1, 1, 1/2, zero angular momentum, energy -1, whose syzygy word reduces to u.

    python3 check.py 12            python3 check.py 1213 --save orbit.csv            needs numpy and scipy
    python3 check.py 12 --masses 1.001 1 0.5          three different masses, close to the first ones

What is done: the box centres used by the Coq proof (blocks.json) are chained as in the proof; Newton's method (multiple shooting, one
unknown state per syzygy) finds a true orbit near the chain; every flight is then integrated again with twice as many steps; the letters are read
from the positions of the bodies. Plain floating point: this is a check, not a proof."""
import argparse, json, os, time
import numpy as np
from scipy.integrate import DOP853
from scipy.sparse import csc_matrix
from scipy.sparse.linalg import spsolve

# A syzygy, body 3 between bodies 1 (left) and 2 (right), zero angular momentum, energy -1, is given up to a rotation by
#   w = (1/r13, 1/r23, (q1-q3).(v1-v3), (q2-q3).(v2-v3)).
# State during a flight (the motion between two syzygies): the three sides q1-q3, q2-q1, q2-q3 and their velocities, twelve numbers, then the time. The third side is the sum of the
# two others; keeping it anyway avoids a loss of digits when two bodies are close.
# m = (a, b, c): masses of the bodies which are on the left, on the right and in the middle at the start of each flight.
def lift(w, m):
    a, b, c = m; r1, r2 = 1/w[0], 1/w[1]; x1, x2 = -w[2]*w[0], w[3]*w[1]; r = r1+r2; o = 0*r1
    y1 = b*(c*r2+a*r); y2 = a*(c*r1+b*r)                        # zero angular momentum
    kin = lambda p, q: (a*c*p*p+b*c*q*q+a*b*(p-q)**2)/(2*(a+b+c))
    k = np.sqrt((a*c*w[0]+b*c*w[1]+a*b/r-1-kin(x1, x2))/kin(y1, y2)); y1, y2 = k*y1, k*y2       # energy -1
    return np.array([-r1, o, r, o, r2, o, x1, y1, x2-x1, y2-y1, x2, y2, o])
def field(y, m):                                # Newton's law, in a rescaled time s: dt = (1/r13+1/r12+1/r23)^(-3/2) ds
    a, b, c = m; ia, ib, ic = ((y[i]**2+y[i+1]**2)**-.5 for i in (0, 2, 4)); g = (ia+ib+ic)**-1.5
    A, B, C = y[0:2]*ia**3, y[2:4]*ib**3, y[4:6]*ic**3
    return np.concatenate([y[6:12], b*(B-C)-(a+c)*A, c*(A-C)-(a+b)*B, -a*(A+B)-(b+c)*C, np.ones_like(y[:1])])*g
area = lambda y: y[0]*y[3]-y[1]*y[2]
darea = lambda y, f: f[0]*y[3]+y[0]*f[3]-f[1]*y[2]-y[1]*f[2]
RK_A, RK_B = DOP853.A, DOP853.B
def step(y, h, m):                              # explicit Runge-Kutta, order 8
    k = []
    for i in range(12): k.append(field(y+h*sum(RK_A[i, j]*k[j] for j in range(i) if RK_A[i, j]), m))
    return y+h*sum(RK_B[i]*k[i] for i in range(12) if RK_B[i])
def flow(w, S, n, m, watch=False):
    y = lift(w, m); sign = np.ones(w.shape[1], bool); dmin = 9.
    for i in range(n):
        y = step(y, S/n, m)
        if watch:
            if i < n-1: sign &= area(y) < 0     # no other syzygy inside the flight
            dmin = min(dmin, np.sqrt(min((y[i]**2+y[i+1]**2).min() for i in (0, 2, 4))))
    return (y, sign, dmin) if watch else y
# arrival at a syzygy with body k in the middle: new local names, then the same four numbers. SIDES[k]: the two sides starting at body k
def arrival(y, k):
    g = np.array([(y[i]**2+y[i+1]**2)**-.5 for i in (0, 2, 4)]); s = np.array([y[i]*y[i+6]+y[i+1]*y[i+7] for i in (0, 2, 4)])
    i, j = SIDES[k].T; n = np.arange(len(k)); return np.array([g[i, n], g[j, n], s[i, n], s[j, n]])
SIDES = np.array([[0, 0], [0, 1], [1, 2], [2, 0]])       # sides 0: 13, 1: 12, 2: 23

# The two symmetries, on the coordinates w and on the types k
R = lambda w: np.array([w[1], w[0], -w[3], -w[2]]); rk = {1: 2, 2: 1, 3: 3}     # time reversal and exchange of bodies 1 and 2
M = lambda w: np.array([w[0], w[1], -w[2], -w[3]])                                # time reversal and reflection
def load():
    D = json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'blocks.json'))); B = {}
    for b in 'HEF':                             # block: types, states, does it end on the mirror image?
        k = D[b]['k']; w = [np.array(x) for x in D[b]['w']]; n = len(k)
        if b == 'H': B[b] = (k+[2]+k[::-1], w+[M(x) for x in w[n:0:-1]], 1)
        if b == 'E': B[b] = (k+k[::-1], w[:n]+[M(x) for x in w[n:0:-1]], 1)
        if b == 'F': B[b] = (k+[3]+[rk[j] for j in k[::-1]], w+[R(x) for x in w[n:0:-1]], 0)
    return B
def recipe(u):                                  # the three letters, written with the three blocks (for the letter 2, the proof uses a longer recipe which reads the same)
    A = 'EF'; S = A+'H'*13+'F'+A; L2 = S+A+S; T = L2+S+L2; L1 = T+L2+T; L3 = 'H'*14+'F'+T
    return ''.join({'1': L1, '2': L2, '3': L3}[c] for c in u)
def chain(blocks, B):
    m = 0; K = []; W = []
    for b in blocks:
        k, w, flip = B[b]
        if m: K += [rk[j] for j in k]; W += [R(M(x)) for x in w]
        else: K += k; W += w
        m ^= flip
    assert m == 0; return np.array(K), np.array(W).T
def places(K, masses):                          # masses of the bodies on the left, on the right and in the middle, flight after flight
    s = [0, 1, 2]; out = []
    for k in K: out.append([masses[x] for x in s]); i, j = {1: (0, 2), 2: (1, 2), 3: (0, 1)}[k]; s[i], s[j] = s[j], s[i]
    return np.array(out, float).T
def letters(K):                                 # local names -> true names; the letter is the body now in the middle
    s = [1, 2, 3]; out = []
    for k in K:
        i, j = {1: (0, 2), 2: (1, 2), 3: (0, 1)}[k]; s[i], s[j] = s[j], s[i]; out.append(s[2])
    return out, s
def reduce_cyclic(v):
    r = []
    for a in v:
        if r and r[-1] == a: r.pop()
        else: r.append(a)
    while len(r) > 1 and r[0] == r[-1]: r = r[1:-1]
    return ''.join(map(str, r))

def first_guess(W, m):                             # length of each flight, in the rescaled time, from the box centres
    ds = .02; y = lift(W, m); S = np.zeros(W.shape[1]); s = 0.; a0 = area(y); live = np.ones(W.shape[1], bool)
    while live.any():
        idx = np.where(live)[0]; z = step(y[:, idx], ds, m[:, idx]); a1 = area(z); s += ds; hit = (a1 >= 0) & (s > 1.5*ds)
        S[idx[hit]] = s-ds*a1[hit]/(a1[hit]-a0[idx[hit]]); y[:, idx] = z; a0[idx] = a1; live[idx[hit]] = False
        assert s < 200
    return S
def solve(K, W, n, m):                           # multiple shooting: unknowns, the state w and the length S of each flight
    N = len(K); S = first_guess(W, m); one = np.arange(N); nxt = (one+1) % N; h = 1e-30j; best = 9.       # h: complex step, exact derivatives
    r, c = np.meshgrid(range(4), range(4), indexing='ij'); at = 4*one[:, None, None]
    rows = np.concatenate([(at+r).ravel(), np.arange(4*N)]); cols = np.concatenate([(at+c).ravel(), (4*nxt[:, None]+np.arange(4)).ravel()])
    for it in range(20):
        y = flow(W, S, n, m); f = field(y, m); a, da = area(y), darea(y, f); E = arrival(y, K); Es = arrival(y+h*f, K).imag/h.imag; J = np.zeros((N, 4, 4))
        err = max(abs(W[:, nxt]-E).max(), abs(a).max()); print('   Newton step %d: closing error %.1e' % (it, err), flush=True)
        if err < 1e-12 or (err < 1e-9 and err > best/4): break
        best = min(best, err)
        for j in range(4):
            d = W+0j; d[j] += h; z = flow(d, S, n, m); J[:, :, j] = ((arrival(z, K).imag-Es*area(z).imag/da)/h.imag).T
        dW = spsolve(csc_matrix((np.concatenate([J.ravel(), -np.ones(4*N)]), (rows, cols))), (W[:, nxt]-E+Es*a/da).T.ravel()).reshape(N, 4).T; W = W+dW
        for _ in range(3): y = flow(W, S, n, m); S = S-area(y)/darea(y, field(y, m))
    return W, S
def save(path, W, y, v, K, m, masses):          # every syzygy in one inertial frame, centre of mass at rest at the origin, true names of the bodies
    ang = np.where(K == 1, -(y[0]+1j*y[1]), np.where(K == 2, -(y[2]+1j*y[3]), y[4]+1j*y[5]))    # q1-q3 of the next flight, seen from this one
    turn = np.concatenate([[0], np.cumsum(np.angle(-ang))]); t = np.concatenate([[0], np.cumsum(y[12])]); s = [1, 2, 3]; z = lift(W, m); rows = []; a, b, c = m
    three = lambda i, j: (lambda p, q: (p-(a*p+b*q)/(a+b+c), q-(a*p+b*q)/(a+b+c), -(a*p+b*q)/(a+b+c)))(z[i]+1j*z[i+1], z[j]+1j*z[j+1])
    for l, k in enumerate(K):
        r = np.exp(1j*turn[l]); q = {name: [x[l]*r] for name, x in zip(s, three(0, 4))}
        for name, x in zip(s, three(6, 10)): q[name].append(x[l]*r)
        rows.append([t[l], s[2]]+[c_ for j in (0, 1) for n in (1, 2, 3) for c_ in (q[n][j].real, q[n][j].imag)])
        i, j = {1: (0, 2), 2: (1, 2), 3: (0, 1)}[k]; s[i], s[j] = s[j], s[i]
    with open(path, 'w') as f:
        f.write('# period %.17g, masses %.17g %.17g %.17g, rotation after one period %.17g\ntime,middle,x1,y1,x2,y2,x3,y3,vx1,vy1,vx2,vy2,vx3,vy3\n' % (t[-1], *masses, turn[-1]))
        for r in rows: f.write('%.17g,%d,' % (r[0], r[1])+','.join('%.17g' % c for c in r[2:])+'\n')
def main():
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    p.add_argument('word'); p.add_argument('--steps', type=int, default=128); p.add_argument('--save'); p.add_argument('--masses', type=float, nargs=3, default=[1, 1, .5]); o = p.parse_args(); u = o.word
    if not u or len(u) % 2 or set(u)-set('123'): p.error('the word must be non-empty, of even length, in the letters 1, 2, 3')
    t0 = time.time(); K, W0 = chain(recipe(u), load()); m = places(K, o.masses); print('word %s, masses %g %g %g: chain of %d flights' % (u, *o.masses, len(K))); W, S = solve(K, W0, o.steps, m)
    y, sign, dmin = flow(W, S, 2*o.steps, m, watch=True); E = arrival(y, K); err = abs(E-np.roll(W, -1, 1)).max()
    print('orbit found, at distance %.1e from the box centres' % abs(W-W0).max())
    print('integrated again with twice as many steps: closing error %.1e, area at the syzygies %.1e' % (err, abs(area(y)).max()))
    dot = lambda i, j: y[i]*y[j]+y[i+1]*y[j+1]; mid = np.where(dot(0, 2) > 0, 1, np.where(dot(2, 4) < 0, 2, 3)); v, perm = letters(mid)
    mom = (m[0]*m[2]*(y[0]*y[7]-y[1]*y[6])+m[0]*m[1]*(y[2]*y[9]-y[3]*y[8])+m[1]*m[2]*(y[4]*y[11]-y[5]*y[10]))/m.sum(0)
    print('no other syzygy inside the flights:', bool(sign.all()), '| bodies back to their names:', perm == [1, 2, 3], '| angular momentum %.1e' % abs(mom).max())
    r = reduce_cyclic(v); word = len(r) == len(reduce_cyclic(u)) and reduce_cyclic(u) in r+r
    orbit = err < 1e-6 and abs(area(y)).max() < 1e-6 and bool(sign.all()) and perm == [1, 2, 3] and bool((mid == K).all())
    print('period %.3f, %d syzygies per period, smallest distance between two bodies %.4f' % (y[12].sum(), len(v), dmin))
    print('syzygy word: %s%s' % (''.join(map(str, v[:60])), '...' if len(v) > 60 else '')); print('reduces to %s: %s   (%.0f s)' % (r or 'the empty word', 'as wanted' if word else 'NOT WHAT WAS WANTED', time.time()-t0))
    print('CHECK PASSED' if word and orbit else 'CHECK FAILED: '+('no periodic orbit was found at this precision, try more --steps' if not orbit else 'wrong word'))
    if not (word and orbit): raise SystemExit(1)
    if o.save: save(o.save, W, y, v, K, m, o.masses); print('orbit written to', o.save)
if __name__ == '__main__': main()
