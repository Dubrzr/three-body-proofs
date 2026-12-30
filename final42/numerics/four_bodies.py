"""Tests of Sections 3, 4 and 5 of the paper, not used in the proof: true solutions of the four-body and five-body problems.

Two suns of masses 1/2 and 1/2, and two or three stars of equal masses. The solution is computed by multiple shooting (Newton) in
the variables of Levi-Civita, with zero angular momentum. Then its braid is read directly from the positions of the bodies: near a
collision the suns turn in the sense given by their angular momentum, the opposite of that of the stars. This braid is compared
with the prediction: that of the limit programme, made from the positions checked by Coq; or the rule of the game; or the trivial
braid for a programme which undoes what it has done. Needs numpy and scipy. Run: python3 four_bodies.py  (about half an hour)"""
import numpy as np
from scipy.integrate import solve_ivp
from words import braid, handles, inv, DANCE, CLOSE
H, MU = -.125, .25                                             # total energy; reduced mass of the suns
K0 = np.array([.15075539080368805+0j, .7353679743716611j])     # orbit K at E=0: position, velocity
P0 = {'p': (-1.21727908241, -1.89126765318j), 'q3': (-1.34569817578, -1.33485611601j), 'q4': (-0.598837889997, 1.06848707127j)}
wedge = lambda a, b: (np.conj(a)*b).imag
dot = lambda a, b: (np.conj(a)*b).real

def start(X, m):
    """complete state when the suns are farthest apart; X[i] = (position, velocity) of star i, seen from the suns' centre of mass"""
    x, u = X[:, 0], X[:, 1]; M = 1 + m.sum(); L = (m*wedge(x, u)).sum() - wedge((m*x).sum(), (m*u).sum())/M
    kin = .5*(m*abs(u)**2).sum() - abs((m*u).sum())**2/(2*M); pot = sum(m[i]*m[j]/abs(x[i]-x[j]) for i in range(len(m)) for j in range(i)); z = np.sqrt(2.)
    for _ in range(60):
        r = z*z; h = (H - kin + (m*(.5/abs(x+r/2) + .5/abs(x-r/2))).sum() + pot)/MU; eta = -L/(2*z*MU); z = np.sqrt((1 - 2*eta**2)/(-h))
    return np.concatenate([[z+0j, 1j*eta, h+0j], x, u])
def field(s, Y, m):
    Y = Y.view(complex); n = len(m); z, w, h = Y[0], Y[1], Y[2].real; x, u = Y[3:3+n], Y[3+n:]; r = z*z; a2 = abs(z)**2
    ca, cb = (x+r/2)/abs(x+r/2)**3, (x-r/2)/abs(x-r/2)**3; F = (m*(cb-ca)).sum(); g = -.5*(ca+cb) - .5*(m*(ca+cb)).sum()
    for i in range(n):
        for j in range(n):
            if i != j: g[i] += m[j]*(x[j]-x[i])/abs(x[j]-x[i])**3
    return np.concatenate([[w, h/2*z + a2/2*np.conj(z)*F, 2*dot(z*w, F)], a2*u, a2*g]).view(float)
def turn(X, m, dense=False):
    """from one maximum of the distance of the suns to the next, in the frame which follows them"""
    f = lambda s, Y: Y[0]*Y[2] + Y[1]*Y[3] if s > 4 else 1.
    f.direction, f.terminal = -1, True
    S = solve_ivp(lambda s, Y: field(s, Y, m), (0, 8), start(X, m).view(float).copy(), method='DOP853', rtol=1e-13, atol=1e-15, events=[f], dense_output=dense, max_step=.2)
    Y = S.y_events[0][0].copy().view(complex); n = len(m); R = np.exp(-2j*np.angle(-Y[0])); return np.stack([Y[3:3+n]*R, Y[3+n:]*R], 1), S
real = lambda A: np.stack([A.real, A.imag], -1).reshape(-1)
cplx = lambda a, n: a.reshape(n, 2, 2)[..., 0] + 1j*a.reshape(n, 2, 2)[..., 1]
def newton(X, m, steps=8):
    T, n = X.shape[:2]; d = 4*n
    for _ in range(steps):
        A, r = np.zeros((T*d, T*d)), np.zeros(T*d)
        for k in range(T):
            x, y, D = real(X[k]), real(turn(X[k], m)[0]), np.zeros((d, d))
            for c in range(d): e = np.zeros(d); e[c] = 1e-7; D[:, c] = (real(turn(cplx(x+e, n), m)[0]) - real(turn(cplx(x-e, n), m)[0]))/2e-7
            l = (k+1) % T; a = slice(d*k, d*k+d); A[a, a] = D; A[a, d*l:d*l+d] -= np.eye(d); r[a] = real(X[l]) - y
        s = np.linalg.solve(A, r); X = np.array([cplx(real(X[k]) + s[d*k:d*k+d], n) for k in range(T)])
        if abs(s).max() < 1e-11: break
    return X, abs(r).max()
def guess(events, T):
    """one star in the field of the suns alone: the dances, and K elsewhere"""
    zero = np.array([0.]); step = lambda X: turn(X[None], zero)[0][0]; back = lambda X: step(X*np.array([1, -1]))*np.array([1, -1])
    X = np.array([K0*(-1.)**k for k in range(T)])
    for name, c in events:
        a = b = np.array(P0[name])*(-1.)**c; X[c % T] = a
        for j in range(1, 4):
            a, b = step(a), back(b)
            if j <= 2 or abs(a - K0*(-1.)**(c+j)).max() > .08: X[(c+j) % T], X[(c-j) % T] = a, b
    return newton(X[:, None], zero)[0][:, 0]

def true_path(X, m):
    rows, sense, b = [], [], (1 - np.cos(CLOSE))/2
    for k in range(len(X)):
        S = turn(X[k], m, True)[1]; s = np.linspace(0, S.t[-1], 6001)[:-1]; Z = S.sol(s); y = Z[0::2] + 1j*Z[1::2]; r, x = y[0]**2, y[3:3+len(m)]
        i = int(np.argmin(abs(r))); u = y[3+len(m):, i]; q = x[:, i]
        sg = -1 if (m*wedge(q, u)).sum() - wedge((m*q).sum(), (m*u).sum())/(1 + m.sum()) > 0 else 1; sense.append(sg); done = False
        for j in range(len(s)):
            if abs(r[j]) >= 2*b: rows.append((-r[j]/2, r[j]/2, *x[:, j]))
            elif not done: done = True; rows += [(-b*np.exp(1j*t), b*np.exp(1j*t), *x[:, j]) for t in np.linspace(0, 2*np.pi*sg, 48)]
    return rows + rows[:1], sense
def limit_path(programme, T):
    """programme: (star, dance, centre), in the order of the centres; the stars are equal, so the suns always turn in the direct sense"""
    rows, sense, b, N = [], {}, (1 - np.cos(CLOSE))/2, len(programme)
    for a, (i, name, c) in enumerate(programme):
        before = programme[a-1][2] - (T if a == 0 else 0); after = programme[(a+1) % N][2] + (T if a == N-1 else 0)
        E, q, K = DANCE[name]; s = -1 if c % 2 else 1; e = E + 2*np.pi*c; ok = (e >= 2*np.pi*((before+c)//2) - 1e-9) & (e <= 2*np.pi*((after+c)//2) + 1e-9)
        x = [s*K[ok], s*K[ok]]; x[i-1] = s*q[ok]; done = set()
        for k, v in enumerate(e[ok]):
            n = int(round((v - np.pi)/(2*np.pi)))
            if abs(v - np.pi - 2*np.pi*n) >= CLOSE: rows.append((n, -(1+np.cos(v))/2, (1+np.cos(v))/2, x[0][k], x[1][k]))
            elif n not in done: done.add(n); sense[n % T] = 1; rows += [(n, -b*np.exp(1j*u), b*np.exp(1j*u), x[0][k], x[1][k]) for u in np.linspace(0, 2*np.pi*sense[n % T], 48)]
    first = next(k for k, r in enumerate(rows) if r[0] >= 0); rows = [r[1:] for r in rows[first:] + rows[:first]]; return rows + rows[:1], [sense[k] for k in range(T)]

def trefoil():
    """two stars of the same mass dance p in turn: after three dances they have exchanged their places, after three half turns around each other"""
    T, m = 36, np.array([1e-18, 1e-18]); X, error = newton(np.stack([guess([('p', c) for c in range(6*i, 36, 12)], T) for i in (0, 1)], 1), m)
    swap = max(abs(X[(k+18) % T][0] - X[k][1]).max() + abs(X[(k+18) % T][1] - X[k][0]).max() for k in range(T)); A, sense = true_path(X, m); d = np.array(A)[:, 2] - np.array(A)[:, 3]; a = np.unwrap(np.angle(d))
    print('trefoil: closes up within %.0e' % error, '| the stars are exchanged after 18 turns within %.0e' % swap, '| half turns: %.3f' % ((a[len(d)//2] - a[0])/np.pi), '| senses of the suns:', sorted(set(sense)), flush=True)

def five(T, events, m):
    """three stars of equal masses dance p at even times; the braid of the stars is compared with the rule of the game"""
    from rows import rule
    X, error = newton(np.stack([guess([('p', c) for i, c in events if i == star], T) for star in range(3)], 1), np.array([m]*3)); A, sense = true_path(X, np.array([m]*3))
    P = np.array(A)[:-1, 2:]; k = round(len(P)*(T-1)/T); word = rule(events, T, 3); Q = np.vstack([P[k:], P[:k+1]])
    print('five bodies', T, events, m, 'closes up within %.0e' % error, '| senses of the suns:', sorted(set(sense)), '| predicted', word, '| same braid:', handles(braid(Q) + inv(word)) == [], flush=True)
def undo(name, c, m):
    """star 1 dances; both stars pass to the mirror image of K; star 1 dances backwards; both stars pass back to K"""
    from rows import star
    T = 4*c; mirror = lambda k: c < k < 3*c; S = [star(([(name, 0, False), (name, 2*c, True)] if i == 1 else []) + [('r', c, False), ('r', 3*c, True)], T, mirror)[0] for i in (1, 2)]
    X, error = newton(np.stack(S, 1), np.array([m, m])); A, sense = true_path(X, np.array([m, m]))
    print('undo', name, m, 'closes up within %.0e' % error, '| senses of the suns:', ''.join('+' if t > 0 else '-' for t in sense), '| trivial braid:', handles(braid(A)) == [], flush=True)

if __name__ == '__main__':
    trefoil()
    for T, programme, m in [(12, [(1, 'q3', 0), (2, 'p', 6)], 1e-15), (12, [(1, 'q4', 0), (2, 'q3', 6)], 1e-16), (18, [(1, 'p', 1), (2, 'q4', 7), (2, 'p', 12)], 1e-17)]:
        mm = np.array([m, m]); X = np.stack([guess([(d, c) for i, d, c in programme if i == star], T) for star in (1, 2)], 1); X, error = newton(X, mm)
        A, sa = true_path(X, mm); B, sb = limit_path(programme, T); W = braid(A)
        print(T, programme, m, 'closes up within %.0e' % error, '| turns of the suns as predicted:', sa == sb, '| crossings:', len(W), '| same braid:', handles(W + inv(braid(B))) == [], flush=True)
    five(12, [(0, 0), (1, 4), (2, 8)], 1e-22); five(24, [(0, 0), (1, 6), (0, 12), (2, 18)], 1e-28)
    undo('p', 5, 1e-22); undo('q3', 6, 1e-25)
