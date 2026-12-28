"""Sixteen motions of three equal stars (G = 1, three masses 1, energy -1, no spin): one for each star that comes (1, 2, 3 or nobody) and each star that leaves (1, 2, 3 or nobody).
motions.json gives, for each of them, the positions and the velocities of the stars 1 and 2 at one moment (the centre of mass is at rest, so the star 3 follows). We solve Newton's
equations from there, towards the past and towards the future, and we write down which star comes, the dance (the star in the middle at each alignment), and which star leaves.
For the motions in which nobody comes, or nobody leaves, there is a periodic dance, and a path which starts very close to it and goes away from it. Backwards in time, this path is an
arrival. These are ordinary computations, not proofs.          python3 motions.py"""
import json, os
import numpy as np
from scipy.integrate import solve_ivp

HERE = os.path.dirname(os.path.abspath(__file__))
MOTIONS = json.load(open(os.path.join(HERE, 'motions.json')))
NEAR = 1.75                       # the dance is read while the lonely star is at distance less than NEAR from the centre of mass


def rhs(t, y):
    """Newton's equations: positions x, y of the three stars, then their velocities."""
    a, b, c = complex(y[0], y[3]), complex(y[1], y[4]), complex(y[2], y[5])
    ab, bc, ca = b - a, c - b, a - c
    ab, bc, ca = ab / abs(ab) ** 3, bc / abs(bc) ** 3, ca / abs(ca) ** 3
    a, b, c = ab - ca, bc - ab, ca - bc
    return [*y[6:], a.real, b.real, c.real, a.imag, b.imag, c.imag]


def gone(t, y):
    """A star is at distance 12 from the centre: we stop there."""
    return 144 - max(y[0] ** 2 + y[3] ** 2, y[1] ** 2 + y[4] ** 2, y[2] ** 2 + y[5] ** 2)


gone.terminal = True


def start(s, sense=1):
    q, v = np.array([complex(s[0], s[1]), complex(s[2], s[3])]), sense * np.array([complex(s[4], s[5]), complex(s[6], s[7])])
    q, v = np.append(q, -q.sum()), np.append(v, -v.sum())
    return np.concatenate([q.real, q.imag, v.real, v.imag])


def area(t, y):
    return (y[1] - y[0]) * (y[5] - y[3]) - (y[2] - y[0]) * (y[4] - y[3])


def go(y, T, **k):
    """Solves Newton's equations during the time T; gives the solution and the alignments (time, star in the middle)."""
    s = solve_ivp(rhs, (0, T), y, method='DOP853', rtol=1e-12, atol=1e-13, events=(area, gone), dense_output=True, **k)
    steps = []
    for t in s.t_events[0]:
        q = s.sol(t)[:3] + 1j * s.sol(t)[3:6]
        steps.append((t, min(range(3), key=lambda i: ((q[(i + 1) % 3] - q[i]) * (q[(i + 2) % 3] - q[i]).conjugate()).real)))
    return s, [x for x in steps if x[0] > 1e-9]


def outside(s):
    """Which star is alone at the end, and at which speed it goes away from the two others. It must be fast enough never to come back."""
    y = s.y[:, -1]
    q, v = y[:3] + 1j * y[3:6], y[6:9] + 1j * y[9:]
    i = int(np.argmax(abs(q)))
    speed = abs(v[i] - (v.sum() - v[i]) / 2)
    assert speed ** 2 / 3 > 2 / (1.5 * abs(q[i])) * 1.05, 'this star would come back'
    return i, speed


def far(s, i):
    """The last time when the star i is at distance less than NEAR from the centre."""
    t = np.linspace(0, s.t[-1], 40000)
    y = s.sol(t)
    return t[np.nonzero(np.hypot(y[i], y[3 + i]) < NEAR)[0][-1]]


def energy(y):
    q = y[:3] + 1j * y[3:6]
    return (y[6:] ** 2).sum() / 2 - sum(1 / abs(q[i] - q[j]) for i, j in ((0, 1), (0, 2), (1, 2)))


def closest(*S):
    return min(abs((s.y[i] - s.y[j]) + 1j * (s.y[3 + i] - s.y[3 + j])).min() for s in S for i, j in ((0, 1), (0, 2), (1, 2)))


if __name__ == '__main__':
    word = lambda w: ''.join(str(i + 1) for _, i in w)
    for m in MOTIONS:
        if 'middle' in m:
            (f, wf), (p, wp) = go(start(m['middle']), 300), go(start(m['middle'], -1), 300)
            k, vk = outside(f)
            j, vj = outside(p)
            Tk, Tj = far(f, k), far(p, j)
            dance = word([x for x in wp if x[0] <= Tj][::-1]) + word([x for x in wf if x[0] <= Tk])
            print(f"{j+1} comes (speed {vj:.2f}), {k+1} leaves (speed {vk:.2f}), closest {closest(f, p):.3f}, energy {energy(f.y[:, 0]):.6f}, dance {dance}", flush=True)
            assert (j + 1, k + 1) == (m['comes'], m['leaves'])
        else:
            r, wr = go(start(m['periodic']), m['period'])
            gap = abs(r.y[:6, -1] - r.y[:6, 0]).max()
            if 'start' not in m:
                print(f"nobody comes, nobody leaves, periodic dance {word(wr)} (it closes up to {gap:.0e}), closest {closest(r):.3f}", flush=True)
                continue
            f, wf = go(start(m['start']), 300)
            k, vk = outside(f)
            w, jump = word([x for x in wf if x[0] <= far(f, k)]), abs(f.y[:6, 0] - r.y[:6, 0]).max()
            if m['leaves'] is None:       # the same path, backwards in time
                print(f"{k+1} comes (speed {vk:.2f}), nobody leaves, dance {w[::-1]}, then {word(wr)[::-1]} for ever (periodic up to {gap:.0e}, joined up to {jump:.0e})", flush=True)
                assert k + 1 == m['comes']
            else:
                print(f"nobody comes, {k+1} leaves (speed {vk:.2f}), dance {word(wr)} since ever, then {w} (periodic up to {gap:.0e}, joined up to {jump:.0e})", flush=True)
                assert k + 1 == m['leaves']
