"""Three stars which arrive with three given velocities, and leave with the same velocities, turned by a chosen angle.
starts.json gives, for 22 angles, the positions and the velocities of the stars at one moment of the meeting. From there we solve Newton's equations (G = 1),
towards the future and towards the past, and we compare the velocities, very far away, with those which were wanted.   python3 turn.py"""
import json, os
import numpy as np
from scipy.integrate import solve_ivp

HERE = os.path.dirname(os.path.abspath(__file__))
S = json.load(open(os.path.join(HERE, 'starts.json')))
M = np.array(S['masses'])
A = np.array([complex(*v) for v in S['velocities']])          # the velocities of arrival


def acceleration(q):
    a = np.zeros(3, complex)
    for i in range(3):
        for j in range(3):
            if i != j:
                a[i] += M[j] * (q[j] - q[i]) / abs(q[j] - q[i]) ** 3
    return a


def rhs(t, y):
    q, v = y[:3] + 1j * y[3:6], y[6:9] + 1j * y[9:]
    a = acceleration(q)
    return np.concatenate([v.real, v.imag, a.real, a.imag])


def start(y):
    """y : positions, then velocities, of the stars 0 and 2 measured from the star 1; we put the centre of mass at rest."""
    q = np.array([complex(y[0], y[1]), 0, complex(y[2], y[3])])
    v = np.array([complex(y[4], y[5]), 0, complex(y[6], y[7])])
    return q - (M * q).sum() / M.sum(), v - (M * v).sum() / M.sum()


def go(q, v, T=1e7, **k):
    s = solve_ivp(rhs, (0, T), np.concatenate([q.real, q.imag, v.real, v.imag]), method='DOP853', rtol=1e-12, atol=1e-13, **k)
    y = s.y[:, -1]
    q, v = y[:3] + 1j * y[3:6], y[6:9] + 1j * y[9:]
    return s, v + T * acceleration(q)                          # the velocity at infinity, up to a term in log T / T^2


if __name__ == '__main__':
    print('masses', M, '   wanted velocities of arrival', np.round(A, 4))
    print('angle   error on the arrival   error on the departure   smallest distance   energy')
    for angle, y in sorted(S['starts'].items(), key=lambda t: int(t[0])):
        q, v = start(y)
        f, out = go(q, v)
        p, back = go(q, -v)
        Q = np.concatenate([f.y[:3] + 1j * f.y[3:6], p.y[:3] + 1j * p.y[3:6]], axis=1)
        near = min(abs(Q[i] - Q[j]).min() for i, j in ((0, 1), (0, 2), (1, 2)))
        h = (M * abs(v) ** 2).sum() / 2 - sum(M[i] * M[j] / abs(q[i] - q[j]) for i, j in ((0, 1), (0, 2), (1, 2)))
        print(f"{angle:>4}°        {abs(-back - A).max():.1e}                 {abs(out - A * np.exp(1j * np.radians(int(angle)))).max():.1e}"
              f"               {near:.4f}          {h:.6f}", flush=True)
