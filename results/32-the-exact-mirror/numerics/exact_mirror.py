"""Three stars of different masses which leave as the exact mirror image of their arrival.
starts.json gives, for two triples of masses and for four directions of the line L, the places of the stars on L at the time 0, and their velocities, which are at right angles to L.
From there we solve Newton's equations (G = 1) towards the future and towards the past, very far away, and we compare the velocities at the two ends: the departure should be the image of the
arrival in the mirror which is perpendicular to L.   python3 exact_mirror.py   (numpy, scipy; a few seconds)"""
import json, os
import numpy as np
from scipy.integrate import solve_ivp

HERE = os.path.dirname(os.path.abspath(__file__))
S = json.load(open(os.path.join(HERE, 'starts.json')))


def go(m, q, v, T=1e7, **k):
    """Newton's equations for the masses m, from the places q and the velocities v (complex numbers), until the time T."""
    def rhs(t, y):
        q, v = y[:3] + 1j * y[3:6], y[6:9] + 1j * y[9:]
        a = np.zeros(3, complex)
        for i in range(3):
            for j in range(3):
                if i != j:
                    a[i] += m[j] * (q[j] - q[i]) / abs(q[j] - q[i]) ** 3
        return np.concatenate([v.real, v.imag, a.real, a.imag])
    return solve_ivp(rhs, (0, T), np.concatenate([q.real, q.imag, v.real, v.imag]), method='DOP853', rtol=1e-12, atol=1e-13, **k)


def start(m, s, line):
    """The stars 0 and 2 are at the distances s[0] and s[1] from the star 1, along L; their velocities with respect to the star 1 are s[2] and s[3], across L. The centre of mass is at rest."""
    e = np.exp(1j * np.radians(line))
    q, v = np.array([s[0], 0, s[1]]) * e, 1j * np.array([s[2], 0, s[3]]) * e
    return q - (m * q).sum() / m.sum(), v - (m * v).sum() / m.sum()


def image(z, line):
    """The image of the points z in the mirror which is perpendicular to L."""
    return -np.conj(z * np.exp(-1j * np.radians(line))) * np.exp(1j * np.radians(line))


if __name__ == '__main__':
    for c in S['sets']:
        m, A = np.array(c['masses'], float), np.array([complex(*v) for v in c['arrival']])
        for p in c['mirrors']:
            q, v = start(m, p['start'], p['line'])
            f, b = go(m, q, v).y[:, -1], go(m, q, -v).y[:, -1]
            after, before = f[6:9] + 1j * f[9:], -(b[6:9] + 1j * b[9:])
            size = np.sqrt((m * abs(before) ** 2).sum())
            print('masses %s, line %3d degrees: departure - image of the arrival = %.0e   arrival - triangle which was wanted = %.0e' % (
                c['masses'], p['line'], abs(after - image(before, p['line'])).max() / size, abs(before / size - A / np.sqrt((m * abs(A) ** 2).sum())).max()))
