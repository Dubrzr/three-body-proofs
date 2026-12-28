"""Three stars on the same road, with the same timetable.

1. The figure eight, with three equal stars: each one passes everywhere as the first one did, a third of a lap later.
2. The same start, with one star a little heavier: the common road falls apart.
3. A search. For the masses 1, 1, M the computer looks for the closed road and the delays which come closest to Newton's law, starting from circles,
   from the figure eight and from random roads. The defect is the size of the error in Newton's law, compared with the accelerations themselves.
   The theorem says that the defect can be 0 only when M = 1.
Needs numpy and scipy. About two minutes."""
import numpy as np
from scipy.integrate import solve_ivp
from scipy.optimize import least_squares

# the figure eight (Chenciner, Montgomery, Simo): positions and velocities of three bodies of mass 1
EIGHT = np.array([0.97000436, -0.24308753, -0.97000436, 0.24308753, 0, 0, 0.466203685, 0.43236573, 0.466203685, 0.43236573, -0.93240737, -0.86473146])
LAP = 6.32591398


def newton(t, y, m):
    q = y[:6].reshape(3, 2)
    a = np.zeros((3, 2))
    for i in range(3):
        for j in range(3):
            if i != j:
                d = q[j] - q[i]
                a[i] += m[j] * d / np.dot(d, d) ** 1.5
    return np.concatenate([y[6:], a.ravel()])


def run(m, t1, y0=EIGHT):
    y0 = y0.copy()
    for k in (0, 1, 6, 7):                                                # the centre of mass is at rest, at the centre
        y0[k:(6 if k < 6 else 12):2] -= np.dot(m, y0[k:(6 if k < 6 else 12):2]) / sum(m)
    return solve_ivp(newton, (0, t1), y0, method='DOP853', rtol=1e-11, atol=1e-12, args=(m,), dense_output=True).sol


def road_distance(sol, body, t, road):
    """distance from a body to the road (a polygon with many corners)"""
    p = sol(t)[2 * body:2 * body + 2].T
    return np.array([np.min(np.hypot(*(road - x).T)) for x in p])


def forces(q, m):
    """q[i, t] complex positions of the three bodies; accelerations given by Newton's law"""
    a = np.zeros_like(q)
    for i in range(3):
        for j in range(3):
            if i != j:
                d = q[j] - q[i]
                a[i] += m[j] * d / np.abs(d) ** 3
    return a


def search(m, starts, K=9, N=120, seed=0):
    """the closed road (Fourier series with 2K+1 terms) and the delays which come closest to Newton's law; period 2 pi"""
    k = np.arange(-K, K + 1)
    t = np.arange(N) * 2 * np.pi / N
    E = np.exp(1j * np.outer(k, t))

    def unpack(x):
        return x[:2 * K + 1] + 1j * x[2 * K + 1:4 * K + 2], np.array([0, x[-2], x[-1]])

    def error(x):
        c, lag = unpack(x)
        q = np.array([(c * np.exp(1j * k * l)) @ E for l in lag])
        acc = np.array([(-k ** 2 * c * np.exp(1j * k * l)) @ E for l in lag])
        size = np.sqrt(np.mean(np.abs(acc) ** 2))
        e = (acc - forces(q, m)) / size / np.sqrt(3 * N)
        return np.concatenate([e.real.ravel(), e.imag.ravel()])

    best = (9, None)
    for x0 in starts(K):
        try:
            r = least_squares(error, x0, method='trf', max_nfev=250)
        except ValueError:
            continue
        d = np.sqrt(2 * r.cost)
        if d < best[0]:
            best = (d, r.x)
    return best


def starts(K, seed=1):
    rng = np.random.default_rng(seed)
    k = np.arange(-K, K + 1)
    out = []
    c = np.zeros(2 * K + 1, complex); c[K + 1] = 3 ** (-1 / 6)            # a circle
    out.append(np.concatenate([c.real, c.imag, [2 * np.pi / 3, 4 * np.pi / 3]]))
    sol = run([1, 1, 1], LAP)                                             # the figure eight
    t = np.arange(256) * LAP / 256
    q = sol(t)[0] + 1j * sol(t)[1]
    f = np.fft.fft(q) / 256 * (2 * np.pi / LAP) ** (2 / 3)
    c = np.array([f[j % 256] for j in k])
    s = 1 if np.abs(sol(LAP / 3)[0] - EIGHT[2]) + np.abs(sol(LAP / 3)[1] - EIGHT[3]) < 1e-3 else 2
    out.append(np.concatenate([c.real, c.imag, [s * 2 * np.pi / 3, (3 - s) * 2 * np.pi / 3]]))
    for _ in range(4):                                                    # random roads
        c = (rng.normal(size=2 * K + 1) + 1j * rng.normal(size=2 * K + 1)) * np.exp(-0.9 * np.abs(k)); c[K] = 0
        out.append(np.concatenate([c.real, c.imag, rng.uniform(0.5, 5.8, 2)]))
    return out


if __name__ == '__main__':
    sol = run([1, 1, 1], 2 * LAP)
    t = np.linspace(0, LAP, 400)
    third = min((np.max(np.abs(sol(t)[2 * b:2 * b + 2] - sol(t + s * LAP / 3)[0:2])), b, s) for b in (1, 2) for s in (1, 2))
    print(f'1. three equal stars on the figure eight: star {third[1] + 1} is where star 1 will be after {third[2]}/3 of a lap, up to {third[0]:.0e}')
    road = sol(np.linspace(0, LAP, 4000))[0:2].T
    print('2. the same start, with the third star heavier. Largest distance to the road during the first 1, 2 and 3 laps (the road is 2.2 wide):')
    for extra in (0, 0.01, 0.05, 0.2):
        s = run([1, 1, 1 + extra], 3 * LAP)
        far = [max(np.max(road_distance(s, b, np.linspace(0, n * LAP, 300 * n), road)) for b in range(3)) for n in (1, 2, 3)]
        print(f'   {100 * extra:4.0f} % heavier: ' + '  '.join(f'{x:.3f}' for x in far))
    print('3. the best closed road for the masses 1, 1, M: smallest defect found in Newton\'s law')
    for M in (0.5, 0.8, 0.9, 0.95, 0.99, 1, 1.01, 1.05, 1.1, 1.25, 1.5):
        d, _ = search([1, 1, M], starts)
        print(f'   M = {M:4.2f}: {100 * d:9.5f} %', flush=True)
