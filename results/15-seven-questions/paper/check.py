# The brake orbit of Theorem 1, by an ordinary computation (no proof, no error bounds). Masses 8, 12, 15 and G = 1.
#   python3 check.py        about one minute; needs mpmath, and gmpy2 for speed
# It releases the three bodies from rest, follows them until the time P with Taylor series, prints what is left of the
# velocities, then differentiates the motion with respect to its start and prints the multipliers of the periodic orbit.
from operator import mul
from mpmath import mp, matrix, eig, nstr, mpf
try:
    import gmpy2; gmpy2.get_context().precision = 170; num = gmpy2.mpfr
except ImportError:
    mp.prec = 170; num = mpf
mp.prec = 170
M1, M2, M3 = 8, 12, 15
# body 1 at (0,0), body 2 at (1,0), body 3 at (X3,Y3), all at rest; they are at rest again at the time P
X3 = num('-0.713400890599290884626062550000557651458502539')
Y3 = num('0.195259568132950052192485064048228799132585486')
P  = num('0.671889128259506802134846121324489873618998794')
ORDER, TOL = 30, num('1e-34')

def series(z):
    """Taylor coefficients of A = q3-q1 and B = q2-q1; z = (A, B, A', B')"""
    c = [[z[i]] for i in range(8)]                       # Ax Ay Bx By, then their derivatives
    d = [[c[0][0]], [c[1][0]], [c[2][0]], [c[3][0]], [c[2][0]-c[0][0]], [c[3][0]-c[1][0]]]   # A, B, B-A
    s, u = [[], [], []], [[], [], []]                    # squared distances, and their powers -3/2
    for n in range(ORDER):
        f = []
        for k in range(3):
            x, y = d[2*k], d[2*k+1]
            s[k].append(sum(map(mul, x, reversed(x)))+sum(map(mul, y, reversed(y))))
            if n == 0: u[k].append(1/(s[k][0]*(s[k][0]**num('0.5'))))
            else: u[k].append(sum((-(num(3)*j)/2-(n-j))*s[k][j]*u[k][n-j] for j in range(1, n+1))/(n*s[k][0]))
            f.append((sum(map(mul, x, reversed(u[k]))), sum(map(mul, y, reversed(u[k])))))
        for e in range(2):
            a, b, w = f[0][e], f[1][e], f[2][e]
            c[4+e].append((-(M1+M3)*a-M2*b+M2*w)/(n+1))
            c[6+e].append((-(M1+M2)*b-M3*a-M3*w)/(n+1))
        for i in range(4): c[i].append(c[4+i][n]/(n+1)); d[i].append(c[i][n+1])
        for e in range(2): d[4+e].append(c[2+e][n+1]-c[e][n+1])
    return c, min(s[0][0], s[1][0], s[2][0])

def flow(z, T):
    t, steps, near = num(0), 0, num(9)
    while t < T:
        c, r2 = series(z); near = min(near, r2)
        g = max(abs(c[i][ORDER]) for i in range(8))
        h = min((TOL*max(abs(v) for v in z)/g)**(num(1)/ORDER), T-t)
        z = [sum(v*h**k for k, v in enumerate(c[i])) for i in range(8)]
        t += h; steps += 1
    return z, steps, near

if __name__ == '__main__':
    z0 = [X3, Y3, num(1), num(0), num(0), num(0), num(0), num(0)]
    z1, steps, near = flow(z0, P)
    show = lambda v, n=12: nstr(mpf(str(v)), n)
    print('steps:', steps, '  smallest distance met:', show(near**num('0.5'), 4))
    print('velocities at the time P:', [show(v, 3) for v in z1[4:]])
    print('triangle at the time P: q3-q1 =', show(z1[0]), show(z1[1]), '  q2-q1 =', show(z1[2]), show(z1[3]))
    e, D = num('1e-16'), matrix(8, 8)
    for j in range(8):
        p, m = list(z0), list(z0); p[j] += e; m[j] -= e
        a, b = flow(p, P)[0], flow(m, P)[0]
        for i in range(8): D[i, j] = mpf(str((a[i]-b[i])/(2*e)))
    R = matrix(8, 8)
    for i in range(8): R[i, i] = 1 if i < 4 else -1
    L = eig(R*(D**-1)*R*D, left=False, right=False)
    L = sorted(L, key=lambda x: (x.real, x.imag))
    print('multipliers (the four values close to 1 are the trivial ones):')
    for x in L: print('   ', nstr(x.real, 12), nstr(x.imag, 12), '  modulus', nstr(abs(x), 12))
