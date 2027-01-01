# Test of Lemma "walls" of the paper at random points, with the formulas as they are printed there (ordinary floating point).
import numpy as np
rng = np.random.default_rng(2027); n = 400000
def theta(f, e, s):  # wall, first and second derivative in phi, for phi >= 0 ; s=+1 upper, -1 lower
    if s > 0:
        D = f*f+1.6*e**(2/3); return 1.5*e/D, -3*e*f/D**2, 1.5*e*(6*f*f-2*1.6*e**(2/3))/D**3
    K = 1.05**3*e; a = (e*f)**.25; N, N1, N2 = .6*f-.2*a, .6-.05*a/f, .0375*a/f**2
    D, D1, D2 = 1+f**3/K, 3*f*f/K, 6*f/K; g = N/D; g1 = (N1-g*D1)/D; g2 = (N2-2*g1*D1-g*D2)/D
    return -(g+.6*e*f*f), -(g1+1.2*e*f), -(g2+1.2*e)
if __name__ != "__main__": n = 1
worst = {}
for turn in range(25 if __name__ == "__main__" else 0):
    e = (3/64)*10**(-rng.uniform(0, 5, n)); r = np.where(rng.uniform(size=n) < .2, 10**(-rng.uniform(0, 4, n)), rng.uniform(0, 1, n)); m = e; e = m*(1+r)
    k = e**(1/3); f = np.where(rng.uniform(size=n) < .5, rng.uniform(1e-4, np.pi/3, n), np.minimum(k*rng.uniform(1e-3, 6, n), np.pi/3))
    m3 = r*m; M = 1+e
    for s in (1, -1):
        p, t1, t2 = theta(f, e, s); d = np.exp(p+1j*f); h = abs(d-1); ok = (h >= .1*k) if s < 0 else (h > 0)
        G = M*(1-np.exp(-3*p))-(m/d+m3)*((d-1)/h**3-d*np.exp(-3*p)+1)                                        # equation (1)
        I = m+m3*abs(d)**2-abs(m+m3*d)**2/M; U = np.sqrt(I)*(m+m3/abs(d)+m*m3/h)
        UL = (m+m3+m*m3)**1.5/np.sqrt(M); ee = (U-UL)/(e*m3*np.sqrt(m/M))
        K = 1+r*(1+m)**2/M*abs(d-m/(1+m))**2; b2 = 2*e*np.exp(-2*p)*np.sqrt(M*K/(1+m))*(ee+.9)/(1+t1**2)      # equation (2), level -9/10
        # rotation: w = omega/beta from zero angular momentum, with alpha = t1 beta
        E = abs(d); cs, sn = np.cos(f), np.sin(f); w = (m3*E*(t1*sn+cs)-r*(1+m)*E*E)/((1+m3)+r*(1+m)*E*E-2*m3*E*cs)
        n0 = G.real-t1*G.imag; n1 = n0+b2*((1+t1**2)*(1+2*w)-t2)
        # scale of Lemma: eps^{1/3} near 0, eps/phi^2 further
        sc = np.minimum(k, e/f**2)
        for nom, v in (('at rest', n0), ('at the level', n1)):
            q = np.where(ok, s*v/sc, 9.); i = q.argmin(); c = (s, nom)
            if c not in worst or q[i] < worst[c][0]: worst[c] = (q[i], e[i], r[i], f[i])
for c, v in worst.items(): print('upper wall' if c[0] > 0 else 'lower wall', c[1], ': minimum %.4g  (eps %.3g rho %.3g phi %.3g)' % v)
