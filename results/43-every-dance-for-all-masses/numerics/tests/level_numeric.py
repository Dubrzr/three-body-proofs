# Numerical test of the lemma "level": the worst case of the differential inequality, for many masses (ordinary floating point, formulas of the paper).
import numpy as np
from walls_random import theta
def quantities(p, f, m, r):
    m3 = r*m; M = 1+m+m3; e = m+m3; d = np.exp(p+1j*f); h = abs(d-1)
    I = m+m3*abs(d)**2-abs(m+m3*d)**2/M; U = np.sqrt(I)*(m+m3/abs(d)+m*m3/h); UL = (m+m3+m*m3)**1.5/np.sqrt(M); un = e*m3*np.sqrt(m/M)
    K = 1+r*(1+m)**2/M*abs(d-m/(1+m))**2
    return (U-UL)/un, I, UL, un, 2*e*np.exp(-2*p)*np.sqrt(M*K/(1+m))
mini = 9
for e in (3/32)*10**np.linspace(-6, 0, 25):
    for r in (1e-3, .1, .3, .6, 1.):
        m = e/(1+r)
        if m > 3/64*1.0001: continue
        f0 = min(.45, e**(1/3)); lam = -.9; N = 600
        for n in range(N):
            f = f0*(1-(n+.5)/N); a = theta(f, e, -1)[0]; b = theta(f, e, 1)[0]; p = np.linspace(a, b, 120)[1:-1]
            E, I, UL, un, q = quantities(p, f, m, r); v = np.sqrt(2*(UL+lam*un)); s0 = v*I**-.75          # lambda' = s0 (e-lambda)
            lam += f0/N*np.min(s0*np.sqrt(np.maximum(E-lam, 0))/np.sqrt(q))
        a = theta(np.pi/3, e, -1)[0]; b = theta(np.pi/3, e, 1)[0]; target = quantities(np.linspace(a, b, 400), np.pi/3, m, r)[0].max()
        if (lam-target)*e**(1/3) < mini: mini = (lam-target)*e**(1/3); arg = (e, r, lam, target)
print('smallest (level at phi=0 - potential at pi/3)*eps^(1/3): %.4f at eps %.3g rho %.3g (level %.3f, potential %.3f)' % ((mini,)+arg))
