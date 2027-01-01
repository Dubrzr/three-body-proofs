# Random test of the small inequalities used in the proof of the lemmas "angle" and "tiny" (ordinary floating point).
import numpy as np
from walls_random import theta
rng = np.random.default_rng(7); n = 2000000
m = (3/64)*rng.uniform(0, 1, n)**2; r = rng.uniform(0, 1, n); e = m*(1+r); m3 = r*m; M = 1+e
def point(f):
    a, b = theta(f, e, -1)[0], theta(f, e, 1)[0]; p = a+(b-a)*rng.uniform(0, 1, n); return p, a, b
# 1. 0 <= phi <= pi/3 - 2.28 eps : r23 < r2, r3
f = np.maximum(rng.uniform(0, 1, n)*(np.pi/3-2.28*e), 1e-9); p, a, b = point(f); d = np.exp(p+1j*f); h = abs(d-1)
print('1. max r23/min(r2,r3) = %.6f' % (h/np.minimum(1, abs(d))).max())
# 2. 9/20 <= phi <= pi/3 - 3.2 eps : radial force against torque, radial speeds, width, derivative of the lower wall
f = .45+rng.uniform(0, 1, n)*np.maximum(np.pi/3-3.2*e-.45, 0); p, a, b = point(f); d = np.exp(p+1j*f); h = abs(d-1); q = abs(d)
Fr3 = (1/q**3*d+(1-d)/h**3-1)/1                       # F3/m2, with |x2| = 1, x2 = 1, x3 = d
f3 = (np.conj(d/q)*Fr3).real; t3 = abs(np.sin(f)*q*(1/h**3-1))/q      # radial part, |torque|/r
Fr2 = (1+(d-1)/h**3-d/q**3); f2 = Fr2.real; t2 = abs(np.sin(f)*q*(1/h**3-1/q**3))
print('2. max F^r r/|L.| : body 3 %.3f, body 2 %.3f (needed: < 0.6)' % ((f3/t3).max(), (f2/t2).max()))
print('   width of the region %.3f (< .65), -theta_- <= %.3f (.16), theta_+ <= %.3f (.29)' % ((b-a).max(), (-a).max(), b.max()))
# 3. radial speeds at any level between -9/10 and the potential, any direction of the shape velocity
I = m+m3*q**2-abs(m+m3*d)**2/M; U = np.sqrt(I)*(m+m3/q+m*m3/h); UL = (m+m3+m*m3)**1.5/np.sqrt(M); un = e*m3*np.sqrt(m/M); E = (U-UL)/un
lam = -.9+(E+.9)*rng.uniform(0, 1, n); K = 1+r*(1+m)**2/M*abs(d-m/(1+m))**2; w2 = 2*e*np.exp(-2*p)*np.sqrt(M*K/(1+m))*(E-lam); u = rng.uniform(0, 2*np.pi, n); al, be = np.sqrt(w2)*np.cos(u), np.sqrt(w2)*np.sin(u)
v = np.sqrt(2*(UL+lam*un)); # S = <x,x'> = I^{1/4} v (time s, |x2| = 1) = I sigma + m3[q^2 al(1-m3/M) - (m/M) Re(d(al+i be))]
S = I**.25*v; sig = (S-m3*(q**2*al*(1-m3/M)-(m/M)*(d*(al+1j*be)).real))/I
print('3. min sigma/sqrt(M) = %.3f, min (sigma+alpha) e^{3p/2}/sqrt(M) = %.3f (needed: > 0.6)' % ((sig/np.sqrt(M)).min(), ((sig+al)*np.exp(1.5*p)/np.sqrt(M)).min()))
# 4. |F| <= 3 w near the equilateral triangle
p = rng.uniform(-.02, .02, n); g = rng.uniform(0, .1, n); d = np.exp(p+1j*(np.pi/3-g)); h = abs(d-1); q = abs(d); w = abs(p)+g
print('4. max |F3|/(m2 w) = %.3f, |F2|/(m3 w) = %.3f (needed: < 3)' % ((abs(d/q**3+(1-d)/h**3-1)/w).max(), (abs(1+(d-1)/h**3-d/q**3)/w).max()))
