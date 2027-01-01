// Small inequalities which are used between the walls (0 < eps <= 3/64 (1+rho)). Intervals, bisection. d = e^{p+i phi}, r2 = 1, r = |d-1|,
// delta = pi/3 - phi.
#define NOMAIN
#include "walls.cpp"
static Iv PI3(1.0471975511965974, 1.0471975511965979);
static Iv Tp1(const Iv &f, const Iv &e) {
  Iv k = icbrt(Iv(std::fmax(e.l, 1e-300), e.h));
  if (e.l <= 0) k.l = 0;
  return Iv(TC) * inv(car(f) + Iv(TH) * car(k));
} // theta+/eps
static Iv Tm1(const Iv &f, const Iv &e) {
  Iv q = e * f;
  q.l = std::fmax(q.l, 0.);
  return (Iv(TB) * f - Iv(TA) * sqrt(sqrt(q))) * Iv(TK) * inv(Iv(TK) * e + f * car(f)) + Iv(TP) * car(f);
} // -theta-/eps
static double maj(double x) { return x; }
struct B4 {
  Iv x[4];
};
template <class F> static bool prouve(const char *nom, B4 b, F f, int profmax = 44) {
  long n = 0;
  bool ok = true;
  std::function<void(B4, int)> rec = [&](B4 c, int p) {
    if (!ok) return;
    n++;
    int r = 0;
    try {
      r = f(c);
    } catch (std::exception &) { r = 0; }
    if (r == 1) return;
    if (p >= profmax) {
      ok = false;
      printf("%s : FAIL at [%.6g,%.6g] [%.6g,%.6g] [%.6g,%.6g] [%.6g,%.6g]\n", nom, c.x[0].l, c.x[0].h, c.x[1].l, c.x[1].h, c.x[2].l,
             c.x[2].h, c.x[3].l, c.x[3].h);
      return;
    }
    int i = 0;
    double w = -1;
    for (int q = 0; q < 4; q++) {
      double t = (c.x[q].h - c.x[q].l) / (b.x[q].h - b.x[q].l + 1e-300);
      if (b.x[q].h > b.x[q].l && t > w) {
        w = t;
        i = q;
      }
    }
    double m = mid(c.x[i]);
    B4 u = c, v = c;
    u.x[i].h = m;
    v.x[i].l = m;
    rec(u, p + 1);
    rec(v, p + 1);
  };
  rec(b, 0);
  printf("%-60s %s (%ld boxes)\n", nom, ok ? "true" : "NOT PROVED", n);
  fflush(stdout);
  return ok;
}
// forces divided by the mass: G3 = radial F3 / m, G2 = radial F2 / m3
// we show F_r <= 0.6 |F_t| : G3 = F3r/m - 0.6 t3 , t3 = sin(phi)(1/r^3 - 1) ; G2 = F2r/m3 - 0.6 t2 , t2 = e^p sin(phi)(1/r^3 - e^{-3p})
static Iv G3(const Iv &p, const Iv &f) {
  Iv ep = mono(p, 0), em = mono(-2. * p, 0), c = deco(f, 0), sn = f * deco(f, 1);
  Iv r2 = car(ep - Iv(1.)) + 2. * ep * (1. - c);
  Iv r = sqrt(r2);
  Iv i3 = inv(r * r2);
  return em - c + .6 * sn - (ep - c + .6 * sn) * i3;
}
static Iv G2(const Iv &p, const Iv &f) {
  Iv ep = mono(p, 0), em = mono(-2. * p, 0), c = deco(f, 0);
  Iv r2 = car(ep - Iv(1.)) + 2. * ep * (1. - c);
  Iv r = sqrt(r2);
  Iv i3 = inv(r * r2), sn = f * deco(f, 1);
  return 1. - em * c + .6 * em * sn + (ep * c - Iv(1.) - .6 * ep * sn) * i3;
}
typedef Du<2> D2;
static D2 f2(const D2 &x, int j, int dj) {
  D2 r;
  r.v = mono(x.v, j);
  Iv t = mono(x.v, dj);
  for (int i = 0; i < 2; i++) r.d[i] = t * x.d[i];
  return r;
}
static D2 cos2(const D2 &x) {
  D2 r;
  r.v = deco(x.v, 0);
  Iv t = -(x.v * deco(x.v, 1));
  for (int i = 0; i < 2; i++) r.d[i] = t * x.d[i];
  return r;
}
static void grad(const Iv &p, const Iv &f, Iv &g3p, Iv &g3f, Iv &g2p, Iv &g2f) {
  D2 P(p), Q(f);
  P.d[0] = Iv(1.);
  Q.d[1] = Iv(1.);
  D2 ep = f2(P, 0, 0), em = f2(-2. * P, 0, 0), c = cos2(Q);
  D2 r2 = car(ep - D2(1.)) + 2. * ep * (1. - c);
  D2 r = sqrt(r2);
  D2 i3 = inv(r * r2);
  D2 sn;
  {
    sn.v = Q.v * deco(Q.v, 1);
    Iv t = deco(Q.v, 0);
    for (int i = 0; i < 2; i++) sn.d[i] = t * Q.d[i];
  }
  D2 a = em - c + .6 * sn - (ep - c + .6 * sn) * i3, b = 1. - em * c + .6 * em * sn + (ep * c - D2(1.) - .6 * ep * sn) * i3;
  g3p = a.d[0];
  g3f = a.d[1];
  g2p = b.d[0];
  g2f = b.d[1];
}
// level e = (u - u_L)/eps at the point p = eps P
static Iv niv(const Iv &e, const Iv &ro, const Iv &f, const Iv &P, Iv &KK, Iv &M, Iv &m, Iv &XA) {
  Iv mu = inv(1. + ro);
  m = e * mu;
  Iv m3 = ro * m;
  M = 1. + m + m3;
  Iv p = e * P;
  Iv ep = mono(p, 0), c = deco(f, 0);
  Iv r2 = car(ep - Iv(1.)) + 2. * ep * (1. - c);
  r2.l = std::fmax(r2.l, 0.);
  Iv ir = inv(sqrt(r2));
  Iv t2 = 2. * p;
  Iv a = 2. * P * mono(t2, 1) + mu * (r2 - Iv(1.)), b = -(P * mono(-p, 1)) + mu * (ir - Iv(1.));
  Iv Q = 4. * mono(t2, 2) + 2. * mono(-p, 2);
  Iv W0 = 1. + ro * (1. + m), XL = W0 * sqrt(W0);
  XA = sqrt(W0 + ro * e * a) * (W0 + ro * e * b);
  Iv cc = m * inv(1. + m), kM = ro * car(1. + m) * inv(M);
  Iv dr = ep * c, di2 = car(ep) * (1. - car(c));
  KK = 1. + kM * (car(dr - cc) + di2);
  return (car(W0) * (e * car(P) * Q + mu * (r2 - Iv(3.) + 2. * ir)) + W0 * ro * e * b * (2. * a + b) + car(ro) * car(e) * a * car(b)) *
         inv(XA + XL);
}
static double cnsd(double) { return .9; }
int main() {
  fesetround(FE_UPWARD);
  const double EM = .09376;
  bool tout_ = true;
  // 1. radial force against torque: delta = x0, eps = delta y, y <= 1/3.2
  B4 b;
  b.x[0] = Iv(0, .6);
  b.x[1] = Iv(0, .3126);
  b.x[2] = Iv(0, 1);
  b.x[3] = Iv(0, 0);
  tout_ &= prouve("1. F_r <= 0.6 |F_t| for the bodies 2 and 3, phi >= .447", b, [&](const B4 &c) -> int {
    Iv dl = c.x[0], y = c.x[1], e = dl * y;
    if (e.l > EM) return 1;
    Iv f = PI3 - dl;
    Iv a = Tp1(f, e) * y, q = Tm1(f, e) * y;
    Iv s(-q.h, a.h);
    if (dl.l > .01) {
      double w = s.h - s.l;
      Iv s1(s.l + w * c.x[2].l, s.l + w * c.x[2].h);
      Iv p = s1 * dl;
      return G3(p, f).h < 0 && G2(p, f).h < 0;
    }
    Iv ff(PI3.l - dl.h, PI3.h), p = s * Iv(0, dl.h);
    Iv g3p, g3f, g2p, g2f;
    grad(p, ff, g3p, g3f, g2p, g2f);
    return (s * g3p - g3f).h < 0 && (s * g2p - g2f).h < 0;
  });
  // 2. between the walls, 0 <= phi <= pi/3 - 2.28 eps : r23 < min(r2,r3), that is |p| < log(2 cos phi)
  b.x[0] = Iv(0, 1.0472);
  b.x[1] = Iv(0, 1 / 2.28);
  b.x[2] = Iv(0, 0);
  tout_ &= prouve("2. r23 is the smallest side", b, [&](const B4 &c) -> int {
    Iv dl = c.x[0], y = c.x[1], e = dl * y;
    if (e.l > EM) return 1;
    e.h = std::fmin(e.h, EM);
    Iv f = PI3 - dl;
    f.l = std::fmax(f.l, 0.);
    if (dl.h < .05) {
      Iv a = Tp1(f, e) * y, q = Tm1(f, e) * y;
      return a.h < 1.5 && q.h < 1.5;
    } // log(2cos(pi/3-d)) >= d tan(pi/3-d) >= 1.5 d for d <= .05
    Iv tp = thp(f, Iv(std::fmax(e.l, 1e-300), e.h));
    if (e.l <= 0) tp.l = 0;
    tp.h = std::fmin(tp.h, .9376 * icbrt(Iv(1e-300, e.h)).h);
    Iv q = (f.l > .02 ? Tm1(f, e) * e : Iv(-1, std::fmax(0., (Iv(TB) * f + Iv(TP) * e * car(f)).h)));
    double t = std::fmax(tp.h, q.h);
    if (t <= 0) return 1;
    if (t > 1.4) return 0;
    return mono(Iv(t), 0).h < (2. * deco(f, 0)).l;
  });
  // 3. radial speeds (lower bounds of sigma and of sigma + alpha) for phi >= .447
  auto qmax = [&](const Iv &e, const Iv &ro, const Iv &f, const Iv &P, Iv &KK, Iv &M, Iv &m, Iv &sl) -> double {
    Iv XA;
    Iv n = niv(e, ro, f, P, KK, M, m, XA);
    double c = cnsd(e.l);
    Iv q2 = 2. * mono(-2. * e * P, 0) * sqrt(M * KK * inv(1. + m)) * e * (n + Iv(c));
    Iv W0 = 1. + ro * (1. + m);
    Iv Xl = W0 * sqrt(W0) - ro * e * Iv(c);
    Iv i4 = inv(sqrt(sqrt(M))), k34 = inv(sqrt(KK) * sqrt(sqrt(KK)));
    Iv m34 = sqrt(1. + m) * sqrt(sqrt(1. + m));
    sl = sqrt(Iv(2.)) * m34 * i4 * sqrt(Xl) * k34;
    return std::fmax(q2.h, 0.);
  };
  b.x[0] = Iv(0, EM);
  b.x[1] = Iv(0, 1);
  b.x[2] = Iv(.447, 1.0472);
  b.x[3] = Iv(0, 1);
  tout_ &= prouve("3. sigma > .65 and (sigma+alpha) e^{3p/2} > .65", b, [&](const B4 &c) -> int {
    Iv e = c.x[0], ro = c.x[1], f = c.x[2];
    if (e.l > .046875 * (1 + ro.h)) return 1;
    Iv a = Tp1(f, e), q = Tm1(f, e);
    Iv P = Iv(-q.h, a.h);
    double w = P.h - P.l;
    Iv PP(P.l + w * c.x[3].l, P.l + w * c.x[3].h);
    Iv K, M, m, s;
    double q2 = qmax(e, ro, f, PP, K, M, m, s);
    Iv Q = sqrt(Iv(0, q2)); // sigma = sigma_l - kM Re(conj(d-c) d q)/K ; sigma+alpha = sigma_l + Re(q) - ...
    Iv ep = mono(e * PP, 0), cf = deco(f, 0);
    Iv cc = m * inv(1. + m), kM = ro * car(1. + m) * inv(M);
    Iv nd = sqrt(car(ep * cf - cc) + car(ep) * (1. - car(cf)));
    Iv k1 = kM * nd * ep * inv(K); // |k1 vector|; for sigma+alpha: |1 - kM conj(d-c)d/K| = |1 + kM conj(d-c)(-c)|/K <= (1 + kM c nd)/K
    Iv k2 = (1. + kM * cc * nd) * inv(K);
    return (s - k1 * Q).l > .65 && ((s - k2 * Q) * mono(1.5 * e * PP, 0)).l > .65;
  });
  b.x[0] = Iv(0, EM);
  b.x[1] = Iv(0, 0);
  b.x[2] = Iv(.4, 1.0472);
  b.x[3] = Iv(0, 0);
  tout_ &= prouve("4. slope of the lower wall, distance between the walls <= .65, -theta- <= .16, theta+ <= .29", b, [&](const B4 &c) -> int {
    Iv e = c.x[0], f = c.x[2];
    Iv q = e * f;
    q.l = std::fmax(q.l, 0.);
    Iv g = sqrt(sqrt(q)); // psi = -theta-/eps = N K/(K e + f^3) + P f^2 , N = B f - A (e f)^{1/4}
    Iv f2 = car(f), f3 = f * f2, Kv(TK);
    Iv N = Iv(TB) * f - Iv(TA) * g, Np = Iv(TB) - .25 * Iv(TA) * g * inv(f);
    Iv i = inv(Kv * e + f3);
    Iv d = Kv * (Np * i - 3. * N * f2 * car(i)) + 2. * Iv(TP) * f;
    Iv psi = N * Kv * i + Iv(TP) * f2;
    if (!(d.h < 1.3)) return 0; /* theta-' = -eps d >= -1.3 eps */
    if (!((-d).h < (2. * psi * inv(f)).l)) return 0;
    return (e * (Tp1(f, e) + psi)).h < .65 && (e * psi).h < .16 && (e * Tp1(f, e)).h < .29;
  });
  b.x[0] = Iv(0, .1);
  b.x[1] = Iv(-1, 1);
  b.x[2] = Iv(0, 0);
  b.x[3] = Iv(0, 0); // w = x0, p = w s, delta = w (1-|s|)
  tout_ &= prouve("5. |F| <= 3 w for |p| <= .02, 0 <= pi/3 - phi <= .1", b, [&](const B4 &c) -> int {
    Iv w = c.x[0], s = c.x[1];
    if ((s.l > 0 && s.l * w.l > .02) || (s.h < 0 && -s.h * w.l > .02)) return 1;
    Iv as = s.l >= 0 ? s : s.h <= 0 ? -s : Iv(0, std::fmax(-s.l, s.h));
    Iv t = 1. - as;
    Iv SA(0.), SB(0.);
    const int NQ = 32;
    for (int j = 0; j < NQ; j++) {
      Iv h = Iv(double(j), double(j + 1)) * Iv(w.l, w.h) * inv(Iv(double(NQ)));
      Iv P = s * h, f = PI3 - t * h; // F/w = mean on the segment of (s d/dp - t d/dphi) F
      D2 pp(P), q(f);
      pp.d[0] = Iv(1.);
      q.d[1] = Iv(1.);
      D2 ep = f2(pp, 0, 0), em = f2(-3. * pp, 0, 0), co = cos2(q), sn;
      {
        sn.v = q.v * deco(q.v, 1);
        Iv g = deco(q.v, 0);
        for (int i = 0; i < 2; i++) sn.d[i] = g * q.d[i];
      }
      D2 dr = ep * co, di = ep * sn;
      D2 r2 = car(dr - D2(1.)) + car(di);
      D2 i3 = inv(r2 * sqrt(r2));
      D2 a = dr * em - D2(1.) - (dr - D2(1.)) * i3, b2 = di * em - di * i3;
      SA = SA + s * a.d[0] - t * a.d[1];
      SB = SB + s * b2.d[0] - t * b2.d[1];
    }
    Iv A = SA * inv(Iv(double(NQ))), B = SB * inv(Iv(double(NQ)));
    return (car(A) + car(B)).h < 9.;
  });
  printf("%s\n", tout_ ? "EVERYTHING IS TRUE" : "SOME CASES ARE MISSING");
}
