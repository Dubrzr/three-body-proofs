// Lemma 5 of the paper. At an instant t0: Z = (x3/x2 - 1)/kappa = (1/10) e^{i psi}, d|Z|/dt = 0, |Z|'' >= 0, level >= nu_L - CN eps,
// between the walls (0 <= psi, by symmetry). Then, if we follow the time in the sense where psi increases, the orbit goes strictly below
// the lower wall, with |Z| < 0.36 until then. Relative motion = Kepler + a small force (bounded by Gronwall's inequality); centre of mass
// of the bodies 2 and 3: X.
#define NOMAIN
#include "walls.cpp"
static Iv icos(const Iv &x) { // |x| <= 2.2, centred form
  auto pt = [](double t) -> Iv {
    Iv T2 = car(Iv(t)), p(1.), s(0.);
    double f = 1;
    for (int k = 0; k <= 14; k++) {
      Iv c = inv(Iv(f));
      s = k % 2 ? s - c * p : s + c * p;
      p = p * T2;
      f = f * (2 * k + 1) * (2 * k + 2);
    }
    return s + pm(1e-15);
  };
  double m = mid(x);
  Iv v = pt(m) + pm(rad(x));
  return Iv(std::fmax(v.l, -1.), std::fmin(v.h, 1.));
}
static Iv isin(const Iv &x) { return icos(x - Iv(1.5707963267948966, 1.5707963267948968)); }
static Iv L1(const Iv &t) { // log(1+t)/t, decreasing, |t| <= .4
  auto pt = [](double x) -> Iv {
    Iv X(x), p(1.), s(0.);
    for (int k = 0; k < 48; k++) {
      Iv c = inv(Iv(k + 1.));
      s = k % 2 ? s - c * p : s + c * p;
      p = p * X;
    }
    return s + pm(std::pow(std::fabs(x), 48) / 20);
  };
  if (!(t.l > -.4 && t.h < .4)) throw runtime_error("L1");
  return Iv(pt(t.h).l, pt(t.l).h);
}
static Iv A1(const Iv &t) {
  auto pt = [](double x) -> Iv {
    Iv X = car(Iv(x)), p(1.), s(0.);
    for (int k = 0; k < 24; k++) {
      Iv c = inv(Iv(2. * k + 1));
      s = k % 2 ? s - c * p : s + c * p;
      p = p * X;
    }
    return s + pm(std::pow(std::fabs(x), 48) / 20);
  };
  double M = mag(t), m = (t.l <= 0 && t.h >= 0) ? 0 : std::fmin(std::fabs(t.l), std::fabs(t.h));
  if (!(M < .4)) throw runtime_error("A1");
  return Iv(pt(M).l, pt(m).h);
}
struct Cx {
  Iv a, b;
};
static Cx operator+(const Cx &x, const Cx &y) { return {x.a + y.a, x.b + y.b}; }
static Cx operator-(const Cx &x, const Cx &y) { return {x.a - y.a, x.b - y.b}; }
static Cx operator*(const Cx &x, const Cx &y) { return {x.a * y.a - x.b * y.b, x.a * y.b + x.b * y.a}; }
static Cx operator*(const Iv &k, const Cx &y) { return {k * y.a, k * y.b}; }
static Iv ab2(const Cx &x) { return car(x.a) + car(x.b); }
static Cx inv(const Cx &x) {
  Iv i = inv(ab2(x));
  return {x.a * i, -(x.b * i)};
}
static const Iv R0 = Iv(1.) / Iv(10.);
// x = p/kappa and y = phi/kappa as functions of Z
static void xy(const Iv &k, const Cx &Z, Iv &x, Iv &y) {
  Iv w = 2. * Z.a + k * ab2(Z);
  x = .5 * w * L1(k * w);
  Iv t = Z.b * inv(1. + k * Z.a);
  y = t * A1(k * t);
}
static Iv mur(const Iv &k, const Iv &y) {
  Iv yy = y;
  yy.l = std::fmax(yy.l, 0.);
  return (Iv(TA) * sqrt(sqrt(yy)) - Iv(TB) * yy) * inv(1. + yy * car(yy) / Iv(TK)) - Iv(TP) * car(car(k)) * car(yy);
}
static double zmax = 0, tmax = 0;
struct Bx {
  Iv x[4];
};
static int teste(const Bx &b, int sg) {
  Iv k = b.x[0], a = b.x[1], ps = b.x[2], v = b.x[3];
  Iv e = k * car(k);
  if (e.l * (1 - a.h) > .046875) return 1; // m = (1-a) eps
  Iv M = 1. + e, un(1.);
  Cx ez = {icos(ps), isin(ps)};
  Cx Z0 = R0 * ez;
  Iv x, y;
  xy(k, Z0, x, y);
  if (x.h < mur(k, y).l) return 1; // already below the wall
  // largest speed which is allowed by the level: v^2 <= 2 sqrt(MK/(1+m)) (u - uL + CN eps)/kappa^2
  {
    Iv ro = a * inv(1. - a);
    ro.h = std::fmin(ro.h, 1.);
    Iv m = (1. - a) * e, m3 = a * e, m12 = 1. + m, mu = 1. - a, k2 = car(k);
    Iv p = k * x;
    Iv W0 = 1. + ro * m12, XL = W0 * sqrt(W0);
    Iv ir = inv(R0), r2 = car(R0);
    Iv b1 = -(x * mono(-p, 1)) + k * mu * ir - k2 * mu, a1 = 2. * x * mono(2. * p, 1) + k2 * mu * (k2 * r2 - un),
       s = car(x) * (4. * mono(2. * p, 2) + 2. * mono(-p, 2)) + k * mu * (k2 * r2 - Iv(3.)) + 2. * mu * ir;
    Iv XA = sqrt(W0 + ro * k * a1) * (W0 + ro * k * b1);
    Iv u = (car(W0) * s + W0 * ro * b1 * (2. * a1 + b1) + car(ro) * k * a1 * car(b1)) * inv(XA + XL);
    Iv c = m * inv(m12), kM = ro * car(m12) * inv(M);
    Cx d = {1. + k * Z0.a, k * Z0.b};
    Iv KK = 1. + kM * (car(d.a - c) + car(d.b));
    Iv v2 = 2. * sqrt(M * KK * inv(m12)) * (u + CN * k);
    if (car(v).l > v2.h) return 1;
  }
  Iv ak = a * k;
  Cx X0 = {1. + ak * Z0.a, ak * Z0.b};
  Iv nX = sqrt(ab2(X0));
  Cx d = {1. + k * Z0.a, k * Z0.b};
  Iv r3 = sqrt(ab2(d));
  // X0' : radial part Vr (sign sg), tangential part Vt; zeta0' = (X0' Z0 + i v e^{i psi})/(1 + a kappa Z0)
  Iv Vr = sg > 0 ? Iv(.9, 1.9) : Iv(-1.9, -.9), Vt = pm(.06);
  Cx zp;
  Iv c;
  for (int it = 0; it < 3; it++) {
    Cx uX = inv(nX) * X0;
    Cx Xp = uX * Cx{Vr, Vt};
    Cx iv = {-(v * ez.b), v * ez.a};
    zp = (Xp * Z0 + iv) * inv(X0);
    c = Z0.a * zp.b - Z0.b * zp.a;
    Iv E0 = .5 * ab2(zp) - Iv(10.);
    Iv f = a * (1. - a) * car(k);
    Iv Vt2 = -(f * M * c * inv(nX));
    Iv V2 = 2. * M * ((1. - a) + a * inv(r3) - f * E0);
    Iv q = V2 - car(Vt2);
    if (!(q.l > 0)) return 0;
    Iv s = sqrt(q);
    if (sg < 0) s = -s;
    if (!(s.l >= Vr.l && s.h <= Vr.h && Vt2.l >= Vt.l && Vt2.h <= Vt.h)) {
      if (it == 0) return 0;
    }
    Vr = Iv(std::fmax(Vr.l, s.l), std::fmin(Vr.h, s.h));
    Vt = Iv(std::fmax(Vt.l, Vt2.l), std::fmin(Vt.h, Vt2.h));
  }
  Cx uX = inv(nX) * X0;
  Cx Xp = uX * Cx{Vr, Vt};
  Iv ur = ez.a * zp.a + ez.b * zp.b; // radial speed of zeta
  // |Z|'' = A'' - A B'' , A = |zeta|, B = |x2| = 1 : A'' = c^2/A^3 - 1/A^2 + T_r , B'' = omega^2 + Re x2'' , x2'' = -(1+m) + a k
  // zeta/|zeta|^3 - m3 x3/r3^3
  {
    Iv m = (1. - a) * e, m3 = a * e;
    Cx x2p = Xp - ak * zp;
    Iv om = x2p.b;
    Iv i3 = inv(r3 * car(r3));
    Iv T = 2.0 * R0 * inv(car(1. - k * R0) * (1. - k * R0));
    Iv A2 = 1000. * car(c) - Iv(100.) + pm(T.h);
    Iv B2 = car(om) - (1. + m) + 100. * ak * ez.a - m3 * (d.a * i3);
    Iv zz = A2 - R0 * B2;
    if (zz.h < 0) return 1;
  }
  if (!(c.l > 0)) return 0;
  // Kepler : 1/rho = 1/c^2 + (10 - 1/c^2) cos D - (ur/c) sin D
  Iv ic2 = inv(car(c)), uc = ur * inv(c);
  auto rho = [&](const Iv &D) -> Iv { return inv(ic2 + (Iv(10.) - ic2) * icos(D) - uc * isin(D)); };
  for (double Psi : {1.45, 1.6, 1.7, 1.8, 1.95}) {
    Iv D = Iv(Psi) - ps;
    if (!(D.l > 0)) continue;
    try {
      const int N = 32;
      double tlo = 0, thi = 0, rmax = 0, dt[N], rl[N];
      for (int i = 0; i < N; i++) {
        Iv s(D.l * i / N, D.h * (i + 1) / N);
        Iv r = rho(s);
        Iv w = car(r) * inv(c);
        dt[i] = w.h * (D.h / N) * (1 + 1e-12);
        thi += dt[i];
        tlo += std::fmax(0., w.l) * (D.l / N) * (1 - 1e-12);
        rl[i] = r.l;
        rmax = std::fmax(rmax, r.h);
      }
      if (!(rmax < .33 && thi < .14)) continue;
      // tidal force: |T| <= tau; difference with Kepler: |eta|'' <= L(t)|eta| + tau, L = 2/(rho - eta)^3 constant by pieces (upper bound),
      // eta <= eh on the whole way
      double t = thi, eh = .02, eta = 0, rmi = 0;
      bool bon = false;
      for (int it = 0; it < 3; it++) {
        rmi = (nX - Iv(1.9 * t) - ak * Iv(rmax + eh) - (1. - a) * k * Iv(rmax + eh)).l;
        if (!(rmi > .5)) break;
        double tau = (2. * Iv(rmax + eh) * inv(Iv(rmi) * car(Iv(rmi)))).h;
        double y0 = 0, y1 = 0;
        for (int i = 0; i < N; i++) {
          double rm = (Iv(rl[i]) - Iv(eh)).l;
          if (!(rm > .02)) {
            y0 = 1e9;
            break;
          }
          double L = (2. * inv(Iv(rm) * car(Iv(rm)))).h, sL = std::sqrt(L) * (1 + 1e-14), E = std::exp(sL * dt[i]) * (1 + 1e-13),
                 ch = .5 * (E + 1 / E) * (1 + 1e-13), sh = .5 * (E - 1 / E) * (1 + 1e-10) + 1e-16;
          double z0 = (y0 * ch + y1 / sL * sh + tau / L * (ch - 1) * (1 + 1e-10) + 1e-15) * (1 + 1e-13),
                 z1 = (y0 * sL * sh + y1 * ch + tau / sL * sh) * (1 + 1e-13);
          y0 = z0;
          y1 = z1;
        }
        if (!(y0 < eh)) break;
        eta = y0;
        eh = 1.02 * y0 + 1e-9;
        bon = true;
      }
      if (!bon) continue;
      Iv rf = rho(D);
      Cx zf = {rf * icos(Iv(Psi)) + pm(eta), rf * isin(Iv(Psi)) + pm(eta)};
      Iv tt(tlo, thi);
      double ac = (M * inv(car(Iv(rmi)))).h;
      Iv dX = pm((.5 * Iv(ac) * car(Iv(t))).h);
      Cx X = {X0.a + Xp.a * tt + dX, X0.b + Xp.b * tt + dX};
      Cx x2 = X - ak * zf;
      Cx Z = zf * inv(x2);
      xy(k, Z, x, y);
      if (!(y.l > 0 && y.h < 1)) continue;
      if (x.h < mur(k, y).l) {
        zmax = std::fmax(zmax, (Iv(rmax + eta) * inv(Iv(rmi))).h);
        tmax = std::fmax(tmax, thi);
        return 1;
      }
    } catch (std::exception &) {}
  }
  return 0;
}
static void rec(Bx b, int sg, int p) {
  nb++;
  int r = 0;
  try {
    r = teste(b, sg);
  } catch (std::exception &) { r = 0; }
  if (r) return;
  if (p > 40) {
    ne++;
    if (ne < 6)
      printf("FAIL sg %d k [%.4f,%.4f] a [%.4f,%.4f] psi [%.4f,%.4f] v [%.4f,%.4f]\n", sg, b.x[0].l, b.x[0].h, b.x[1].l, b.x[1].h,
             b.x[2].l, b.x[2].h, b.x[3].l, b.x[3].h);
    return;
  }
  if (ne > 5) return;
  static const double ech[4] = {.25, .5, .35, .6};
  int i = 0;
  double w = -1;
  for (int q = 0; q < 4; q++) {
    double t = (b.x[q].h - b.x[q].l) / ech[q];
    if (t > w) {
      w = t;
      i = q;
    }
  }
  double m = mid(b.x[i]);
  Bx u = b, v = b;
  u.x[i].h = m;
  v.x[i].l = m;
  rec(u, sg, p + 1);
  rec(v, sg, p + 1);
}
int main(int ac, char **av) {
  fesetround(FE_UPWARD);
  if (ac > 1) CN = atof(av[1]);
  int un_ = ac > 2 ? atoi(av[2]) : 0;
  for (int sg : {1, -1}) {
    if (un_ && sg != un_) continue;
    nb = ne = 0;
    Bx b;
    b.x[0] = Iv(0, .4544);
    b.x[1] = Iv(0, .5);
    b.x[2] = Iv(0, 1.45);
    b.x[3] = Iv(0, 6.);
    rec(b, sg, 0);
    printf("direction %d : boxes %ld failures %ld ; |Z| max %.3f time max %.3f\n", sg, nb, ne, zmax, tmax);
    fflush(stdout);
  }
}
