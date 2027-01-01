// Lemma 4 of the paper. The two walls: p = theta+(phi) (upper) and p = theta-(phi) (lower). We check, for all the masses (1, m, rho m), m
// <= 3/64, 0 <= rho <= 1, and all the angles 0 <= phi <= pi/3, that N > 0 on the upper wall and N < 0 on the lower one (N = second
// derivative of p - theta(phi) at a point of tangency), for each velocity which is allowed by the level nu >= nu_L - CN eps. Chart A:
// (kappa, rho, y = eta^4), phi = kappa y ; chart B: (phi, rho, w = v^4), kappa = phi w. Interval arithmetic, mean value form, bisection.
#include "poly.h"
#include "curves.h"
#include <cstdlib>
typedef Du<3> D;
static double CN = .9;
static Iv serie(double x, int j) { // sum_{n>=0} c_n x^n ; j=0 exp, 1 ex1, 2 e2, 3 ex1', 4 e2'
  Iv X(x), p(1.), s(0.);
  double f = 1;
  auto fact = [](int n) {
    double r = 1;
    for (int i = 2; i <= n; i++) r *= i;
    return r;
  };
  for (int n = 0; n <= 17; n++) {
    Iv c = j == 0   ? inv(Iv(fact(n)))
           : j == 1 ? inv(Iv(fact(n + 1)))
           : j == 2 ? inv(Iv(fact(n + 2)))
           : j == 3 ? Iv(n + 1.) * inv(Iv(fact(n + 2)))
                    : Iv(n + 1.) * inv(Iv(fact(n + 3)));
    s = s + c * p;
    p = p * X;
  }
  (void)f;
  double r = std::pow(std::fabs(x), 18) / 3e15 * 1.2 + 1e-300;
  return s + pm(r);
} // |x|<=1.5, factorials <= 20! are exact in double precision; remainder <= 2|x|^18/18!
static Iv mono(const Iv &x, int j) {
  if (!(x.l >= -1.5 && x.h <= 1.5)) throw runtime_error("exp");
  return Iv(serie(x.l, j).l, serie(x.h, j).h);
}
static Iv trig(double x, int j) { // j=0 cos, 1 sinc, 2 g = -sinc'/x
  Iv X2 = car(Iv(x)), p(1.), s(0.);
  auto fact = [](int n) {
    double r = 1;
    for (int i = 2; i <= n; i++) r *= i;
    return r;
  };
  for (int k = 0; k <= 8; k++) {
    Iv c = j == 0 ? inv(Iv(fact(2 * k))) : j == 1 ? inv(Iv(fact(2 * k + 1))) : Iv(2. * (k + 1)) * inv(Iv(fact(2 * k + 3)));
    if (k % 2) c = -c;
    s = s + c * p;
    p = p * X2;
  }
  return s + pm(std::pow(x, 18) / 6e15 * 1.2 + 1e-300);
}
static Iv deco(const Iv &x, int j) {
  if (!(x.l >= -1e-12 && x.h <= 1.3)) throw runtime_error("trig");
  double a = std::fmax(0., x.l);
  return Iv(trig(x.h, j).l, trig(a, j).h);
}
static D fn(const D &x, int j, int dj) {
  D r;
  r.v = mono(x.v, j);
  Iv t = mono(x.v, dj);
  for (int i = 0; i < 3; i++) r.d[i] = t * x.d[i];
  return r;
}
static D dexp(const D &x) { return fn(x, 0, 0); }
static D ex1(const D &x) { return fn(x, 1, 3); }
static D e2(const D &x) { return fn(x, 2, 4); }
static D dcos(const D &x) {
  D r;
  r.v = deco(x.v, 0);
  Iv t = -(x.v * deco(x.v, 1));
  for (int i = 0; i < 3; i++) r.d[i] = t * x.d[i];
  return r;
}
static D sinc(const D &x) {
  D r;
  r.v = deco(x.v, 1);
  Iv t = -(x.v * deco(x.v, 2));
  for (int i = 0; i < 3; i++) r.d[i] = t * x.d[i];
  return r;
}
static D cst(double x) { return D(x); }
static Iv quot(double a, double b) { return Iv(a) / Iv(b); }
struct Boite {
  Iv x[3];
};
// values of the derivatives of theta/kappa with respect to y: x, x1, x2 (chart A) ; x = w^2 X, x1 = w^3 X1, x2 = w^4 X2 (chart B)
static void nn(int carte, int sg, const D *z, D &n0, D &n1, D &rr) {
  const D &ro = z[1];
  D mu = inv(1. + ro);
  static const Iv A(TA), B(TB), K(TK), P(TP), C(TC), H(TH);
  D k, phi, X, X1, X2, w, y;
  const D iA = D(A), iB = D(B), iK = D(K), iP = D(P), iC = D(C), iH = D(H);
  if (carte == 0) {
    k = z[0];
    const D &h = z[2];
    D h2 = car(h), h4 = car(h2);
    y = h4;
    phi = k * y;
    if (sg > 0) {
      D q = inv(car(y) + iH);
      X = iC * q;
      D q2 = car(q);
      X1 = -2. * iC * y * q2;
      X2 = iC * (6. * car(y) - 2. * iH) * q2 * q;
    } else {
      D ih = inv(h), i2 = car(ih);
      D n = iA * h - iB * y, nn1 = .25 * iA * i2 * ih - iB, nn2 = (-.1875) * iA * i2 * i2 * i2 * ih;
      D ik = D(Iv(1.) / K);
      D Dn = 1. + ik * car(y) * y, D1 = 3. * ik * car(y), D2 = 6. * ik * y;
      D q = inv(Dn), q2 = car(q);
      D k4 = car(car(k));
      X = n * q - iP * k4 * car(y);
      X1 = nn1 * q - n * D1 * q2 - 2. * iP * k4 * y;
      X2 = nn2 * q - 2. * nn1 * D1 * q2 - n * D2 * q2 + 2. * n * car(D1) * q2 * q - 2. * iP * k4;
    }
  } else {
    phi = z[0];
    const D &v = z[2];
    D v2 = car(v), v4 = car(v2);
    w = v4;
    k = phi * w;
    if (sg > 0) {
      D q = inv(1. + iH * car(w));
      D q2 = car(q);
      X = iC * q;
      X1 = -2. * iC * q2;
      X2 = iC * (6. - 2. * iH * car(w)) * q2 * q;
    } else { // G = K (a w^(11/4) - b w^2)/(1 + K w^3) ; X = G/w^2 - P phi^4 ; X1 = -G'/w - 2 P phi^4 ; X2 = 2 G'/w + G'' - 2 P phi^4
      D v3 = v2 * v;
      D g = iA * v3 - iB; /* N = w^2 g */
      D w3 = car(w) * w;
      D Dn = 1. + iK * w3;
      D q = inv(Dn), q2 = car(q);
      D N1 = iA * 2.75 * v3 - 2. * iB;   /* N'/w */
      D N2 = iA * 4.8125 * v3 - 2. * iB; /* N'' */
      D D1 = 3. * iK * w;                /* D'/w */
      D D2 = 6. * iK * w;
      D f4 = car(car(phi));
      X = iK * g * q - iP * f4;
      D G1 = iK * (N1 * q - car(w) * g * D1 * q2); /* G'/w */
      D G2 = iK * (N2 * q - 2. * car(w) * N1 * D1 * q2 - car(w) * g * D2 * q2 + 2. * car(w) * g * car(w) * car(D1) * q2 * q);
      X1 = -G1 - 2. * iP * f4;
      X2 = 2. * G1 + G2 - 2. * iP * f4;
    }
  }
  D k2 = car(k), k3 = k2 * k;
  D m = k3 * mu, m3 = ro * m, M = 1. + m + m3, m12 = 1. + m;
  D c = m * inv(m12), kM = ro * car(m12) * inv(M);
  D p = carte == 0 ? k * X : phi * car(w) * w * X;
  D ep = dexp(p), co = dcos(phi), si = sinc(phi), sh = sinc(.5 * phi);
  D dr = ep * co, di = ep * phi * si;
  D i2d = inv(ep);
  D id = i2d * i2d;                                 // 1/|d|^2
  D ar = (dr * id + ro) * mu, ai = -(di * id) * mu; // (1/d + rho) mu
  // e = (d-1)/phi (chart B) or E = (d-1)/kappa (chart A)
  D er, eiq;
  if (carte == 0) {
    er = X * ex1(p) - ep * (.5 * k * car(y) * car(sh));
    eiq = ep * y * si;
  } else {
    er = car(w) * w * X * ex1(p) - ep * (.5 * phi * car(sh));
    eiq = ep * si;
  }
  D r2 = car(er) + car(eiq);
  D r = sqrt(r2);
  D ir = inv(r), ir3 = car(ir) * ir;
  rr = r;
  D aer = ar * er - ai * eiq, aei = ar * eiq + ai * er;
  D em3 = dexp(-3. * p), e13 = ex1(-3. * p);
  D eps = k3;
  D eloc = carte == 0 ? k3 : car(phi) * phi; // term e a exp(-3p)
  D Pr = aer * ir3 - eloc * em3 * aer + 3. * eps * ar * X * e13, Pi = aei * ir3 - eloc * em3 * aei + 3. * eps * ai * X * e13;
  D Gr = 3. * M * X * e13 - Pr, Gi = -Pi;
  D x1 = carte == 0 ? X1 : car(w) * w * X1;
  n0 = Gr - x1 * Gi;
  D dc = dr - c;
  D nd = car(dc) + car(di);
  D KK = 1. + kM * nd; // Im(conj(d-c) d (x1+i)) = Re(conj(d-c) d) + x1 Im(conj(d-c) d)
  D re = dc * dr + car(di), im = dc * di - di * dr;
  D O = kM * (re + x1 * im) * inv(KK);
  D b1, a1, s;
  D W0 = 1. + ro * m12;
  D XX, u, fin;
  if (carte == 0) {
    b1 = -(X * ex1(-1. * p)) + k * mu * ir - k2 * mu;
    a1 = 2. * X * ex1(2. * p) + k2 * mu * (k2 * r2 - 1.);
    s = car(X) * (4. * e2(2. * p) + 2. * e2(-1. * p)) + k * mu * (k2 * r2 - 3.) + 2. * mu * ir;
  } else {
    b1 = -(X * ex1(-1. * p)) + phi * mu * ir - car(phi) * mu;
    a1 = 2. * X * ex1(2. * p) + car(phi) * mu * (car(phi) * r2 - 1.);
    s = car(w) * w * car(X) * (4. * e2(2. * p) + 2. * e2(-1. * p)) + phi * mu * (car(phi) * r2 - 3.) + 2. * mu * ir;
  }
  D kb = carte == 0 ? k : k * car(w);
  D XA = sqrt(W0 + ro * kb * a1) * (W0 + ro * kb * b1), XL = W0 * sqrt(W0);
  D den = inv(XA + XL);
  if (carte == 0) u = (car(W0) * s + W0 * ro * b1 * (2. * a1 + b1) + car(ro) * k * a1 * car(b1)) * den + CN * k;
  else u = (car(W0) * s + W0 * ro * car(w) * w * b1 * (2. * a1 + b1) + car(ro) * k * car(car(w)) * w * a1 * car(b1)) * den + CN * phi;
  D t1 = 1. + car(x1);
  D b2 = 2. * sqrt(M * KK * inv(m12)) * u * inv(car(ep) * t1);
  D br = carte == 0 ? k * t1 * (1. - 2. * O) - X2 : phi * t1 * (1. - 2. * O) - car(w) * w * X2;
  n1 = n0 + b2 * br;
}
static Iv moyenne(const D &fb, const D &fc, const Boite &b) {
  Iv s = fc.v;
  for (int i = 0; i < 3; i++) {
    double r = rad(b.x[i]);
    s = s + fb.d[i] * pm(r);
  }
  return Iv(std::fmax(s.l, fb.v.l), std::fmin(s.h, fb.v.h));
}
static long nb = 0, ne = 0, np = 0;
static double pire = 1e9;
static void verifie(int carte, int sg, Boite b, int prof) { // outside the domain?
  double kl, m;
  (void)m;
  if (carte == 0) {
    kl = b.x[0].l;
    double yl = std::pow(b.x[2].l, 4) * (1 - 1e-12);
    if (kl * yl > 1.0473) return;
  } else {
    kl = b.x[0].l * std::pow(b.x[2].l, 4) * (1 - 1e-12);
  }
  if (kl * kl * kl * (1 - 1e-12) > .046875 * (1 + b.x[1].h) * (1 + 1e-12)) return;
  nb++;
  D z[3], zc[3];
  for (int i = 0; i < 3; i++) {
    z[i] = D(b.x[i]);
    z[i].d[i] = Iv(1.);
    zc[i] = D(Iv(mid(b.x[i])));
  }
  bool ok = false;
  double sc[3] = {rad(b.x[0]), rad(b.x[1]), rad(b.x[2])};
  try {
    D n0, n1, r, c0, c1, rc;
    nn(carte, sg, z, n0, n1, r);
    nn(carte, sg, zc, c0, c1, rc);
    Iv a = moyenne(n0, c0, b), e = moyenne(n1, c1, b);
    if (sg < 0) {
      a = -a;
      e = -e;
    }
    if (a.l > 0 && e.l > 0) {
      ok = true;
      np++;
      pire = std::fmin(pire, std::fmin(a.l, e.l));
    }
    for (int i = 0; i < 3; i++) sc[i] = std::fmax(mag(n0.d[i]), mag(n1.d[i])) * rad(b.x[i]);
  } catch (std::exception &) {
    for (int i = 0; i < 3; i++) sc[i] = rad(b.x[i]);
  }
  if (ok) return;
  if (prof > 60) {
    ne++;
    if (ne < 12)
      printf("FAIL chart %d sg %d [%.6g,%.6g] ro [%.4g,%.4g] [%.5g,%.5g]\n", carte, sg, b.x[0].l, b.x[0].h, b.x[1].l, b.x[1].h, b.x[2].l,
             b.x[2].h);
    return;
  }
  int i = 0;
  for (int q = 1; q < 3; q++)
    if (sc[q] > sc[i]) i = q;
  double c = mid(b.x[i]);
  Boite u = b, v = b;
  u.x[i].h = c;
  v.x[i].l = c;
  verifie(carte, sg, u, prof + 1);
  verifie(carte, sg, v, prof + 1);
}
#ifndef NOMAIN
int main(int ac, char **av) {
  fesetround(FE_UPWARD);
  if (ac > 1) CN = atof(av[1]);
  double yc = ac > 2 ? atof(av[2]) : .07;
  const double Y1 = 3;
  for (int sg = 1; sg >= -1; sg -= 2) {
    nb = ne = np = 0;
    pire = 1e9;
    Boite b;
    double h0 = sg > 0 ? 0. : std::pow(yc, .25) * (1 - 1e-12);
    b.x[0] = Iv(0, .4544);
    b.x[1] = Iv(0, 1);
    b.x[2] = Iv(h0, std::pow(Y1, .25) * (1 + 1e-12));
    int nx = 8;
    for (int i = 0; i < nx; i++)
      for (int j = 0; j < 4; j++)
        for (int q = 0; q < 16; q++) {
          Boite c;
          c.x[0] = Iv(.4544 * i / nx, .4544 * (i + 1) / nx);
          c.x[1] = Iv(j / 4., (j + 1) / 4.);
          double d = b.x[2].h - b.x[2].l;
          c.x[2] = Iv(b.x[2].l + d * q / 16, q == 15 ? b.x[2].h : b.x[2].l + d * (q + 1) / 16);
          verifie(0, sg, c, 0);
        }
    printf("chart A %s : boxes %ld checked %ld failures %ld smallest margin %.3g\n", sg > 0 ? "upper" : "lower", nb, np, ne, pire);
    fflush(stdout);
    nb = ne = np = 0;
    pire = 1e9;
    for (int i = 0; i < 8; i++)
      for (int j = 0; j < 4; j++)
        for (int q = 0; q < 8; q++) {
          Boite c;
          c.x[0] = Iv(1.0473 * i / 8, 1.0473 * (i + 1) / 8);
          c.x[1] = Iv(j / 4., (j + 1) / 4.);
          double d = std::pow(1 / Y1, .25) * (1 + 1e-12);
          c.x[2] = Iv(d * q / 8, d * (q + 1) / 8);
          verifie(1, sg, c, 0);
        }
    printf("chart B %s : boxes %ld checked %ld failures %ld smallest margin %.3g\n", sg > 0 ? "upper" : "lower", nb, np, ne, pire);
    fflush(stdout);
  }
}
#endif
