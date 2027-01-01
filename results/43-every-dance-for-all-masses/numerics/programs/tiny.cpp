// Light bodies: for all the masses (1, m, rho m) of a box, an arc of W^u(L+*) (zero angular momentum) arrives at the time S, without
// collision, well started in the sense of the paper. input: one cell on each line, "m0 dm r0 dr"
#include "unstable0.h"
#include "pilot.h"
#include "curves.h"
#include <chrono>
#include <string>
#include <iostream>
#include <sstream>
static int NB = 8, verb = 0;
static double TOL = 1e-14;
static double tms() { return std::chrono::duration<double>(std::chrono::steady_clock::now().time_since_epoch()).count(); }
static double wmax(const Err &e) {
  double m = 0;
  for (int i = 0; i < NE; i++) m = std::fmax(m, e.w[i]);
  return m;
}
static Flot9 F;
static Af affine(const P3 &p) {
  Af a;
  a.c = p.c[0];
  a.a[0] = 0;
  a.a[1] = p.c[1];
  a.a[2] = p.c[2];
  a.a[3] = p.c[3];
  double r = p.r;
  for (int i = 4; i < NM; i++) r += std::fabs(p.c[i]);
  a.r = r;
  return a;
}
static P3 comp3(const P2 &a, const vector<vector<P3>> &pu) {
  P3 o;
  const Tab<2> &t = tab<2>();
  for (int i = 0; i < P2::NM; i++)
    if (a.c[i] != 0) o = o + a.c[i] * pu[t.ex[i][0]][t.ex[i][1]];
  o.r += a.r;
  return o;
}
// quantities at the time S: o = {r3/r2-1, r2/r3-1, sign of alpha, Re d, Im d, G: (Re W, Im W), L3, -L2, vr2, vr3, nu - nuL, c2, c3}
enum { O_P, O_Q, O_A, O_RE, O_IM, O_GR, O_GI, O_L3, O_L2, O_V2, O_V3, O_NU, O_C2, O_C3, O_B, NO };
template <class T> void etatS(const T *y, const T &m, const T &ro, T *o) {
  T r2 = car(y[0]) + car(y[1]), r3 = car(y[2]) + car(y[3]);
  T X1 = car(y[0]) - car(y[1]), X2 = 2. * (y[0] * y[1]), Y1 = car(y[2]) - car(y[3]), Y2 = 2. * (y[2] * y[3]);
  T p1, p2, s1, s2;
  cm(y[0], y[1], y[4], y[5], p1, p2);
  cm(y[2], y[3], y[6], y[7], s1, s2);
  T i2 = inv(r2), i3 = inv(r3);
  T m3 = ro * m, M = 1. + m + m3;
  T A1 = p1 * i2, A2 = p2 * i2, B1 = s1 * i3, B2 = s2 * i3;
  T v1 = (1. + m) * A1 + m3 * B1, v2 = (1. + m) * A2 + m3 * B2, V1 = (1. + m3) * B1 + m * A1,
    V2 = (1. + m3) * B2 + m * A2; // velocities of x2 and x3 (R=1)
  T L2 = X1 * v2 - X2 * v1, L3 = Y1 * V2 - Y2 * V1;
  T v2r = (X1 * v1 + X2 * v2) * i2, v3r = (Y1 * V1 + Y2 * V2) * i3;
  o[O_P] = r3 * i2 - 1.;
  o[O_Q] = r2 * i3 - 1.;
  o[O_A] = v3r * i3 - v2r * i2;
  o[O_B] = L3 * car(i3) - L2 * car(i2);
  T re = X1 * Y1 + X2 * Y2, im = X1 * Y2 - X2 * Y1;
  T k = car(i2);
  o[O_RE] = re * k;
  o[O_IM] = im * k;
  T c2 = M - car(L2) * i2, c3 = M - car(L3) * i3, q2 = L2 * v2r, q3 = L3 * v3r; // arg(-A) = arg x + atan(q/c)
  const double h = .8660254037844386;
  T w1, w2, t1, t2;
  cb(T(.5), T(h), re, im, w1, w2);
  cm(w1, w2, c3, q3, t1, t2);
  cb(c2, q2, t1, t2, w1, w2);
  o[O_GR] = w1;
  o[O_GI] = w2;
  o[O_L3] = L3;
  o[O_L2] = -L2;
  o[O_V2] = v2r;
  o[O_V3] = v3r;
  o[O_C2] = c2;
  o[O_C3] = c3;
  T z[4];
  lecol9<T>(y, m, ro, 3, z);
  T uL = ((sqrt(1. + ro * (1. + m)) * (1. + ro * (1. + m))) - 1.) / ro;
  o[O_NU] = z[0] - uL;
}
// at the time S0: o = {(e3-e2) r2, e2 r2, e3 r2, Re W, Im W, L3, r3/r2 - 1, r2/r3 - 1, L3^2/r2} ; W = e^{i pi/3} conj(A3) A2, so that arg W
// = pi/3 - Phi
enum { Z_DE, Z_E2, Z_E3, Z_WR, Z_WI, Z_L3, Z_P, Z_Q, Z_H, Z_V2, Z_V3, Z_C2, Z_C3, NZ };
template <class T> void etat0(const T *y, const T &m, const T &ro, T *o) {
  T r2 = car(y[0]) + car(y[1]), r3 = car(y[2]) + car(y[3]);
  T X1 = car(y[0]) - car(y[1]), X2 = 2. * (y[0] * y[1]), Y1 = car(y[2]) - car(y[3]), Y2 = 2. * (y[2] * y[3]);
  T p1, p2, s1, s2;
  cm(y[0], y[1], y[4], y[5], p1, p2);
  cm(y[2], y[3], y[6], y[7], s1, s2);
  T i2 = inv(r2), i3 = inv(r3);
  T m3 = ro * m, M = 1. + m + m3;
  T A1 = p1 * i2, A2 = p2 * i2, B1 = s1 * i3, B2 = s2 * i3;
  T v1 = (1. + m) * A1 + m3 * B1, v2 = (1. + m) * A2 + m3 * B2, V1 = (1. + m3) * B1 + m * A1, V2 = (1. + m3) * B2 + m * A2;
  T L2 = X1 * v2 - X2 * v1, L3 = Y1 * V2 - Y2 * V1;
  T v2r = (X1 * v1 + X2 * v2) * i2, v3r = (Y1 * V1 + Y2 * V2) * i3;
  T e2 = .5 * (car(v1) + car(v2)) - M * i2, e3 = .5 * (car(V1) + car(V2)) - M * i3;
  o[Z_DE] = (e3 - e2) * r2;
  o[Z_E2] = e2 * r2;
  o[Z_E3] = e3 * r2;
  o[Z_L3] = L3;
  o[Z_P] = r3 * i2 - 1.;
  o[Z_Q] = r2 * i3 - 1.;
  o[Z_H] = car(L3) * i2;
  o[Z_V2] = v2r;
  o[Z_V3] = v3r;
  T c2 = M - car(L2) * i2, c3 = M - car(L3) * i3, q2 = L2 * v2r, q3 = L3 * v3r;
  o[Z_C2] = c2;
  o[Z_C3] = c3;
  T a1 = (X1 * c2 - X2 * q2) * i2, a2 = (X2 * c2 + X1 * q2) * i2, b1 = (Y1 * c3 - Y2 * q3) * i3,
    b2 = (Y2 * c3 + Y1 * q3) * i3; // A2 = (c2 + i q2) x2/r2
  T g1 = a1 * b1 + a2 * b2, g2 = a2 * b1 - a1 * b2;
  const double h = .8660254037844386;
  o[Z_WR] = .5 * g1 - h * g2;
  o[Z_WI] = .5 * g2 + h * g1;
}                                                                              // conj(A3) A2 = g1 + i g2 ; times e^{i pi/3}
static double pl(const Pil &P, double chi, double q0, double *o, double &tS) { // pilot: state when R = q0 (unit L3 = 1); returns p/eps
  double y[NE], t = 0, h = .05, q, qp = 1e9;
  bool dep = false;
  P.y0(chi, y);
  int n = 0;
  while (++n < 4000) {
    if (!P.pas(y, h, t, 1e9, 1e-12)) return 1e9;
    if (dep && h > .1) h = .1;
    double l3 = y[2] * y[7] - y[3] * y[6];
    q = 1 / (l3 * l3);
    if (q > qp && q < 50) dep = true;
    qp = q;
    if (dep && q > q0) break;
    if (t > 40) return 1e9;
  }
  tS = t;
  etatS<double>(y, P.m, P.ro, o);
  return .5 * std::log((1 + o[O_P]) / (1 + o[O_Q])) / (P.m * (1 + P.ro));
}
static double plT(const Pil &P, double chi, double T, double *o, double *mn = 0) {
  double y[NE], t = 0, h = .05;
  P.y0(chi, y);
  int n = 0;
  if (mn) *mn = 1e9;
  while (t < T * (1 - 1e-14) && ++n < 4000) {
    if (!P.pas(y, h, t, T, 1e-12)) return 1e9;
    if (mn) *mn = std::fmin(*mn, std::fmin(y[0] * y[0] + y[1] * y[1], y[2] * y[2] + y[3] * y[3]));
  }
  etatS<double>(y, P.m, P.ro, o);
  return .5 * std::log((1 + o[O_P]) / (1 + o[O_Q])) / (P.m * (1 + P.ro));
}
static double CHI0(double m, double r) {
  return 2.6476 + .015 * (1 - r) * (1 - r) + m * (.975 - .62 * r + .11 * r * r) + m * m * (6.4 - 10.4 * r + 5 * r * r);
} // branch which is followed (starting point only)
struct Res {
  bool ok;
  std::string pb;
  double E, t, la, T;
};
static double GG = 3.2, CN = .9, PHMIN = .45;
static double cns(double e) {
  return e <= .03 ? .9 : e <= .05 ? .3 : e <= .084 ? .1 : 0.;
} // level which is required at the time S: nu >= nu_L - cns(eps) eps
static double GG0 = 3.9, ETA = .6, LMIN = .0005;
static double TS = 14.25;
static double F0(const Pil &P, double chi, double *o) {
  double y[NE], t = 0, h = .05;
  P.y0(chi, y);
  int n = 0;
  while (t < TS * (1 - 1e-14) && ++n < 4000)
    if (!P.pas(y, h, t, TS, 1e-12)) return 1e9;
  etat0<double>(y, P.m, P.ro, o);
  return o[Z_DE] / (P.m * (1 + P.ro));
}
static double zero0(const Pil &P, double x0, double cible) {
  double x = x0, o[NZ];
  for (int i = 0; i < 20; i++) {
    double f = F0(P, x, o) - cible, g = F0(P, x + 1e-6, o) - cible;
    double st = f / ((g - f) / 1e-6);
    if (!(std::fabs(st) < 1e3)) return 1e9;
    if (std::fabs(st) > .003) st = st > 0 ? .003 : -.003;
    x -= st;
    if (std::fabs(st) < 1e-12) break;
  }
  return x;
}
struct Arc {
  double chi[VL], gm, gr, la;
};
// lanes: four slices of rho; m in [0,m2] (complex disc |m| <= m2)
static std::string pilote(double m2, double r0, double dr, Arc &A) {
  double c = 2.6476 + .015 * (1 - r0) * (1 - r0);
  double o[NZ];
  double rc = std::fmax(r0, 1e-6);
  auto mil = [&](double m, double r, double x, double &d) -> double {
    Pil P(m, std::fmax(r, 1e-6));
    double z = zero0(P, x, 0);
    if (z > 1e8) {
      d = 1e9;
      return z;
    }
    double p = zero0(P, z, ETA + .8), q = zero0(P, z, -ETA - .8);
    d = .5 * (p - q);
    return .5 * (p + q);
  };
  double d, d1;
  double x0 = mil(m2 * .02, rc, c, d);
  if (!(std::fabs(x0 - c) < .01)) return "zero0";
  double x1 = mil(m2 * .98, rc, x0, d1);
  A.gm = (x1 - x0) / .96;
  A.la = std::fmax(std::fabs(d), std::fabs(d1));
  double xr = mil(m2 * .02, rc + 1e-3, x0, d1);
  A.gr = (xr - x0) / 1e-3;
  for (int l = 0; l < VL; l++) {
    double r = r0 + dr * (-.75 + .5 * l);
    A.chi[l] = mil(m2 * .02, r, x0 + A.gr * (r - r0), d1) - .02 * A.gm;
    A.la = std::fmax(A.la, std::fabs(d1));
  }
  if (verb) {
    F0(Pil(m2 * .02, rc), x0, o);
    printf("   chi0 %.6f la %.3g gm %.3g lag/eps %.3f L3 %.4f L3^2/r2 %.3g p %.3g e2/eps %.3f e3/eps %.3f\n", x0, A.la, A.gm,
           std::atan2(o[Z_WI], o[Z_WR]) / (m2 * .02 * (1 + rc)), o[Z_L3], o[Z_H], o[Z_P], o[Z_E2] / (m2 * .02 * (1 + rc)),
           o[Z_E3] / (m2 * .02 * (1 + rc)));
  }
  return "";
}
struct Bilan {
  double lah = 0, lag = 1e9, ke = 0, pm = 0, hm = 0, hi = 1e9, lmin = 1e9, reste = 0;
};
static std::string morceau(const Depart0 &D, const Arc &A, double m2, double r0, double dr, double xa, double xb, int bout, int &sg,
                           double &Em, Bilan &B) {
  double xm = .5 * (xa + xb), xw = std::fmax(xb - xm, xm - xa);
  P3 mm[VL], rr[VL];
  Af am[VL], ar_[VL];
  Err er[VL];
  P3 par[NPAR + 1][VL];
  for (int l = 0; l < VL; l++) {
    double sy = -.75 + .5 * l;
    double x = A.chi[l] + A.la * xm;
    vector<vector<P3>> pu(DEG + 1, vector<P3>(DEG + 1));
    {
      P3 u = P3::var(1, 0, 1.), v = P3::var(2, sy, .25), a(1.);
      for (int i = 0; i <= DEG; i++) {
        P3 b = a;
        for (int j = 0; i + j <= DEG; j++) {
          pu[i][j] = b;
          b = b * v;
        }
        a = a * u;
      }
    }
    P3 m = comp3(D.m, pu), ro = comp3(D.ro, pu);
    mm[l] = m;
    rr[l] = ro;
    {
      P3 m3 = ro * m;
      par[P_M][l] = m;
      par[P_RM][l] = m3;
      par[P_HM][l] = .5 * m;
      par[P_HM3][l] = .5 * m3;
      par[P_HP2][l] = .5 * (1. + m);
      par[P_HP3][l] = .5 * (1. + m3);
      par[P_M3][l] = m3;
      par[P_MM][l] = m * m;
      par[P_MM3][l] = m * m3;
      par[NPAR][l] = ro;
    }
    am[l] = affine(m);
    ar_[l] = affine(ro);
    P3 d = P3::var(0, 0, A.la * xw) + P3::var(1, 0, A.gm) + P3::var(2, 0, A.gr * dr * .25);
    double xc = .99999999 * EPS0 * std::cos(x), yc = .99999999 * EPS0 * std::sin(x);
    P3 cs(1.), sn = d, pw = d;
    double fa = 1;
    for (int k = 2; k <= 9; k++) {
      pw = pw * d;
      fa *= k;
      double s = (k / 2) % 2 ? -1 : 1;
      if (k % 2 == 0) cs = cs + (s / fa) * pw;
      else sn = sn + (s / fa) * pw;
    }
    {
      double q = d.norm() + d.r, p = 1;
      for (int k = 0; k < 10; k++) p *= q;
      cs.r += p / 3e6 + 1e-15;
      sn.r += p / 3e6 + 1e-15;
    }
    P3 x1 = xc * cs - yc * sn, x2 = yc * cs + xc * sn;
    P3 px[NS + 1], py[NS + 1];
    px[1] = x1;
    py[1] = x2;
    for (int k = 2; k <= NS; k++) {
      px[k] = px[k - 1] * x1;
      py[k] = py[k - 1] * x2;
    }
    P3 h[2];
    for (int q = 0; q < 2; q++) {
      h[q] = comp3(D.P[q][0], pu) * x1 + comp3(D.P[q][1], pu) * x2;
      for (int k = 2; k <= NS; k++)
        for (int i = 0; i <= k; i++) {
          P3 t = comp3(D.g[q].a[i][k - i], pu);
          if (i > 0) t = t * px[i];
          if (k > i) t = t * py[k - i];
          h[q] = h[q] + t;
        }
      h[q].r += D.c2 * EPS0 * EPS0;
    }
    P3 z1 = (1. - m) / (2. * (1. + m)) + x1, z2 = .5 * comp3(D.s3, pu) + x2, y[NE];
    depart9<P3>(z1, z2, h[0], h[1], m, ro, y);
    double s = 0;
    for (int i = 0; i < NE; i++) {
      for (int q = 0; q < NM; q++) F.nd[i].c[0][q][l] = y[i].c[q];
      double e = y[i].r;
      s += e * e;
    }
    er[l].init(std::sqrt(s));
  }
  for (int k = 0; k <= NPAR; k++) F.pa[k].set(par[k]);
  static const double W0[NE] = {1, 1, 1, 1, .25, .25, .25, .25, .0625};
  for (int l = 0; l < VL; l++) er[l].poids(W0);
  double t = 0;
  const double T = TS;
  while (t < T * (1 - 1e-15)) {
    F.serie();
    double h = std::fmin(F.pas(TOL), T - t);
    V del = F.defaut(h);
    double E = 0;
    for (int l = 0; l < VL; l++) {
      propage(F, er[l], h, NB, l, del[l], am[l], ar_[l]);
      E = std::fmax(E, er[l].norme());
      if (!(E < .02)) return "E";
    }
    Em = E;
    for (int l = 0; l < VL; l++)
      for (int q = 0; q < 4; q++) {
        Iv a[NE];
        for (int i = 0; i < 8; i++) a[i] = F.range(i, h * q / 4, h * (q + 1) / 4, l, er[l].tu[i]);
        bool z = false;
        for (int k = 0; k < 2; k++) {
          int u = 2 * k, v = 2 * k + 1;
          if (a[u].l <= 0 && a[u].h >= 0 && a[v].l <= 0 && a[v].h >= 0) z = true;
        }
        if (z) {
          bool nul = true;
          for (int k = 0; k < 2; k++) {
            Iv w = a[2 * k] * a[2 * k + 5] - a[2 * k + 1] * a[2 * k + 4];
            if (w.l > 0 || w.h < 0) nul = false;
          }
          if (nul) return "collision";
        }
      }
    if (verb > 1) printf("   t %.3f h %.3f E %.2g del %.2g\n", t, h, E, hmax(del));
    V ar = F.avance(h);
    for (int l = 0; l < VL; l++)
      for (int i = 0; i < NE; i++) er[l].r[i] += 1.0001 * ar[l] * wmax(er[l]);
    t += h;
  }
  static char bf[300];
  int sgl = 0;
  const T3 &tb = tab<3>();
  for (int l = 0; l < VL; l++) {
    P3 y[NE], o[NZ];
    double E = er[l].norme();
    for (int i = 0; i < NE; i++) {
      for (int q = 0; q < NM; q++) y[i].c[q] = F.nd[i].c[0][q][l];
      y[i].r = E / er[l].w[i];
    }
    etat0<P3>(y, mm[l], rr[l], o);
    // Schwarz's lemma: f analytic in sigma = m/m2 for |sigma| <= 1, zero at sigma = 0; f = G + r, G = terms of degree >= 1 in sigma; then
    // f/sigma = G/sigma + remainder, remainder <= (r + terms of degree 0)
    auto parm = [&](const P3 &f) -> P3 {
      P3 g;
      double r = f.r * 1.0000001;
      for (int q = 0; q < NM; q++) {
        if (tb.ex[q][1] == 0) {
          r += std::fabs(f.c[q]);
          continue;
        }
        int e[3] = {tb.ex[q][0], tb.ex[q][1] - 1, tb.ex[q][2]};
        g.c[tb.id(e)] = f.c[q];
      }
      g.r = r;
      B.reste = std::fmax(B.reste, r / m2);
      return g;
    };
    P3 k = inv(m2 * (1. + rr[l]));                                                                     // sigma/eps
    P3 de = parm(o[Z_DE]) * k, e2 = parm(o[Z_E2]) * k, e3 = parm(o[Z_E3]) * k, wi = parm(o[Z_WI]) * k; // divided by eps
    auto pos = [&](const P3 &p) { return p.iv().l > 0; };
    if (!(pos(o[Z_V2] - .3) && pos(o[Z_V3] - .3) && pos(o[Z_C2] - .9) && pos(o[Z_C3] - .9) && pos(o[Z_L3] - LMIN) && pos(o[Z_WR])))
      return "signs";
    P3 lg = wi * inv(o[Z_WR]);
    double L = lg.iv().l;
    B.lag = std::fmin(B.lag, L);
    B.lah = std::fmax(B.lah, lg.iv().h);
    B.ke = std::fmax(B.ke, std::fmax(mag(e2.iv()), mag(e3.iv())));
    B.pm = std::fmax(B.pm, std::fmax(o[Z_P].iv().h, o[Z_Q].iv().h));
    B.hm = std::fmax(B.hm, o[Z_H].iv().h);
    B.hi = std::fmin(B.hi, o[Z_H].iv().l);
    if (!(lg.iv().h < 12)) return "lag too large";
    if (!(mag(e2.iv()) < 3 && mag(e3.iv()) < 3)) return "energies";
    if (!(L > GG0)) {
      snprintf(bf, 300, "lag %.3g", L);
      return bf;
    }
    if (bout) { // value at x0 = end
      double s0 = 0, s1 = de.r;
      double c = 0;
      for (int q = 0; q < NM; q++) {
        int e = tb.ex[q][0];
        double v = de.c[q] * ((e % 2) && bout < 0 ? -1 : 1);
        if (tb.ex[q][1] + tb.ex[q][2] == 0) c += v;
        else s1 += std::fabs(v);
        s0 += std::fabs(v);
      }
      s1 += 1e-14 * s0;
      int cg = c - s1 > ETA ? 1 : c + s1 < -ETA ? -1 : 0;
      if (!cg) {
        snprintf(bf, 300, "end %d : %.3g +- %.3g", bout, c, s1);
        return bf;
      }
      if (sgl == 0) sgl = cg;
      else if (sgl != cg) return "sign of the end";
    }
  }
  sg = sgl;
  return "";
}
static int NMO = 4, NHAL = 3;
static bool cellule(double m2, double r0, double dr, int prof) {
  double t0 = tms();
  std::string pb;
  double E1 = 0;
  Bilan B;
  int nm = 0;
  Arc A;
  int sg[2] = {0, 0};
  try {
    pb = pilote(m2, r0, dr, A);
    if (pb == "") {
      Depart0 D(0, m2, r0, dr);
      struct Mo {
        double a, b;
        int n;
      };
      vector<Mo> pile;
      for (int k = NMO - 1; k >= 0; k--) pile.push_back({-1 + 2. * k / NMO, -1 + 2. * (k + 1) / NMO, 0});
      while (!pile.empty()) {
        Mo M = pile.back();
        pile.pop_back();
        int bout = M.a == -1 ? -1 : M.b == 1 ? 1 : 0;
        int s = 0;
        double E = 0;
        std::string q;
        Bilan B1 = B;
        try {
          q = morceau(D, A, m2, r0, dr, M.a, M.b, bout, s, E, B1);
        } catch (std::exception &e) { q = e.what(); }
        E1 = std::fmax(E1, E);
        if (verb) printf("     [%.4f,%.4f] E %.2g %s\n", M.a, M.b, E, q.c_str());
        if (q == "") {
          B = B1;
          nm++;
          if (bout) sg[bout > 0] = s;
          continue;
        }
        if (M.n >= NHAL) {
          pb = q;
          break;
        }
        double c = .5 * (M.a + M.b);
        pile.push_back({c, M.b, M.n + 1});
        pile.push_back({M.a, c, M.n + 1});
      }
      if (pb == "" && sg[0] * sg[1] != -1) pb = "ends";
    }
  } catch (std::exception &e) { pb = e.what(); }
  bool ok = pb == "";
  if (ok || verb)
    printf("%s m2 %.17g ro %.17g %.17g T %.2f pieces %d E %.2g lag in [%.3f,%.3f] |e|<=%.3f |p|<=%.4g L3^2/r2 [%.3g,%.3g] remainder %.2g "
           "%.1fs %s\n",
           ok ? "OK" : "no", m2, r0, dr, TS, nm, E1, B.lag, B.lah, B.ke, B.pm, B.hi, B.hm, B.reste, tms() - t0, pb.c_str()),
        fflush(stdout);
  if (ok) return true;
  if (prof > 7) {
    printf("FAIL m2 %.17g ro %.17g %.17g %s\n", m2, r0, dr, pb.c_str());
    return false;
  }
  bool u = cellule(m2, r0 - .5 * dr, .5 * dr, prof + 1), v = cellule(m2, r0 + .5 * dr, .5 * dr, prof + 1);
  return u && v;
}
int main(int ac, char **av) {
  fesetround(FE_UPWARD);
  double m2 = std::pow(2., -11);
  std::string line;
  for (int i = 1; i < ac; i++) {
    std::string s = av[i];
    if (s == "-v") verb = 1;
    else if (s == "-vv") verb = 2;
    else if (s[0] == 'n') NMO = std::stoi(s.substr(2));
    else if (s[0] == 'h') NHAL = std::stoi(s.substr(2));
    else if (s[0] == 'T') TS = std::stod(s.substr(2));
    else if (s[0] == 'm') m2 = std::stod(s.substr(2));
    else if (s[0] == 'e') ETA = std::stod(s.substr(2));
  }
  while (std::getline(std::cin, line)) {
    std::istringstream is(line);
    double r0, dr;
    if (!(is >> r0 >> dr)) continue;
    bool ok = cellule(m2, r0, dr, 0);
    printf("CELL %.17g %.17g %s\n", r0, dr, ok ? "complete" : "INCOMPLETE");
    fflush(stdout);
  }
}
