// Light bodies: for all the masses (1, m, rho m) of a box, an arc of W^u(L+*) (zero angular momentum) arrives at the time S, without
// collision, well started in the sense of the paper. input: one cell on each line, "m0 dm r0 dr"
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
enum { O_P, O_Q, O_A, O_RE, O_IM, O_GR, O_GI, O_L3, O_L2, O_V2, O_V3, O_NU, O_C2, O_C3, NO };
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
static double CHI0(double m, double ro) { // branche suivie : ajustement grossier (seulement un point de depart)
  double c = 2.648 + .0165 * (1 - ro) * (1 - ro) * (.95 + .05 * (1 - ro)) + m * (.5 + .45 * (1 - ro));
  return c;
}
struct Res {
  bool ok;
  std::string pb;
  double E, t, la, T;
};
static double GG = 3.2, CN = .9, QF = 1e3, PHMIN = .3;
struct Arc {
  double chi[VL], gm, gr, la, T;
};
static double thpd(double f, double e) { return TC * e / (f * f + TH * std::pow(e, 2. / 3)); }
static double thmd(double f, double e) { return (TB * f - TA * std::pow(e * f, .25)) / (1 + f * f * f / (TK * e)) + TP * e * f * f; }
static double qS(double eps) { return QF * std::fmax(1., std::pow(.02 / eps, 2. / 3)); }
static std::string pilote(double m0, double dm, double r0, double dr, Arc &A) {
  double eps = m0 * (1 + r0), q0 = qS(eps);
  double o[NO], tS;
  Pil P(m0, r0);
  double c = CHI0(m0, r0);
  double best = 1e9;
  double pv = 1e9, cv = 0;
  bool ok = false;
  double a = 0, b = 0, pa = 0;
  for (int i = 0; i <= 150; i++) {
    double x = c - .018 + .0003 * i;
    double p = pl(P, x, q0, o, tS);
    double ph = std::atan2(o[O_IM], o[O_RE]), lg = std::atan2(o[O_GI], o[O_GR]) / eps;
    if (p > 1e8 || tS < 9 || ph < .3 || ph > 1.05 || lg > -3.3 || lg < -16 || std::fabs(p) > 100) {
      pv = 1e9;
      continue;
    }
    if (std::fabs(pv) < 1e8 && pv < 0 && p > 0) {
      double d = std::fabs(x - c);
      if (d < best) {
        best = d;
        a = cv;
        b = x;
        pa = pv;
        ok = true;
      }
    }
    pv = p;
    cv = x;
  }
  if (!ok) return "branch";
  for (int i = 0; i < 40; i++) {
    double x = .5 * (a + b), p = pl(P, x, q0, o, tS);
    if (p * pa > 0) a = x;
    else b = x;
  }
  double x0 = .5 * (a + b);
  pl(P, x0, q0, o, tS);
  double T = tS;
  auto zero = [&](const Pil &Q, double x0, double cible) -> double {
    double x = x0;
    double u[NO];
    for (int i = 0; i < 16; i++) {
      double f = plT(Q, x, T, u) - cible, g = plT(Q, x + 1e-6, T, u) - cible;
      double st = f / ((g - f) / 1e-6);
      if (std::fabs(st) > .002) st = st > 0 ? .002 : -.002;
      x -= st;
      if (std::fabs(st) < 1e-12) break;
    }
    return x;
  };
  auto milieu = [&](double m, double r, double x, double &dl) -> double {
    Pil Q(m, r);
    double u[NO];
    double z = zero(Q, x, 0);
    plT(Q, z, T, u);
    double e = m * (1 + r);
    double ph = std::atan2(u[O_IM], u[O_RE]);
    double xp = zero(Q, z, 1.12 * thpd(ph, e) / e + .12), xm = zero(Q, z, -1.12 * thmd(ph, e) / e - .12);
    dl = .5 * (xp - xm);
    return .5 * (xp + xm);
  };
  double d0, d1;
  double y0 = milieu(m0, r0, x0, d0);
  double hm = 1e-3 * m0, hr = std::fmin(1e-3, .2 * r0);
  double ym = milieu(m0 + hm, r0, x0, d1), yr = milieu(m0, r0 + hr, x0, d1);
  A.T = T;
  A.gm = (ym - y0) / hm;
  A.gr = (yr - y0) / hr;
  A.la = std::fabs(d0);
  for (int l = 0; l < VL; l++) {
    double sx = l & 1 ? .5 : -.5, sy = l & 2 ? .5 : -.5;
    A.chi[l] = milieu(m0 + sx * dm, r0 + sy * dr, x0 + A.gm * sx * dm + A.gr * sy * dr, d1);
    A.la = std::fmax(A.la, std::fabs(d1));
  }
  if (verb) {
    double u[NO];
    plT(P, x0, T, u);
    printf("   zero %.6f middle %.6f la %.3g T %.2f phi %.1f nu/eps %.2f lag/eps %.2f\n", x0, y0, A.la, T,
           std::atan2(u[O_IM], u[O_RE]) * 57.3, u[O_NU] / eps, std::atan2(u[O_GI], u[O_GR]) / eps);
  }
  return "";
}
// piece [xa,xb] of the arc (parameter in [-1,1]); bout: -1, 0, 1 (end of the arc or not); sg: sign found at the end
static std::string morceau(const Depart &D, const Arc &A, double m0, double dm, double r0, double dr, double xa, double xb, int bout,
                           int &sg, double &Em) {
  double xm = .5 * (xa + xb), xw = std::fmax(xb - xm, xm - xa);
  P3 mm[VL], rr[VL];
  Af am[VL], ar_[VL];
  Err er[VL];
  P3 par[NPAR + 1][VL];
  const double T = A.T;
  for (int l = 0; l < VL; l++) {
    double sx = l & 1 ? .5 : -.5, sy = l & 2 ? .5 : -.5;
    double x = A.chi[l] + A.la * xm;
    vector<vector<P3>> pu(DEG + 1, vector<P3>(DEG + 1));
    {
      P3 u = P3::var(1, sx, .5), v = P3::var(2, sy, .5), a(1.);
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
    // the arc: angle = x + la*(xw t) + slopes; continuous in t, and from a piece to the next one (same formula)
    P3 d = P3::var(0, 0, A.la * xw) + P3::var(1, 0, A.gm * dm * .5) + P3::var(2, 0, A.gr * dr * .5);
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
  int np = 0;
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
    np++;
  }
  static char bf[300];
  int sgl = 0;
  for (int l = 0; l < VL; l++) {
    P3 y[NE], o[NO];
    double E = er[l].norme();
    for (int i = 0; i < NE; i++) {
      for (int q = 0; q < NM; q++) y[i].c[q] = F.nd[i].c[0][q][l];
      y[i].r = E / er[l].w[i];
    }
    etatS<P3>(y, mm[l], rr[l], o);
    P3 ep = mm[l] * (1. + rr[l]);
    auto part = [&](const P3 &p, double a, double b) -> Iv {
      const T3 &tb = tab<3>();
      double c = .5 * (a + b), w = std::fmax(b - c, c - a);
      double ac = std::fabs(c) + w;
      double s0 = 0, s = p.r;
      static double pc[DEG + 1];
      pc[0] = 1;
      for (int k = 1; k <= DEG; k++) pc[k] = pc[k - 1] * c;
      Iv r(0.);
      for (int q = 0; q < NM; q++) {
        int e = tb.ex[q][0];
        int re = tb.ex[q][1] + tb.ex[q][2];
        double ab = std::fabs(p.c[q]);
        if (re == 0) {
          r = r + Iv(p.c[q] * pc[e]);
          if (e) {
            double k = e;
            for (int j = 1; j < e; j++) k *= ac;
            s += ab * k * w;
          }
        } else {
          double k = 1;
          for (int j = 0; j < e; j++) k *= ac;
          s += ab * k;
        }
        s0 += ab;
      }
      return r + pm(s + 1e-14 * s0);
    };
    P3 tg = GG * ep;
    tg = tg + (tg * tg * tg) * .4;
    Iv ei = ep.iv();
    double emax = ei.h;
    if (!(GG * emax < .35)) return "eps";
    P3 G = o[O_GI] + o[O_GR] * tg;
    P3 nv = o[O_NU] + CN * ep; // tan(g) <= g + .4 g^3 for g <= .35
    auto pos = [&](const P3 &p) { return p.iv().l > 0; };
    if (!(pos(o[O_L3]) && pos(o[O_L2]) && pos(o[O_V2]) && pos(o[O_V3]) && pos(o[O_C2]) && pos(o[O_C3]))) return "signs";
    if (!(pos(o[O_GR]) && G.iv().h < 0)) {
      snprintf(bf, 300, "G : %.3g", G.iv().h / emax);
      return bf;
    }
    if (!pos(nv)) {
      snprintf(bf, 300, "level %.3g", nv.iv().l / emax);
      return bf;
    }
    if (!pos(o[O_RE])) return "phi";
    Iv f;
    {
      double fc = std::atan2(o[O_IM].c[0], o[O_RE].c[0]);
      for (int s = -1; s <= 1; s += 2) {
        double e = 1e-4;
        bool ok = false;
        double a = fc;
        for (int i = 0; i < 40; i++, e *= 1.3) {
          a = fc + s * e;
          if (a <= .2 || a >= 1.3) break;
          Iv sn, cs;
          isc(a, sn, cs);
          P3 t = mid(cs) * o[O_IM] - mid(sn) * o[O_RE];
          t.r += 2e-15 * (o[O_IM].norm() + o[O_IM].r + o[O_RE].norm() + o[O_RE].r);
          Iv v = t.iv();
          if (s < 0 ? v.l > 0 : v.h < 0) {
            ok = true;
            break;
          }
        }
        if (!ok) return "phi";
        if (s < 0) f.l = a;
        else f.h = a;
      }
    }
    if (!(f.l > PHMIN && f.h < 1.0472)) {
      snprintf(bf, 300, "phi [%.3g,%.3g]", f.l, f.h);
      return bf;
    }
    Iv tp = enveloppe(thp, f, ei), tm = enveloppe(thm1, f, ei);
    double tp1 = tp.h + .6 * tp.h * tp.h, tm1 = tm.h + .6 * tm.h * tm.h;
    if (!(tp.h < .5 && tm.h < .5)) return "theta"; // e^t - 1 <= t + .6 t^2 for t <= .5
    const int K = 4;
    for (int k = 0; k < K; k++) {
      double a = -1 + 2. * k / K, b_ = -1 + 2. * (k + 1) / K;
      Iv p = part(o[O_P], a, b_), q = part(o[O_Q], a, b_), al = part(o[O_A], a, b_);
      if (!((p.h < tp.l || al.l > 0) && (q.h < tm.l || al.h < 0))) {
        snprintf(bf, 300, "arc p %.3g/%.3g q %.3g/%.3g al [%.3g,%.3g]", p.h / emax, tp.l / emax, q.h / emax, tm.l / emax, al.l / emax,
                 al.h / emax);
        return bf;
      }
    }
    if (bout) {
      Iv p = part(o[O_P], bout, bout), q = part(o[O_Q], bout, bout);
      int c = p.l > tp1 ? 1 : q.l > tm1 ? -1 : 0;
      if (!c) {
        snprintf(bf, 300, "end %d p %.3g/%.3g q %.3g/%.3g", bout, p.l / emax, tp1 / emax, q.l / emax, tm1 / emax);
        return bf;
      }
      if (sgl == 0) sgl = c;
      else if (sgl != c) return "sign of the end";
    }
  }
  sg = sgl;
  return "";
}
static int NMO = 4;
static Res certifie(double m0, double dm, double r0, double dr) {
  Res R{false, "", 0, 0, 0, 0};
  double t0 = tms();
  try {
    Arc A;
    R.pb = pilote(m0, dm, r0, dr, A);
    if (R.pb != "") return R;
    R.la = A.la;
    R.T = A.T;
    Depart D(m0, dm, r0, dr);
    int sg[2] = {0, 0};
    struct Mo {
      double a, b;
      int n;
    };
    vector<Mo> pile;
    for (int k = NMO - 1; k >= 0; k--) pile.push_back({-1 + 2. * k / NMO, -1 + 2. * (k + 1) / NMO, 0});
    int nm = 0;
    while (!pile.empty()) {
      Mo M = pile.back();
      pile.pop_back();
      int bout = M.a == -1 ? -1 : M.b == 1 ? 1 : 0;
      int s = 0;
      double E = 0;
      std::string pb;
      try {
        pb = morceau(D, A, m0, dm, r0, dr, M.a, M.b, bout, s, E);
      } catch (std::exception &e) { pb = e.what(); }
      R.E = std::fmax(R.E, E);
      if (verb) printf("     [%.4f,%.4f] E %.2g %s\n", M.a, M.b, E, pb.c_str());
      if (pb == "") {
        nm++;
        if (bout) sg[bout > 0] = s;
        continue;
      }
      if (M.n >= 3) {
        R.pb = pb;
        R.t = tms() - t0;
        return R;
      }
      double c = .5 * (M.a + M.b);
      pile.push_back({c, M.b, M.n + 1});
      pile.push_back({M.a, c, M.n + 1});
    }
    if (sg[0] * sg[1] != -1) {
      R.pb = "ends";
      R.t = tms() - t0;
      return R;
    }
    R.ok = true;
  } catch (std::exception &e) { R.pb = e.what(); }
  R.t = tms() - t0;
  return R;
}
static long nb_ = 0, ne = 0;
static void traite(double m0, double dm, double r0, double dr, int prof) {
  Res R = certifie(m0, dm, r0, dr);
  if (R.ok || verb)
    printf("%s %.17g %.17g %.17g %.17g la %.3g T %.3f E %.2g %.2fs %s\n", R.ok ? "OK" : "no", m0, dm, r0, dr, R.la, R.T, R.E,
           tms() * 0 + R.t, R.pb.c_str()),
        fflush(stdout);
  if (R.ok) {
    nb_++;
    return;
  }
  if (prof > 9) {
    ne++;
    printf("FAIL %.17g %.17g %.17g %.17g %s\n", m0, dm, r0, dr, R.pb.c_str());
    fflush(stdout);
    return;
  }
  bool cm = (prof % 2 == 0);
  for (int s = -1; s <= 1; s += 2)
    traite(cm ? m0 + s * .5 * dm : m0, cm ? .5 * dm : dm, cm ? r0 : r0 + s * .5 * dr, cm ? dr : .5 * dr, prof + 1);
}

static double Tp(double f, double e) { return TC * e / (f * f + TH * std::pow(e, 2. / 3)); }
static double Tm(double f, double e) {
  f = std::fabs(f);
  return (TA * std::pow(e * f, .25) - TB * f) / (1 + f * f * f / (TK * e)) - TP * e * f * f;
}
int suis(const Pil &P, double chi, double T, bool imp, FILE *g = 0) {
  double y[NE], t = 0, h = .05, o[NO];
  P.y0(chi, y);
  while (t < T * (1 - 1e-14)) P.pas(y, h, t, T, 1e-13);
  double e = P.m * (1 + P.ro), k = std::cbrt(e);
  double pi = 0;
  bool croise = false;
  int n = 0;
  while (t < T + 400 && ++n < 200000) {
    etatS<double>(y, P.m, P.ro, o);
    double p = .5 * std::log((1 + o[O_P]) / (1 + o[O_Q])), f = std::atan2(o[O_IM], o[O_RE]);
    double z = std::hypot(o[O_RE] - 1, o[O_IM]) / k;
    if (g) fprintf(g, "%.5f %.6f %.6f %.5f %.4f\n", t - T, f, p, o[O_NU] / e, z);
    if (imp && t >= pi) {
      printf("  t %.2f phi %.3f p/k %.4f walls [%.4f, %.4f] nu/eps %.3f Z %.3f\n", t - T, f, p / k, Tm(f, e) / k, Tp(f, e) / k, o[O_NU] / e,
             z);
      pi = t + (t - T < 4 ? 1 : t - T < 40 ? 4 : .5);
    }
    if (z < .1) return -2;
    if (p > Tp(f, e)) return 1;
    if (p < Tm(f, e)) return -1;
    if (h > .02) h = .02;
    P.pas(y, h, t, 1e9, 1e-13);
  }
  return 0;
}

// Numerical test (not rigorous). Two neighbouring orbits: one of them ends above the upper wall, the other one below the lower wall or
// close to the collision 2-3; they are brought together by bisection each time that they separate, so the limit orbit can be followed as
// long as we want.
static bool debut(const Pil &P, double chi, double *y) {
  double t = 0, h = .05, q, qp = 1e9;
  bool dep = false;
  P.y0(chi, y);
  int n = 0;
  double eps = P.m * (1 + P.ro), q0 = qS(eps), o[NO];
  while (++n < 4000) {
    if (!P.pas(y, h, t, 1e9, 1e-13)) return false;
    if (dep && h > .1) h = .1;
    double l3 = y[2] * y[7] - y[3] * y[6];
    q = 1 / (l3 * l3);
    if (q > qp && q < 50) dep = true;
    qp = q;
    if (dep && q > q0) break;
    if (t > 40) return false;
  }
  etatS<double>(y, P.m, P.ro, o);
  double ph = std::atan2(o[O_IM], o[O_RE]), lg = std::atan2(o[O_GI], o[O_GR]) / eps;
  return !(t < 9 || ph < .3 || ph > 1.05 || lg > -3.3 || lg < -16);
}
static int issue(const Pil &P, const double *y_) {
  double y[NE];
  memcpy(y, y_, sizeof y);
  double t = 0, h = .02, o[NO], eps = P.m * (1 + P.ro), kap = std::cbrt(eps);
  int n = 0;
  while (++n < 60000) {
    etatS<double>(y, P.m, P.ro, o);
    double p = .5 * std::log((1 + o[O_P]) / (1 + o[O_Q])), f = std::fabs(std::atan2(o[O_IM], o[O_RE]));
    if (f > 1.0472) return 9;
    if (p > thpd(f, eps)) return 1;
    if (p < -thmd(f, eps) || std::hypot(o[O_RE] - 1, o[O_IM]) < .1 * kap) return -1;
    if (!P.pas(y, h, t, 1e9, 1e-12)) return 0;
    if (h > .1) h = .1;
    if (t > 400) return 0;
  }
  return 0;
}
int main(int ac, char **av) {
  srand(ac > 1 ? atoi(av[1]) : 1);
  int N = ac > 2 ? atoi(av[2]) : 30, ok = 0;
  double m0_ = ac > 3 ? atof(av[3]) : .0005;
  for (int k = 0; k < N; k++) {
    double u = rand() / (double)RAND_MAX, r = rand() / (double)RAND_MAX;
    double m = m0_ * std::pow(.046875 / m0_, u);
    if (r < .002) r = .002;
    Pil P(m, r);
    double eps = m * (1 + r);
    double lo = 1 + 1e-6, hi = 3;
    auto g = [&](double d) {
      double M = 1 + eps, K = 1 / ((d - 1) * (d - 1));
      return M * (1 - 1 / (d * d * d)) - (m / d + r * m) * (K - 1 / (d * d) + 1);
    };
    for (int i = 0; i < 200; i++) {
      double a = .5 * (lo + hi);
      if (g(a) > 0) hi = a;
      else lo = a;
    }
    double pE = std::log(.5 * (lo + hi));
    double c = CHI0(m, r), y[NE];
    int pv = 0;
    double cv = 0, a = 0, b = 0;
    bool tr = false;
    double best = 1e9;
    for (int i = 0; i <= 240; i++) {
      double x = c - .024 + .0002 * i;
      int w = debut(P, x, y) ? issue(P, y) : 0;
      if (pv * w == -1 && std::fabs(x - c) < best) {
        best = std::fabs(x - c);
        a = cv;
        b = x;
        tr = true;
      }
      pv = w;
      cv = x;
    }
    if (!tr) {
      printf("m %.6f rho %.4f : no change of side\n", m, r);
      continue;
    }
    debut(P, a, y);
    int wa = issue(P, y);
    for (int i = 0; i < 44; i++) {
      double x = .5 * (a + b);
      if (!debut(P, x, y)) break;
      int w = issue(P, y);
      if (w == wa) a = x;
      else b = x;
    }
    double A[NE], B[NE];
    debut(P, a, A);
    debut(P, b, B);
    if (issue(P, A) * issue(P, B) != -1) {
      printf("m %.6f rho %.4f : lost\n", m, r);
      continue;
    }
    double T = 0, dmin = 1e9, fm = 0, phv = 1;
    int al = 0, re = 0;
    bool perdu = false;
    double o[NO];
    while (T < 30000 && dmin > 1e-3 && re < 4000) { // bisection between A and B
      for (int i = 0; i < 60; i++) {
        double d = 0;
        for (int j = 0; j < NE; j++) d = std::fmax(d, std::fabs(A[j] - B[j]));
        if (d < 1e-12) break;
        double C[NE];
        for (int j = 0; j < NE; j++) C[j] = .5 * (A[j] + B[j]);
        int w = issue(P, C);
        if (w == wa) memcpy(A, C, sizeof C);
        else if (w == -wa) memcpy(B, C, sizeof C);
        else {
          perdu = true;
          break;
        }
      }
      if (perdu) break;
      re++;
      for (int q = 0; q < 400; q++) {
        double t = 0, h = .02;
        while (t < .05 * (1 - 1e-12))
          if (!P.pas(A, h, t, .05, 1e-13)) break;
        t = 0;
        h = .02;
        while (t < .05 * (1 - 1e-12))
          if (!P.pas(B, h, t, .05, 1e-13)) break;
        T += .05;
        etatS<double>(A, P.m, P.ro, o);
        double p = .5 * std::log((1 + o[O_P]) / (1 + o[O_Q])), ph = std::atan2(o[O_IM], o[O_RE]);
        if (ph * phv < 0) al++;
        phv = ph;
        if (al) fm = std::fmax(fm, std::fabs(ph));
        dmin = std::fmin(dmin, std::hypot(p - pE, ph));
        double d = 0;
        for (int j = 0; j < NE; j++) d = std::fmax(d, std::fabs(A[j] - B[j]));
        if (d > 1e-7) break;
      }
    }
    bool bon = !perdu && dmin <= 1e-3;
    ok += bon;
    printf("m %.6f rho %.4f : %s, distance to E2 %.2g, %d syzygies, largest angle after the first one %.3f, time %.1f, %d restarts\n", m, r,
           bon ? "OK" : "?", dmin, al, fm, T, re);
    fflush(stdout);
  }
  printf("total %d out of %d\n", ok, N);
}
