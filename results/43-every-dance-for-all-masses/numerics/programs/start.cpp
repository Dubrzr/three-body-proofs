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
enum { O_P, O_Q, O_A, O_RE, O_IM, O_GR, O_GI, O_L3, O_L2, O_V2, O_V3, O_NU, O_C2, O_C3, O_B, O_LR, NO };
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
  o[O_LR] = L3 * (M - m3) - m * (X1 * V2 - X2 * V1 + Y1 * v2 - Y2 * v1); /* moment nul : L2 (M-m) = -ro o[O_LR] */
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
  T sW = sqrt(1. + ro * (1. + m));
  T uL = (1. + m) * (car(sW) + sW + 1.) * inv(1. + sW);
  o[O_NU] = z[0] - uL;
} // (W^{3/2} - 1)/ro with W = 1 + ro(1+m), written without a division by ro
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
struct Arc {
  double chi[VL], gm, gr, la, T;
};
static double thpd(double f, double e) { return TC * e / (f * f + TH * std::pow(e, 2. / 3)); }
static double thmd(double f, double e) { return (TB * f - TA * std::pow(e * f, .25)) / (1 + f * f * f / (TK * e)) + TP * e * f * f; }
static double pT(const Pil &P, double chi, double T, double *o) { return plT(P, chi, T, o); }
static double zeroT(const Pil &Q, double T, double x0, double cible) {
  double x = x0;
  double u[NO];
  for (int i = 0; i < 16; i++) {
    double f = plT(Q, x, T, u) - cible, g = plT(Q, x + 1e-6, T, u) - cible;
    double st = f / ((g - f) / 1e-6);
    if (!(std::fabs(st) < 1e3)) return 1e9;
    if (std::fabs(st) > .002) st = st > 0 ? .002 : -.002;
    x -= st;
    if (std::fabs(st) < 1e-12) break;
  }
  return x;
}
static double milieuT(const Pil &Q, double T, double x, double &dl) {
  double u[NO];
  dl = 1e9;
  double z = zeroT(Q, T, x, 0);
  if (z > 1e8) return z;
  if (!(std::fabs(plT(Q, z, T, u)) < 1e-3)) return 1e9;
  double e = Q.m * (1 + Q.ro);
  double ph = std::atan2(u[O_IM], u[O_RE]);
  double tp = 1.1 * thpd(ph, e) / e + .1, tm = -1.1 * thmd(ph, e) / e - .1;
  double xp = zeroT(Q, T, z, tp), xm = zeroT(Q, T, z, tm);
  if (!(std::fabs(xp) < 9 && std::fabs(xm) < 9 && std::fabs(plT(Q, xp, T, u) - tp) < .02 && std::fabs(plT(Q, xm, T, u) - tm) < .02 &&
        xp > z && xm < z))
    return z;
  dl = .5 * (xp - xm);
  return .5 * (xp + xm);
}
static double sbeta(const double *o, double p) { return o[O_L3] + o[O_L2] * std::exp(2 * p); } // sign of beta
static double MARGE = .25;
static double jeu(const Pil &P, double T, double c,
                  double la) { // margin (in units of eps) of the conditions at the time T on the arc; negative: bad
  double e = P.m * (1 + P.ro);
  double mg = 1e9;
  bool pos = true, neg = true;
  {
    double o[NO];
    for (int s = -1; s <= 1; s += 2) {
      double p = plT(P, c + s * la, T, o);
      if (p > 1e8) return -9;
      double ph = std::atan2(o[O_IM], o[O_RE]);
      double b = s > 0 ? p - thpd(ph, e) / e : -p - thmd(ph, e) / e;
      if (!(b > .05)) return -8;
    }
  }
  for (int i = 0; i <= 12; i++) {
    double x = c + la * (-1 + i / 6.);
    double o[NO];
    double p = plT(P, x, T, o);
    if (p > 1e8) return -9;
    double ph = std::atan2(o[O_IM], o[O_RE]), lg = std::atan2(o[O_GI], o[O_GR]) / e;
    if (ph < .4 || ph > 1.045) return -9;
    if (!(o[O_L3] > .004 && o[O_LR] > .004 && -lg > GG + .2)) pos = false;
    if (!(sbeta(o, p * e) < -.004)) neg = false;
    if (!(o[O_V2] > .2 && o[O_V3] > .2)) return -9;
    double tp = thpd(ph, e) / e, tm = thmd(ph, e) / e, al = o[O_A] / e;
    {
      double bm = std::fmax(0., -o[O_B]), bp = std::fmax(0., o[O_B]);
      mg = std::fmin(mg, std::fmax(tp - p, al - 2 * tp / ph * bm));
      mg = std::fmin(mg, std::fmax(tm + p, -al - 1.3 * bp - 2 * tm / ph * bm));
    }
    mg = std::fmin(mg, MARGE * 1.0001 + (o[O_NU] / e + cns(e * 1.03) - (e < .029 ? .25 : .1)) * 20);
    if (ph < PHMIN + .02) return -9;
  }
  if (!pos && !neg) return -5;
  return mg;
}
static double TMIN = 11, TMAX = 19, LAMAX = .009;
static std::string pilote(double m0, double dm, double r0, double dr, Arc &A) {
  Pil P(m0, r0);
  double eps = m0 * (1 + r0);
  double c = CHI0(m0, r0);
  double x0 = 0, T = 0;
  bool ok = false;
  double o[NO];
  for (T = TMIN; T <= TMAX && !ok; T += .25) {
    double pv = 1e9, xv = 0, bs = 1e9, bx = 0;
    const int n = 60;
    for (int i = 0; i <= n; i++) {
      double x = c - .009 + .0003 * i;
      double p = plT(P, x, T, o);
      double ph = std::atan2(o[O_IM], o[O_RE]), lg = std::atan2(o[O_GI], o[O_GR]) / eps;
      if (p > 1e8 || ph < .4 || ph > 1.05 || lg > -3.2 || lg < -18 || std::fabs(p) > 60) {
        pv = 1e9;
        continue;
      }
      if (std::fabs(pv) < 1e8 && pv < 0 && p >= 0) {
        double z = zeroT(P, T, .5 * (x + xv), 0);
        if (std::fabs(z - x) < .002) {
          double sl = (plT(P, z + 1e-6, T, o) - plT(P, z - 1e-6, T, o)) / 2e-6;
          if (sl > 0 && sl < bs) {
            bs = sl;
            bx = z;
          }
        }
      }
      pv = p;
      xv = x;
    }
    if (bs > 2e5) continue;
    double la;
    double mi = milieuT(P, T, bx, la);
    if (!(la > 0 && la < LAMAX)) continue;
    double g = jeu(P, T, mi, la);
    if (verb > 1) printf("   T %.2f zero %.5f slope %.3g la %.3g play %.3g\n", T, bx, bs, la, g);
    if (g > MARGE) {
      ok = true;
      x0 = bx;
      break;
    }
  }
  if (!ok) return "branch";
  double d0, d1;
  double y0 = milieuT(P, T, x0, d0);
  double hm = 1e-3 * m0, hr = std::fmin(1e-3, .2 * r0);
  double ym = milieuT(Pil(m0 + hm, r0), T, x0, d1), yr = milieuT(Pil(m0, r0 + hr), T, x0, d1);
  A.T = T;
  A.gm = (ym - y0) / hm;
  A.gr = (yr - y0) / hr;
  A.la = std::fabs(d0);
  for (int l = 0; l < VL; l++) {
    double sx = l & 1 ? .5 : -.5, sy = l & 2 ? .5 : -.5;
    A.chi[l] = milieuT(Pil(m0 + sx * dm, r0 + sy * dr), T, x0 + A.gm * sx * dm + A.gr * sy * dr, d1);
    A.la = std::fmax(A.la, std::fabs(d1));
  }
  if (!(A.la < .06)) return "branch2";
  if (verb) {
    double u[NO];
    plT(P, x0, T, u);
    printf("   zero %.6f middle %.6f la %.3g T %.2f phi %.1f nu/eps %.2f lag/eps %.2f L3 %.4f\n", x0, y0, A.la, T,
           std::atan2(u[O_IM], u[O_RE]) * 57.3, u[O_NU] / eps, std::atan2(u[O_GI], u[O_GR]) / eps, u[O_L3]);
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
    P3 nv = o[O_NU] + cns(emax) * ep; // tan(g) <= g + .4 g^3 for g <= .35
    auto pos = [&](const P3 &p) { return p.iv().l > 0; };
    if (!(pos(o[O_V2]) && pos(o[O_V3]) && pos(o[O_RE]))) return "signs";
    if (!pos(nv)) {
      snprintf(bf, 300, "level %.3g", nv.iv().l / emax);
      return bf;
    }
    {
      P3 sb = o[O_L3] + o[O_L2] * car(1. + o[O_P]);
      bool bn = sb.iv().h < 0;
      bool lp = pos(o[O_L3]) && pos(o[O_LR]) && pos(o[O_C2]) && pos(o[O_C3]) && pos(o[O_GR]) && G.iv().h < 0;
      if (!bn && !lp) {
        snprintf(bf, 300, "signs L3 %.3g -L2 %.3g beta %.3g G %.3g", o[O_L3].iv().l, o[O_L2].iv().l, sb.iv().h, G.iv().h / emax);
        return bf;
      }
    }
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
    if (!(f.l > PHMIN && f.h < 1.0471975 - 3.2001 * emax)) {
      snprintf(bf, 300, "phi [%.3g,%.3g]", f.l, f.h);
      return bf;
    }
    Iv tp = enveloppe(thp, f, ei), tm = enveloppe(thm1, f, ei);
    double tp1 = tp.h + .6 * tp.h * tp.h, tm1 = tm.h + .6 * tm.h * tm.h;
    if (!(tp.h < .5 && tm.h < .5)) return "theta"; // e^t - 1 <= t + .6 t^2 for t <= .5
    // at the upper wall we need alpha - theta+' beta > 0 (0 <= -theta+' <= 2 theta+/phi) ; at the lower wall alpha - theta-' beta < 0 (-1.3
    // eps <= theta-' <= 2 (-theta-)/phi)
    const int K = 4;
    for (int k = 0; k < K; k++) {
      double a = -1 + 2. * k / K, b_ = -1 + 2. * (k + 1) / K;
      Iv p = part(o[O_P], a, b_), q = part(o[O_Q], a, b_), al = part(o[O_A], a, b_), be = part(o[O_B], a, b_);
      double bm = std::fmax(0., -be.l), bp = std::fmax(0., be.h);
      double dh = 2.0001 * tp.h / f.l * bm, db = 1.3001 * emax * bp + 2.0001 * tm.h / f.l * bm;
      if (!((p.h < tp.l || al.l > dh) && (q.h < tm.l || -al.h > db))) {
        snprintf(bf, 300, "arc p %.3g/%.3g q %.3g/%.3g al [%.3g,%.3g] %.2g %.2g", p.h / emax, tp.l / emax, q.h / emax, tm.l / emax,
                 al.l / emax, al.h / emax, dh / emax, db / emax);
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
static int NMO = 4, NHAL = 3;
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
      if (M.n >= NHAL) {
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
int main(int ac, char **av) {
  fesetround(FE_UPWARD);
  for (int i = 1; i < ac; i++) {
    std::string s = av[i];
    if (s == "-v") verb = 1;
    else if (s == "-vv") verb = 2;
    else if (s[0] == 'n') NMO = std::stoi(s.substr(2));
    else if (s[0] == 'g') MARGE = std::stod(s.substr(2));
    else if (s[0] == 'l') LAMAX = std::stod(s.substr(2));
    else if (s[0] == 'h') NHAL = std::stoi(s.substr(2));
  }
  std::string line;
  while (std::getline(std::cin, line)) {
    std::istringstream is(line);
    double m0, dm, r0, dr;
    if (!(is >> m0 >> dm >> r0 >> dr)) continue;
    double t0 = tms();
    long a = nb_, b = ne;
    traite(m0, dm, r0, dr, 0);
    printf("CELL %.17g %.17g %.17g %.17g boxes %ld failures %ld total %.1fs\n", m0, dm, r0, dr, nb_ - a, ne - b, tms() - t0);
    fflush(stdout);
  }
}
