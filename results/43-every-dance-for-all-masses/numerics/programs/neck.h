// The neck around E_j (forces at the scale r12 = 1). w = d1 = zeta + m/m12 for j = 3, w = 1/d1 for j = 2. Rectangle wm < Re w < wp, |Im w|
// < zb; threshold of energy gam.
#pragma once
#include "unstable.h"
struct Col {
  int j;
  double g, wm, wp, zb, f, a, b;
};
template <class T> void ush2(const T &a2, const T &b2, const T &m, const T &ro, T &u) {
  T A = a2 + m * b2, B = 1. / sqrt(a2) + m / sqrt(b2);
  u = A * (1. + ro * B) / (sqrt(1. + ro * A) + 1.) + B;
}
inline Iv operator/(double a, const Iv &b) { return Iv(a) * inv(b); }
// sign of Re w'' where Re w' = 0: p0 for |eta| = 0, p1 for the largest |eta| (nu = gam); affine in |eta|^2
template <class T> void portes(const T &w1, const T &w2, const T &m, const T &ro, double gam, int j, T &u, T &p0, T &p1) {
  T d1, d2, a2, b2;
  if (j == 3) {
    d1 = w1;
    d2 = w2;
    a2 = car(d1) + car(d2);
    b2 = car(d1 - 1.) + car(d2);
  } else {
    T n0 = car(w1) + car(w2);
    T i = 1. / n0;
    d1 = w1 * i;
    d2 = -(w2 * i);
    a2 = i;
    b2 = (car(w1 - 1.) + car(w2)) * i;
  }
  ush2(a2, b2, m, ro, u);
  T m12 = 1. + m, m3 = ro * m, M = m12 + m3, c = m / m12;
  T z1 = d1 - c, z2 = d2;
  T b1 = d1 - 1.;
  T i1 = 1. / (a2 * sqrt(a2)), i2 = 1. / (b2 * sqrt(b2));
  T fx = m3 * (b1 * i2 - d1 * i1), fy = m3 * (d2 * i2 - d2 * i1);
  T k = M / m12;
  T Ax = -(k * (d1 * i1 + m * b1 * i2)), Ay = -(k * (d2 * i1 + m * d2 * i2));
  T Gx = Ax - (z1 * (fx - m12) - z2 * fy), Gy = Ay - (z1 * fy + z2 * (fx - m12));
  T ka = ro * car(m12) / M, K = 1. + ka * (car(z1) + car(z2));
  T e2 = 2. * sqrt(M * K / m12) * (u - gam);
  if (j == 3) {
    p0 = Gx;
    p1 = Gx - 2. * ka * z1 / K * e2;
    return;
  }
  T q1 = car(d1) - car(d2), q2 = 2. * d1 * d2, n = car(a2);
  p0 = -((Gx * q1 + Gy * q2) / n);
  T Q2 = e2 / n;
  T et1 = q2, et2 = -q1;
  T om = -(ka * (z1 * et2 - z2 * et1) / K);
  p1 = p0 + Q2 * (2. * om - 2. * d1);
}
static bool verifcol(const Iv &m, const Iv &ro, const Col &c, int &nev) {
  nev = 0;
  int j = c.j;
  std::function<bool(double, double, int)> haut = [&](double a, double b, int d) -> bool {
    if (++nev > 3000) return false;
    Iv w1(a, b), w2(c.zb), u;
    {
      Iv n0 = car(w1) + car(w2), n1 = car(w1 - 1.) + car(w2);
      if (j == 3) ush2(n0, n1, m, ro, u);
      else {
        Iv i = 1. / n0;
        ush2(i, n1 * i, m, ro, u);
      }
    }
    if (u.h < c.g) return true;
    if (d >= 9) return false;
    double q = (a + b) / 2;
    return haut(a, q, d + 1) && haut(q, b, d + 1);
  };
  if (!haut(c.wm, c.wp, 0)) return false;
  for (int s = -1; s <= 1; s += 2) {
    double x = s < 0 ? c.wm : c.wp;
    std::function<bool(double, double, int)> po = [&](double a, double b, int d) -> bool {
      if (++nev > 3000) return false;
      Iv u, p0, p1;
      portes(Iv(x), Iv(a, b), m, ro, c.g, j, u, p0, p1);
      if (u.h < c.g) return true;
      if ((Iv(double(s)) * p0).l > 0 && (Iv(double(s)) * p1).l > 0) return true;
      if (d >= 10) return false;
      double q = (a + b) / 2;
      return po(a, q, d + 1) && po(q, b, d + 1);
    };
    if (!po(0, c.zb, 0)) return false;
  }
  return true;
}
// ---------- pilot in ordinary precision (not a part of the proof) ----------
static double Gcol(double d, double m, double ro) {
  double m12 = 1 + m, c = m / m12, z = d - c, m3 = ro * m, M = m12 + m3;
  double i1 = 1 / (d * std::fabs(d)), i2 = 1 / ((d - 1) * std::fabs(d - 1));
  return -(M / m12) * (i1 + m * i2) - z * (m3 * (i2 - i1) - m12);
} // force along the line
static double Eul(int j, double m, double ro) {
  double a, b;
  if (j == 3) {
    a = 1e-7;
    b = 1 - 1e-7;
  } else {
    a = 1 + 1e-7;
    b = 60;
  }
  double fa = Gcol(a, m, ro);
  for (int i = 0; i < 90; i++) {
    double c = .5 * (a + b), f = Gcol(c, m, ro);
    if ((f > 0) == (fa > 0)) a = c;
    else b = c;
  }
  double d = .5 * (a + b);
  return j == 3 ? d : 1 / d;
}
static double udeb(int j, double w1, double w2, double m, double ro) {
  double u;
  double n0 = w1 * w1 + w2 * w2, n1 = (w1 - 1) * (w1 - 1) + w2 * w2;
  if (j == 3) ush2<double>(n0, n1, m, ro, u);
  else ush2<double>(1 / n0, n1 / n0, m, ro, u);
  return u;
}
static bool okcol(const Col &c, double m, double ro, int n) {
  for (int i = 0; i < n; i++)
    if (udeb(c.j, c.wm + (c.wp - c.wm) * i / (n - 1), c.zb, m, ro) >= c.g) return false;
  for (int s = -1; s <= 1; s += 2)
    for (int i = 0; i < n; i++) {
      double u, p, q;
      portes<double>(s < 0 ? c.wm : c.wp, c.zb * i / (n - 1), m, ro, c.g, c.j, u, p, q);
      if (u >= c.g && std::fmin(s * p, s * q) <= 0) return false;
    }
  return true;
}
static bool choix(int j, double m, double ro, double dm, double dr, Col &c, double f0 = .1, double amax = 1, double bmax = 1) {
  double E = Eul(j, m, ro), uL = udeb(3, .5, std::sqrt(3.) / 2, m, ro), uE = udeb(j, E, 0, m, ro);
  static const double fs[] = {.1, .15, .2, .25, .3, .35, .4, .5, .6, .7}, zs[] = {.2, .3, .4, .5, .6, .7},
                      as[] = {.05, .08, .12, .16, .2, .25, .3, .35, .4};
  Iv im(-(-std::fmax(1e-12, -(dm - m)))), ir;
  im = Iv(std::fmax(0., -(dm - m)), std::fmin(1., m + dm));
  ir = Iv(std::fmax(0., -(dr - ro)), std::fmin(1., ro + dr));
  for (double f : fs) {
    if (f < f0) continue;
    vector<std::pair<double, Col>> L;
    for (double z : zs)
      for (double a : as)
        for (double b : as) {
          if (a > amax || b > bmax) continue;
          Col q{j, uL + f * (uE - uL), E * (1 - 2 * a), E + (1 - E) * 2 * b, z, f, a, b};
          if (okcol(q, m, ro, 17)) L.push_back({-std::fmin(q.wp - E, E - q.wm) - .1 * std::fmax(q.wp - E, E - q.wm), q});
        }
    std::sort(L.begin(), L.end(), [](const std::pair<double, Col> &a, const std::pair<double, Col> &b) { return a.first < b.first; });
    int n = 0, nev;
    for (auto &x : L) {
      if (++n > 12) break;
      if (verifcol(im, ir, x.second, nev)) {
        c = x.second;
        return true;
      }
    }
  }
  return false;
}

static bool refait(const Col &s, double m, double ro, double dm, double dr, Col &c) {
  double E = Eul(s.j, m, ro), uL = udeb(3, .5, std::sqrt(3.) / 2, m, ro), uE = udeb(s.j, E, 0, m, ro);
  c = Col{s.j, uL + s.f * (uE - uL), E * (1 - 2 * s.a), E + (1 - E) * 2 * s.b, s.zb, s.f, s.a, s.b};
  Iv im(std::fmax(0., -(dm - m)), std::fmin(1., m + dm)), ir(std::fmax(0., -(dr - ro)), std::fmin(1., ro + dr));
  int nev;
  return okcol(c, m, ro, 13) && verifcol(im, ir, c, nev);
}
// all the valid necks in a grid of settings
static vector<Col> cols(int j, double m, double ro, double dm, double dr) {
  static const double fs[] = {.1, .15, .2, .25, .3, .35, .4, .5, .6}, as[] = {.08, .14, .22, .35}, bs[] = {.06, .1, .16, .25, .35},
                      zs[] = {.7, .5, .35, .25};
  vector<Col> L;
  double E = Eul(j, m, ro), uL = udeb(3, .5, std::sqrt(3.) / 2, m, ro), uE = udeb(j, E, 0, m, ro);
  for (double a : as)
    for (double b : bs) {
      int n = 0;
      for (double f : fs) {
        bool ok = false;
        for (double z : zs) {
          Col s{j, uL + f * (uE - uL), E * (1 - 2 * a), E + (1 - E) * 2 * b, z, f, a, b}, c;
          if (!okcol(s, m, ro, 13)) continue;
          if (refait(s, m, ro, dm, dr, c)) {
            L.push_back(c);
            ok = true;
            break;
          }
        }
        if (ok && ++n >= 2) break;
      }
    }
  return L;
}
