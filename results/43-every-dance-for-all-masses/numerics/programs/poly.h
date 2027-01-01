// Rigorous arithmetic: intervals, and polynomials in several variables on [-1,1]^NV with a remainder.
// The whole program runs with rounding towards +infinity (fesetround(FE_UPWARD)): a sum or a product of positive numbers is an upper bound,
// and each operation on a coefficient makes a relative error <= U = 2^-52.
#pragma once
#include <cmath>
#include <cfenv>
#include <cstdio>
#include <cstring>
#include <vector>
#include <stdexcept>
#include <functional>
#include <algorithm>
using std::runtime_error;
using std::vector;
inline double car(double x) { return x * x; }
inline double inv(double x) { return 1 / x; }
static const double U = 2.220446049250313e-16;
// ---------- intervals ----------
struct Iv {
  double l, h;
  Iv(double x = 0) : l(x), h(x) {}
  Iv(double a, double b) : l(a), h(b) {}
}; // l<=x<=h
static inline Iv operator+(const Iv &a, const Iv &b) { return Iv(-((-a.l) + (-b.l)), a.h + b.h); }
static inline Iv operator-(const Iv &a) { return Iv(-a.h, -a.l); }
static inline Iv operator-(const Iv &a, const Iv &b) { return Iv(-((-a.l) + b.h), a.h + (-b.l)); }
static inline Iv operator*(const Iv &a, const Iv &b) {
  double h = std::fmax(std::fmax(a.l * b.l, a.l * b.h), std::fmax(a.h * b.l, a.h * b.h));
  double m = std::fmax(std::fmax((-a.l) * b.l, (-a.l) * b.h), std::fmax((-a.h) * b.l, (-a.h) * b.h));
  return Iv(-m, h);
}
static inline Iv inv(const Iv &a) {
  if (!(a.l > 0 || a.h < 0)) throw runtime_error("div0");
  return Iv(-((-1.) / a.h), 1. / a.l);
}
static inline Iv operator/(const Iv &a, const Iv &b) { return a * inv(b); }
static inline double sqrtlo(double x) {
  if (!(x > 0)) return 0;
  double s = std::sqrt(x);
  while (s * s > x) s = -((-s) * (1 - U));
  return s;
} // s*s rounded upwards <= x
static inline Iv sqrt(const Iv &a) {
  if (!(a.l >= 0)) throw runtime_error("root");
  return Iv(sqrtlo(a.l), std::sqrt(a.h));
}
static inline Iv car(const Iv &a) {
  if (a.l >= 0) return Iv(-((-a.l) * a.l), a.h * a.h);
  if (a.h <= 0) return Iv(-((-a.h) * a.h), a.l * a.l);
  double m = std::fmax(-a.l, a.h);
  return Iv(0, m * m);
}
static inline double mag(const Iv &a) { return std::fmax(std::fabs(a.l), std::fabs(a.h)); }
static inline double mid(const Iv &a) { return .5 * (a.l + a.h); }
static inline double rad(const Iv &a) {
  double m = mid(a);
  return std::fmax(a.h - m, m - a.l);
}
static inline Iv pm(double r) { return Iv(-r, r); }
static inline Iv operator*(double c, const Iv &a) { return Iv(c) * a; }
static inline Iv operator+(double c, const Iv &a) { return Iv(c) + a; }
static inline Iv operator-(double c, const Iv &a) { return Iv(c) - a; }
static inline Iv operator+(const Iv &a, double c) { return Iv(c) + a; }
static inline Iv operator-(const Iv &a, double c) { return a + Iv(-c); }
static inline Iv operator*(const Iv &a, double c) { return Iv(c) * a; }
// ---------- first derivatives (forward mode) on intervals ----------
template <int D> struct Du {
  Iv v, d[D];
  Du(double x = 0) : v(x) {
    for (auto &q : d) q = Iv(0.);
  }
  Du(const Iv &x) : v(x) {
    for (auto &q : d) q = Iv(0.);
  }
};
template <int D> inline Du<D> operator+(const Du<D> &a, const Du<D> &b) {
  Du<D> r;
  r.v = a.v + b.v;
  for (int i = 0; i < D; i++) r.d[i] = a.d[i] + b.d[i];
  return r;
}
template <int D> inline Du<D> operator-(const Du<D> &a) {
  Du<D> r;
  r.v = -a.v;
  for (int i = 0; i < D; i++) r.d[i] = -a.d[i];
  return r;
}
template <int D> inline Du<D> operator-(const Du<D> &a, const Du<D> &b) {
  Du<D> r;
  r.v = a.v - b.v;
  for (int i = 0; i < D; i++) r.d[i] = a.d[i] - b.d[i];
  return r;
}
template <int D> inline Du<D> operator*(const Du<D> &a, const Du<D> &b) {
  Du<D> r;
  r.v = a.v * b.v;
  for (int i = 0; i < D; i++) r.d[i] = a.v * b.d[i] + a.d[i] * b.v;
  return r;
}
template <int D> inline Du<D> car(const Du<D> &a) {
  Du<D> r;
  r.v = car(a.v);
  Iv t = 2. * a.v;
  for (int i = 0; i < D; i++) r.d[i] = t * a.d[i];
  return r;
}
template <int D> inline Du<D> inv(const Du<D> &a) {
  Du<D> r;
  r.v = inv(a.v);
  Iv t = -car(r.v);
  for (int i = 0; i < D; i++) r.d[i] = t * a.d[i];
  return r;
}
template <int D> inline Du<D> operator/(const Du<D> &a, const Du<D> &b) { return a * inv(b); }
template <int D> inline Du<D> sqrt(const Du<D> &a) {
  Du<D> r;
  r.v = sqrt(a.v);
  Iv t = inv(2. * r.v);
  for (int i = 0; i < D; i++) r.d[i] = t * a.d[i];
  return r;
}
template <int D> inline Du<D> operator*(double c, const Du<D> &a) {
  Du<D> r;
  r.v = Iv(c) * a.v;
  for (int i = 0; i < D; i++) r.d[i] = Iv(c) * a.d[i];
  return r;
}
template <int D> inline Du<D> operator*(const Du<D> &a, double c) { return c * a; }
template <int D> inline Du<D> operator+(const Du<D> &a, double c) {
  Du<D> r = a;
  r.v = r.v + c;
  return r;
}
template <int D> inline Du<D> operator+(double c, const Du<D> &a) { return a + c; }
template <int D> inline Du<D> operator-(const Du<D> &a, double c) { return a + (-c); }
template <int D> inline Du<D> operator-(double c, const Du<D> &a) { return (-a) + c; }
// ---------- polynomials of total degree <= DEG in NV variables ----------
#ifndef DEG
#define DEG 6
#endif
constexpr int binom(int n, int k) { return k == 0 ? 1 : binom(n - 1, k - 1) * n / k; }
template <int NV> struct Tab {
  static const int NM = binom(DEG + NV, NV);
  int ex[NM][NV], dg[NM], deb[DEG + 2];
  double pw[NM];
  int nj[NM];
  short mp[NM][NM]; // mp[i][j], j<nj[i]: product monomial; pw = prod(e+1)
  Tab() {
    int n = 0;
    for (int d = 0; d <= DEG; d++) {
      deb[d] = n;
      int e[NV];
      std::function<void(int, int)> rec = [&](int v, int r) {
        if (v == NV - 1) {
          e[v] = r;
          for (int q = 0; q < NV; q++) ex[n][q] = e[q];
          dg[n] = d;
          pw[n] = 1;
          for (int q = 0; q < NV; q++) pw[n] *= e[q] + 1;
          n++;
          return;
        }
        for (int a = r; a >= 0; a--) {
          e[v] = a;
          rec(v + 1, r - a);
        }
      };
      rec(0, d);
    }
    deb[DEG + 1] = n;
    for (int i = 0; i < NM; i++) {
      nj[i] = deb[DEG - dg[i] + 1];
      for (int j = 0; j < nj[i]; j++) {
        int e[NV];
        for (int q = 0; q < NV; q++) e[q] = ex[i][q] + ex[j][q];
        mp[i][j] = id(e);
      }
    }
  }
  int id(const int *e) const {
    int d = 0;
    for (int q = 0; q < NV; q++) d += e[q];
    for (int i = deb[d]; i < deb[d + 1]; i++) {
      bool ok = true;
      for (int q = 0; q < NV; q++)
        if (ex[i][q] != e[q]) ok = false;
      if (ok) return i;
    }
    return -1;
  }
};
template <int NV> inline const Tab<NV> &tab() {
  static const Tab<NV> t;
  return t;
}
template <int NV> struct Po {
  static const int NM = Tab<NV>::NM;
  double c[NM];
  double r;
  Po(double x = 0) {
    memset(c, 0, sizeof c);
    c[0] = x;
    r = 0;
  }
  static Po var(int v, double c0, double c1) {
    Po p(c0);
    int e[NV] = {};
    e[v] = 1;
    p.c[tab<NV>().id(e)] = c1;
    return p;
  }
  double n1() const {
    double s = 0;
    for (int i = 1; i < NM; i++) s += std::fabs(c[i]);
    return s;
  }
  double norm() const { return n1() + std::fabs(c[0]); }
  Iv iv() const {
    double s = n1() + r;
    return Iv(c[0]) + pm(s);
  }
};
template <int NV> inline Po<NV> operator+(const Po<NV> &a, const Po<NV> &b) {
  Po<NV> o;
  double s = 0;
  for (int i = 0; i < Po<NV>::NM; i++) {
    o.c[i] = a.c[i] + b.c[i];
    s += std::fabs(o.c[i]);
  }
  o.r = a.r + b.r + U * s;
  return o;
}
template <int NV> inline Po<NV> operator-(const Po<NV> &a) {
  Po<NV> o;
  for (int i = 0; i < Po<NV>::NM; i++) o.c[i] = -a.c[i];
  o.r = a.r;
  return o;
}
template <int NV> inline Po<NV> operator-(const Po<NV> &a, const Po<NV> &b) {
  Po<NV> o;
  double s = 0;
  for (int i = 0; i < Po<NV>::NM; i++) {
    o.c[i] = a.c[i] - b.c[i];
    s += std::fabs(o.c[i]);
  }
  o.r = a.r + b.r + U * s;
  return o;
}
template <int NV> inline Po<NV> operator*(const Po<NV> &a, const Po<NV> &b) {
  const Tab<NV> &T = tab<NV>();
  Po<NV> o;
  for (int i = 0; i < Po<NV>::NM; i++) {
    double x = a.c[i];
    if (x == 0) continue;
    const short *m = T.mp[i];
    for (int j = 0; j < T.nj[i]; j++) o.c[m[j]] += x * b.c[j];
  }
  double na[DEG + 1] = {}, nb[DEG + 1] = {}, wa = 0, wb = 0;
  for (int i = 0; i < Po<NV>::NM; i++) {
    double x = std::fabs(a.c[i]), y = std::fabs(b.c[i]);
    na[T.dg[i]] += x;
    nb[T.dg[i]] += y;
    wa += x * T.pw[i];
    wb += y * T.pw[i];
  }
  double t = 0, sa = 0, sb = 0;
  for (int d = 0; d <= DEG; d++) {
    sa += na[d];
    sb += nb[d];
  }
  double q = 0;
  for (int d = 1; d <= DEG; d++) {
    q += nb[DEG + 1 - d];
    t += na[d] * q;
  }
  o.r = t + 2.0001 * U * wa * wb + sa * b.r + a.r * sb + a.r * b.r;
  return o;
}
template <int NV> inline Po<NV> operator*(double k, const Po<NV> &a) {
  Po<NV> o;
  double s = 0;
  for (int i = 0; i < Po<NV>::NM; i++) {
    o.c[i] = k * a.c[i];
    s += std::fabs(o.c[i]);
  }
  o.r = std::fabs(k) * a.r + U * s;
  return o;
}
template <int NV> inline Po<NV> operator*(const Po<NV> &a, double k) { return k * a; }
template <int NV> inline Po<NV> operator+(const Po<NV> &a, double k) {
  Po<NV> o = a;
  o.c[0] += k;
  o.r += U * std::fabs(o.c[0]);
  return o;
}
template <int NV> inline Po<NV> operator+(double k, const Po<NV> &a) { return a + k; }
template <int NV> inline Po<NV> operator-(const Po<NV> &a, double k) { return a + (-k); }
template <int NV> inline Po<NV> operator-(double k, const Po<NV> &a) { return (-a) + k; }
template <int NV> inline Po<NV> car(const Po<NV> &a) { return a * a; }
template <int NV> inline Po<NV> inv(const Po<NV> &a) {
  const Tab<NV> &T = tab<NV>();
  double inf = -(-std::fabs(a.c[0]) + a.n1() + a.r);
  if (!(inf > 0)) throw runtime_error("inv");
  Po<NV> q;
  double i0 = 1 / a.c[0];
  double ac[Po<NV>::NM] = {};
  ac[0] = 1;
  for (int l = 0; l < Po<NV>::NM; l++) {
    q.c[l] = ac[l] * i0;
    for (int j = 1; j < T.nj[l]; j++) ac[T.mp[l][j]] -= q.c[l] * a.c[j];
  }
  Po<NV> e = a * q - 1.;
  q.r = (e.norm() + e.r) / inf;
  return q;
}
template <int NV> inline Po<NV> operator/(const Po<NV> &a, const Po<NV> &b) { return a * inv(b); }
template <int NV> inline Po<NV> operator/(double a, const Po<NV> &b) { return a * inv(b); }
template <int NV> inline Po<NV> sqrt(const Po<NV> &a) {
  const Tab<NV> &T = tab<NV>();
  double inf = -(-a.c[0] + a.n1() + a.r);
  if (!(inf > 0)) throw runtime_error("sqrt");
  Po<NV> w;
  double w0 = std::sqrt(a.c[0]);
  double i0 = .5 / w0;
  w.c[0] = w0;
  for (int d = 1; d <= DEG; d++) {
    double ac[Po<NV>::NM];
    for (int l = T.deb[d]; l < T.deb[d + 1]; l++) ac[l] = a.c[l];
    for (int i = 1; i < T.deb[d]; i++)
      for (int j = T.deb[d - T.dg[i]]; j < T.deb[d - T.dg[i] + 1]; j++) ac[T.mp[i][j]] -= w.c[i] * w.c[j];
    for (int l = T.deb[d]; l < T.deb[d + 1]; l++) w.c[l] = ac[l] * i0;
  }
  Po<NV> e = a - w * w;
  double wi = -(-w0 + w.n1());
  if (!(wi > 0)) throw runtime_error("sqrt2");
  w.r = (e.norm() + e.r) / (-(-sqrtlo(inf) - wi));
  return w;
}
template <int NV> inline Po<NV> P0(const Po<NV> &a) {
  Po<NV> o = a;
  o.r = 0;
  return o;
}
