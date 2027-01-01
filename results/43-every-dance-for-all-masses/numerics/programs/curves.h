// The two walls: p = theta+(phi) and p = theta-(phi), for eps = m + m3. theta+ = C eps/(phi^2 + H eps^(2/3)) ; -theta- = (B phi - A (eps
// phi)^(1/4)) / (1 + phi^3/(K eps)) + P eps phi^2
#pragma once
#include "poly.h"
static const double TC = 1.5, TH = 1.6, TA = .2, TB = .6, TK = 1.157625, TP = .6; // K = 1.05^3
static inline Iv icbrt(const Iv &x) {
  double a = std::cbrt(x.l), b = std::cbrt(x.h);
  while (a * a * a > x.l) a = -((-a) * (1 - 1e-15));
  while (-((-b) * b * b) < x.h) b = b * (1 + 1e-15);
  return Iv(a, b);
}
static inline Iv rac4(const Iv &x) { return sqrt(sqrt(x)); }
static inline Iv thp(const Iv &f, const Iv &e) {
  Iv k = icbrt(e);
  return Iv(TC) * e / (car(f) + Iv(TH) * car(k));
}
static inline Iv thm1(const Iv &f, const Iv &e) {
  return (Iv(TB) * f - Iv(TA) * rac4(e * f)) / (Iv(1.) + f * car(f) / (Iv(TK) * e)) + Iv(TP) * e * car(f);
}
template <class F> static inline Iv enveloppe(F g, const Iv &f, const Iv &e) {
  const int N = 8;
  double l = 1e300, h = -1e300;
  for (int i = 0; i < N; i++)
    for (int j = 0; j < 2; j++) {
      double a = i == 0 ? f.l : f.l + (f.h - f.l) * i / N, b = i == N - 1 ? f.h : f.l + (f.h - f.l) * (i + 1) / N;
      double em = .5 * (e.l + e.h);
      Iv r = g(Iv(a, b), j ? Iv(em, e.h) : Iv(e.l, em));
      l = std::fmin(l, r.l);
      h = std::fmax(h, r.h);
    }
  return Iv(l, h);
}
static inline void isc(double x, Iv &s, Iv &c) {
  Iv X(x), X2 = car(X), t(1.);
  s = Iv(0.);
  c = Iv(0.);
  Iv p(1.);
  double f = 1;
  for (int k = 0; k < 24; k++) {
    Iv term = p * inv(Iv(f));
    if (k % 2 == 0) c = (k / 2) % 2 ? c - term : c + term;
    else s = (k / 2) % 2 ? s - term : s + term;
    p = p * X;
    f = f * (k + 1);
  }
  double r = 2e-20;
  s = s + pm(r);
  c = c + pm(r);
} // |x|<=1.5: remainder < 1.5^24/24! < 3e-20
