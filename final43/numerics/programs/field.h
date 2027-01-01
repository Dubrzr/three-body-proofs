// Flow on the triple collision manifold (zero angular momentum, zero energy), regular at the collisions 1-2 and 1-3, and when m -> 0 or rho
// -> 0. m1 = 1, m2 = m, m3 = rho m ; q2-q1 = R u^2 , q3-q1 = R z^2 , R = r2+r3 (so |u|^2+|z|^2 = 1) ; P2, P3: barycentric momenta / mass ;
// a = conj(u) P2 sqrt(R), b = conj(z) P3 sqrt(R) E = R k3 + m D / r3 , k3 = (1+m3)|P3|^2/2 - 1/r3 , D = (ua).(zb) . Etat y =
// (u1,u2,z1,z2,a1,a2,b1,b2,E)
#pragma once
#include "poly.h"
template <class T> inline void cm(const T &a, const T &b, const T &c, const T &d, T &x, T &y) {
  x = a * c - b * d;
  y = a * d + b * c;
} // (a+ib)(c+id)
template <class T> inline void cb(const T &a, const T &b, const T &c, const T &d, T &x, T &y) {
  x = a * c + b * d;
  y = a * d - b * c;
} // conj(a+ib)(c+id)
template <class T> void naz(const T *y, const T &m, const T &ro, T *f, int jauge = 1) {
  T m3 = ro * m, p2 = 1. + m, p3 = 1. + m3;
  const T &u1 = y[0], &u2 = y[1], &z1 = y[2], &z2 = y[3], &a1 = y[4], &a2 = y[5], &b1 = y[6], &b2 = y[7], &E = y[8];
  T U1 = car(u1), U2 = car(u2), Z1 = car(z1), Z2 = car(z2);
  T r2 = U1 + U2, r3 = Z1 + Z2;
  T X1 = U1 - U2, X2 = 2. * (u1 * u2), Y1 = Z1 - Z2, Y2 = 2. * (z1 * z2);
  T x1 = X1 - Y1, x2 = X2 - Y2;
  T iq = inv(car(x1) + car(x2));
  T i1 = sqrt(iq), i3 = i1 * iq;
  T p1, p2_, s1, s2;
  cm(u1, u2, a1, a2, p1, p2_);
  cm(z1, z2, b1, b2, s1, s2);
  T D = p1 * s1 + p2_ * s2;
  T B = r2 * E + m * D, A = ro * (m * D + r3 * (m * i1 - E));
  T h1, h2, k1, k2;
  cb(u1, u2, s1, s2, h1, h2);
  cb(z1, z2, p1, p2_, k1, k2);
  T fu1 = 0.5 * (p2 * (r3 * a1) + m3 * h1), fu2 = 0.5 * (p2 * (r3 * a2) + m3 * h2), fz1 = 0.5 * (p3 * (r2 * b1) + m * k1),
    fz2 = 0.5 * (p3 * (r2 * b2) + m * k2);
  T K = r2 * r3 * i3;
  T c1, c2, d1, d2, e1, e2, g1, g2;
  cb(a1, a2, s1, s2, c1, c2);
  cb(u1, u2, x1, x2, d1, d2);
  cb(b1, b2, p1, p2_, e1, e2);
  cb(z1, z2, x1, x2, g1, g2);
  T Km3 = m3 * K, Km = m * K;
  T fa1 = A * u1 - 0.5 * (m3 * c1) - Km3 * d1, fa2 = A * u2 - 0.5 * (m3 * c2) - Km3 * d2, fb1 = B * z1 - 0.5 * (m * e1) + Km * g1,
    fb2 = B * z2 - 0.5 * (m * e2) + Km * g2;
  T C23 = X1 * s1 + X2 * s2, C32 = Y1 * p1 + Y2 * p2_;
  T g = 2. * (u1 * fu1 + u2 * fu2 + z1 * fz1 + z2 * fz2);
  T G2 = 0.5 * (p2 * ((car(a1) - car(a2)) * s1 + 2. * (a1 * a2) * s2)), G3 = 0.5 * (p3 * ((car(b1) - car(b2)) * p1 + 2. * (b1 * b2) * p2_));
  T fE = m * (C32 * (1. - B) - C23 * (1. - A) + r3 * G2 - r2 * G3 +
              i3 * (r2 * ((1. + m3 * r3) * (s1 * x1 + s2 * x2) + m * (r3 * (p1 * x1 + p2_ * x2))))) +
         g * E;
  T hg = 0.5 * g;
  if (!jauge) {
    f[0] = fu1 - hg * u1;
    f[1] = fu2 - hg * u2;
    f[2] = fz1 - hg * z1;
    f[3] = fz2 - hg * z2;
    f[4] = fa1;
    f[5] = fa2;
    f[6] = fb1;
    f[7] = fb2;
    f[8] = fE;
    return;
  }
  T W = -(u1 * fu2 - u2 * fu1 + z1 * fz2 - z2 * fz1); // gauge: horizontal motion on the sphere |u|^2+|z|^2 = 1
  f[0] = fu1 - hg * u1 - W * u2;
  f[1] = fu2 - hg * u2 + W * u1;
  f[2] = fz1 - hg * z1 - W * z2;
  f[3] = fz2 - hg * z2 + W * z1;
  f[4] = fa1 - W * a2;
  f[5] = fa2 + W * a1;
  f[6] = fb1 - W * b2;
  f[7] = fb2 + W * b1;
  f[8] = fE;
}
// initial state (zeta, eta) -> y, branch v<0
template <class T>
void versnaz(const T &z1, const T &z2, const T &h1, const T &h2, const T &m, const T &ro, const T &s, const T &w,
             T *y) { // s = sigma, w = omega (given by nf); scale r12 = 1, q2-q1 = 1
  T m12 = 1. + m, c = m / m12, m3 = ro * m, iM = inv(m12 + m3);
  T x1 = z1 + c, x2 = z2;
  T V1 = h1 + z1 * s - z2 * w + c * s, V2 = h2 + z1 * w + z2 * s + c * w;
  T a1 = ((1. + m3) * s - m3 * V1) * iM, a2 = ((1. + m3) * w - m3 * V2) * iM, B1 = ((1. + m) * V1 - m * s) * iM,
    B2 = ((1. + m) * V2 - m * w) * iM; // P2, P3
  T r = sqrt(car(x1) + car(x2));
  T q1 = sqrt(0.5 * (r + x1)), q2 = 0.5 * (x2 * inv(q1));
  T iR = inv(1. + r), n = sqrt(iR);
  T b1, b2;
  cb(q1, q2, B1, B2, b1, b2);
  y[0] = n;
  y[1] = T(0.);
  y[2] = n * q1;
  y[3] = n * q2;
  y[4] = a1;
  y[5] = a2;
  y[6] = b1;
  y[7] = b2;
  T s1, s2;
  cm(q1, q2, b1, b2, s1, s2);
  T D = a1 * s1 + a2 * s2;
  T k3 = (0.5 * ((1. + m3) * (car(b1) + car(b2))) - 1.) * inv(r);
  y[8] = (1. + r) * k3 + m * (D * inv(r));
}
