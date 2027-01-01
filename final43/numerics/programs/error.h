// Propagation of the difference e(t,x) = exact solution - P(t,x): e' = A(t,x) e - D, A = mean of the Jacobian matrix on the segment
// [P,P+e]; e in Q.box(r) (method of Lohner, QR frame)
#pragma once
#include "system.h"
// affine forms in (t',x1,x2,x3), all in [-1,1], with a remainder
struct Af {
  double c, a[4], r;
  Af(double x = 0) : c(x), r(0) { a[0] = a[1] = a[2] = a[3] = 0; }
  Af(const Iv &v) {
    c = mid(v);
    r = rad(v);
    a[0] = a[1] = a[2] = a[3] = 0;
  }
  double s() const { return std::fabs(a[0]) + std::fabs(a[1]) + std::fabs(a[2]) + std::fabs(a[3]); }
};
static inline Af operator+(const Af &x, const Af &y) {
  Af o;
  o.c = x.c + y.c;
  double e = std::fabs(o.c);
  for (int i = 0; i < 4; i++) {
    o.a[i] = x.a[i] + y.a[i];
    e += std::fabs(o.a[i]);
  }
  o.r = x.r + y.r + U * e;
  return o;
}
static inline Af operator-(const Af &x) {
  Af o;
  o.c = -x.c;
  for (int i = 0; i < 4; i++) o.a[i] = -x.a[i];
  o.r = x.r;
  return o;
}
static inline Af operator-(const Af &x, const Af &y) { return x + (-y); }
static inline Af operator*(const Af &x, const Af &y) {
  Af o;
  o.c = x.c * y.c;
  double sx = x.s(), sy = y.s(), ax = std::fabs(x.c), ay = std::fabs(y.c);
  for (int i = 0; i < 4; i++) o.a[i] = x.c * y.a[i] + x.a[i] * y.c;
  o.r = sx * sy + x.r * (ay + sy + y.r) + y.r * (ax + sx) + 3 * U * (ax + sx) * (ay + sy);
  return o;
}
static inline Af car(const Af &x) { return x * x; }
static inline Af operator*(double k, const Af &x) {
  Af o;
  o.c = k * x.c;
  double e = std::fabs(o.c);
  for (int i = 0; i < 4; i++) {
    o.a[i] = k * x.a[i];
    e += std::fabs(o.a[i]);
  }
  o.r = std::fabs(k) * x.r + U * e;
  return o;
}
static inline Af operator+(const Af &x, double k) {
  Af o = x;
  o.c += k;
  o.r += U * std::fabs(o.c);
  return o;
}
static inline Af inv(const Af &x) {
  double H = x.s() + x.r, ac = std::fabs(x.c);
  double inf = -(-ac + H);
  if (!(inf > 0)) throw runtime_error("invAf");
  Af o;
  o.c = 1 / x.c;
  double k = -o.c * o.c;
  for (int i = 0; i < 4; i++) o.a[i] = k * x.a[i];
  o.r = H * H / (-((-ac) * ac) * inf) * 1.0000001 + x.r * std::fabs(k) * 1.0000001 + 4 * U * (std::fabs(o.c) + o.s());
  return o;
} // 1/(c+d) = 1/c - d/c^2 + d^2/(c^2 (c+d))
static inline Af sqrt(const Af &x) {
  double H = x.s() + x.r;
  double inf = -(-x.c + H);
  if (!(inf > 0)) throw runtime_error("sqrtAf");
  Af o;
  double w = std::sqrt(x.c);
  o.c = w;
  double k = .5 / w;
  for (int i = 0; i < 4; i++) o.a[i] = k * x.a[i];
  double si = sqrtlo(inf);
  double dn = -((-8.) * inf * si); /* minorant */
  dn = -(((-8.) * inf) * si);
  o.r = H * H / dn + x.r * k * 1.0000001 + 4 * U * (w + o.s());
  return o;
} // |sqrt(c+d)-sqrt c-d/(2 sqrt c)| <= d^2/(8 inf^{3/2})
template <int D, class B> struct Dv {
  B v, d[D];
  Dv(double x = 0) : v(x) {}
  Dv(const B &x) : v(x) {}
};
template <int D, class B> inline Dv<D, B> operator+(const Dv<D, B> &a, const Dv<D, B> &b) {
  Dv<D, B> r;
  r.v = a.v + b.v;
  for (int i = 0; i < D; i++) r.d[i] = a.d[i] + b.d[i];
  return r;
}
template <int D, class B> inline Dv<D, B> operator-(const Dv<D, B> &a) {
  Dv<D, B> r;
  r.v = -a.v;
  for (int i = 0; i < D; i++) r.d[i] = -a.d[i];
  return r;
}
template <int D, class B> inline Dv<D, B> operator-(const Dv<D, B> &a, const Dv<D, B> &b) { return a + (-b); }
template <int D, class B> inline Dv<D, B> operator*(const Dv<D, B> &a, const Dv<D, B> &b) {
  Dv<D, B> r;
  r.v = a.v * b.v;
  for (int i = 0; i < D; i++) r.d[i] = a.v * b.d[i] + a.d[i] * b.v;
  return r;
}
template <int D, class B> inline Dv<D, B> car(const Dv<D, B> &a) {
  Dv<D, B> r;
  r.v = a.v * a.v;
  B t = 2. * a.v;
  for (int i = 0; i < D; i++) r.d[i] = t * a.d[i];
  return r;
}
template <int D, class B> inline Dv<D, B> inv(const Dv<D, B> &a) {
  Dv<D, B> r;
  r.v = inv(a.v);
  B t = -(r.v * r.v);
  for (int i = 0; i < D; i++) r.d[i] = t * a.d[i];
  return r;
}
template <int D, class B> inline Dv<D, B> sqrt(const Dv<D, B> &a) {
  Dv<D, B> r;
  r.v = sqrt(a.v);
  B t = inv(2. * r.v);
  for (int i = 0; i < D; i++) r.d[i] = t * a.d[i];
  return r;
}
template <int D, class B> inline Dv<D, B> operator+(double c, const Dv<D, B> &a) {
  Dv<D, B> r = a;
  r.v = r.v + c;
  return r;
}
template <int D, class B> inline Dv<D, B> operator*(double c, const Dv<D, B> &a) {
  Dv<D, B> r;
  r.v = c * a.v;
  for (int i = 0; i < D; i++) r.d[i] = c * a.d[i];
  return r;
}
template <int D, class B> inline Dv<D, B> operator-(double c, const Dv<D, B> &a) {
  Dv<D, B> r = -a;
  r.v = r.v + c;
  return r;
}
typedef double M7[NE][NE];
static inline double n2(const M7 &A) { // |A|_2^4 = |G^2|_2 <= |G^2|_F , G = A^T A (plus an upper bound of the rounding errors)
  double f = 0;
  for (int i = 0; i < NE; i++)
    for (int j = 0; j < NE; j++) f += A[i][j] * A[i][j];
  if (!(f > 0)) return 0;
  double k = 1 / std::sqrt(f);
  M7 B, G;
  for (int i = 0; i < NE; i++)
    for (int j = 0; j < NE; j++) B[i][j] = A[i][j] * k;
  for (int i = 0; i < NE; i++)
    for (int j = i; j < NE; j++) {
      double s = 0;
      for (int q = 0; q < NE; q++) s += B[q][i] * B[q][j];
      G[i][j] = G[j][i] = s;
    }
  double g = 0;
  for (int i = 0; i < NE; i++)
    for (int j = 0; j < NE; j++) {
      double s = 0;
      for (int q = 0; q < NE; q++) s += G[i][q] * G[q][j];
      g += s * s;
    }
  return std::sqrt(f) * (std::sqrt(std::sqrt(std::sqrt(g) + 1e-13)) * (1 + 1e-12));
}

struct Err {
  M7 Q;
  double r[NE], w[NE], tu[NE]; // D e = Q z , |z_i| <= r_i , D = diag(w), w powers of 2; tu: upper bound of |e_i| during the whole last step
  void init(double E) {
    for (int i = 0; i < NE; i++) {
      w[i] = 1;
      for (int j = 0; j < NE; j++) Q[i][j] = i == j;
      r[i] = E;
    }
  }
  double norme() const {
    double s = 0;
    for (int i = 0; i < NE; i++) {
      double a = 0;
      for (int j = 0; j < NE; j++) a += std::fabs(Q[i][j]) * r[j];
      s += a * a;
    }
    double t = 0, g = 0;
    for (int j = 0; j < NE; j++) t += r[j] * r[j];
    for (int i = 0; i < NE; i++)
      for (int k = 0; k < NE; k++) {
        double u = 0, v = 0;
        for (int j = 0; j < NE; j++) {
          u += Q[j][i] * Q[j][k];
          v += (-Q[j][i]) * Q[j][k];
        }
        if (i == k) {
          u -= 1;
          v += 1;
        }
        double q = std::fmax(u, v);
        g += q * q;
      }
    return std::fmin(std::sqrt(s), std::sqrt(t) * (1 + std::sqrt(g)));
  }
  void poids(const double *n) {
    bool m = true;
    for (int i = 0; i < NE; i++)
      if (n[i] != w[i]) m = false;
    if (m) return;
    M7 P;
    for (int i = 0; i < NE; i++)
      for (int j = 0; j < NE; j++) P[i][j] = i == j ? n[i] / w[i] : 0;
    memcpy(w, n, sizeof w);
    applique(P, 0);
  }
  // e <- Psi e + ball(eta)
  void applique(const M7 &Psi, double eta) {
    M7 B;
    double er[NE];
    for (int i = 0; i < NE; i++) {
      er[i] = eta;
      for (int j = 0; j < NE; j++) {
        double s = 0, a = 0;
        for (int k = 0; k < NE; k++) {
          s += Psi[i][k] * Q[k][j];
          a += std::fabs(Psi[i][k] * Q[k][j]);
        }
        B[i][j] = s;
        er[i] += 12 * U * a * r[j];
      }
    }
    double ee = 0;
    for (int i = 0; i < NE; i++) ee += (er[i] - eta) * (er[i] - eta);
    ee = eta + std::sqrt(ee) * (1 + 1e-10); // total ball
    double L[NE];
    int od[NE];
    for (int j = 0; j < NE; j++) {
      od[j] = j;
      double s = 0;
      for (int i = 0; i < NE; i++) s += B[i][j] * B[i][j];
      L[j] = std::sqrt(s) * r[j];
    }
    std::sort(od, od + NE, [&](int a, int b) { return L[a] > L[b]; });
    M7 N;
    for (int c = 0; c < NE; c++) {
      double v[NE];
      for (int i = 0; i < NE; i++) v[i] = B[i][od[c]];
      for (int rep = 0; rep < 2; rep++)
        for (int p = 0; p < c; p++) {
          double s = 0;
          for (int i = 0; i < NE; i++) s += v[i] * N[i][p];
          for (int i = 0; i < NE; i++) v[i] -= s * N[i][p];
        }
      double s = 0;
      for (int i = 0; i < NE; i++) s += v[i] * v[i];
      s = std::sqrt(s);
      if (!(s > 1e-200)) throw runtime_error("QR");
      for (int i = 0; i < NE; i++) N[i][c] = v[i] / s;
    }
    // N almost orthogonal: N^{-1} = N^T + F , |F| <= g/(1-g) , g >= |N^T N - 1|
    double g = 0;
    for (int i = 0; i < NE; i++)
      for (int k = 0; k < NE; k++) {
        double u = 0, v = 0;
        for (int j = 0; j < NE; j++) {
          u += N[j][i] * N[j][k];
          v += (-N[j][i]) * N[j][k];
        }
        if (i == k) {
          u -= 1;
          v += 1;
        }
        double q = std::fmax(u, v);
        g += q * q;
      }
    g = std::sqrt(g);
    double F = g / (-(-1 + g)) * 1.0001;
    double nb = 0;
    for (int j = 0; j < NE; j++) {
      double s = 0;
      for (int i = 0; i < NE; i++) s += B[i][j] * B[i][j];
      nb += std::sqrt(s) * r[j];
    }
    double rn[NE];
    for (int i = 0; i < NE; i++) {
      double t = 0;
      for (int j = 0; j < NE; j++) {
        double u = 0, v = 0;
        for (int k = 0; k < NE; k++) {
          u += N[k][i] * B[k][j];
          v += (-N[k][i]) * B[k][j];
        }
        t += std::fmax(std::fabs(u), std::fabs(v)) * r[j];
      }
      rn[i] = t + (1 + F) * ee * 1.0000001 + F * nb;
    }
    memcpy(Q, N, sizeof N);
    memcpy(r, rn, sizeof rn);
  }
};
// affine enclosure of the state i around the times [ta,tb], lane l
static Af etat(const Flot &F, int i, double ta, double tb, int l, double E) {
  const Nd &N = F.nd[i];
  double tm = .5 * (ta + tb), dt = std::fmax(tb - tm, tm - ta);
  static const int *id0 = [] {
    static int d[4];
    int e[3] = {0, 0, 0};
    d[0] = 0;
    for (int v = 0; v < 3; v++) {
      e[0] = e[1] = e[2] = 0;
      e[v] = 1;
      d[v + 1] = tab<3>().id(e);
    }
    return d;
  }();
  Af o;
  double rr = E; // constant and linear coefficients in x at the time tm (Horner), remainder: derivatives
  double p[KT + 1];
  p[0] = 1;
  for (int k = 1; k <= KT; k++) p[k] = p[k - 1] * tb;
  double c0 = 0, d1 = 0;
  for (int k = KT; k >= 0; k--) {
    d1 = d1 * tm + c0;
    c0 = c0 * tm + N.c[k][0][l];
  }
  o.c = c0;
  o.a[0] = d1 * dt;
  double a0 = 0, r2 = 0;
  for (int k = 0; k <= KT; k++) {
    double a = std::fabs(N.c[k][0][l]);
    a0 += a * p[k] * (k + 1);
    if (k >= 2) r2 += .5 * k * (k - 1) * a * p[k - 2];
  }
  rr += r2 * dt * dt + 4 * U * a0 * (1 + dt * KT / (tb > 0 ? tb : 1));
  for (int v = 0; v < 3; v++) {
    int q = id0[v + 1];
    double s = 0, b = 0, g = 0;
    for (int k = KT; k >= 0; k--) s = s * tm + N.c[k][q][l];
    for (int k = 0; k <= KT; k++) {
      double a = std::fabs(N.c[k][q][l]);
      g += a * p[k] * (k + 1);
      if (k) b += k * a * p[k - 1];
    }
    o.a[v + 1] = s;
    rr += b * dt + 4 * U * g;
  }
  for (int q = 4; q < NM; q++)
    for (int k = 0; k <= KT; k++) rr += std::fabs(N.c[k][q][l]) * p[k];
  o.r = rr;
  return o;
}
// one step [0,h] cut into nb pieces; del: defect
static void propage(const Flot &F, Err &e, double h, int nb, int l, double del0, const Af &m, const Af &ro, double *stat = 0) {
  typedef Dv<NE, Af> D;
  static const Af un(1.);
  for (double &x : e.tu) x = 0;
  for (int q = 0; q < nb; q++) {
    double ta = h * q / nb, tb = h * (q + 1) / nb, tau = (tb - ta) * (1 + 1e-14);
    double del = 0;
    double wm = 0;
    for (int i = 0; i < NE; i++) wm = std::fmax(wm, e.w[i]);
    del = del0 * wm;
    double e0 = e.norme();
    double cp[NE], Ev[NE];
    for (int i = 0; i < NE; i++) {
      double a = 0;
      for (int j = 0; j < NE; j++) a += std::fabs(e.Q[i][j]) * e.r[j];
      a = std::fmin(a, e0) / e.w[i];
      cp[i] = a;
      Ev[i] = 1.3 * a + .15 * e0 / e.w[i] * tau + 2 * tau * del0 + 1e-300;
    }
    for (int es = 0;; es++) {
      D y[NE], f[NE];
      for (int i = 0; i < NE; i++) {
        y[i] = D(etat(F, i, ta, tb, l, Ev[i]));
        y[i].d[i] = un;
      }
      naz<D>(y, D(m), D(ro), f, 0);
      {
        bool bon = true;
        double nv[NE];
        for (int i = 0; i < NE; i++) {
          double s = del0;
          for (int j = 0; j < NE; j++) {
            const Af &a = f[i].d[j];
            s += (std::fabs(a.c) + a.s() + a.r) * Ev[j];
          }
          nv[i] = cp[i] + tau * s;
          if (!(nv[i] <= Ev[i])) bon = false;
        }
        if (!bon) {
          if (es > 9) throw runtime_error("tube");
          for (int i = 0; i < NE; i++) {
            if (!(nv[i] < .3)) throw runtime_error("wide tube");
            Ev[i] = std::fmax(Ev[i], 1.15 * nv[i]);
          }
          continue;
        }
      } // tube : c + tau (|A| Ev + del) <= Ev
      for (int i = 0; i < NE; i++) e.tu[i] = std::fmax(e.tu[i], Ev[i]);
      M7 C0, Ct, X;
      for (int i = 0; i < NE; i++)
        for (int j = 0; j < NE; j++) {
          const Af &a = f[i].d[j];
          double k = e.w[i] / e.w[j];
          C0[i][j] = a.c * k;
          Ct[i][j] = a.a[0] * k;
          X[i][j] = a.r * k;
        }
      double d = n2(X);
      for (int v = 1; v < 4; v++) {
        for (int i = 0; i < NE; i++)
          for (int j = 0; j < NE; j++) X[i][j] = f[i].d[j].a[v] * (e.w[i] / e.w[j]);
        d += n2(X);
      }
      double ct = n2(Ct), a = n2(C0) + ct + d;
      double at = a * tau, ex = std::exp(at) * 1.0000001;
      M7 S, S2, Psi;
      for (int i = 0; i < NE; i++)
        for (int j = 0; j < NE; j++) S[i][j] = C0[i][j] * tau;
      for (int i = 0; i < NE; i++)
        for (int j = 0; j < NE; j++) {
          double s = 0;
          for (int k = 0; k < NE; k++) s += S[i][k] * S[k][j];
          S2[i][j] = s;
        }
      for (int i = 0; i < NE; i++)
        for (int j = 0; j < NE; j++) {
          double s = 0;
          for (int k = 0; k < NE; k++) s += S[i][k] * S2[k][j];
          Psi[i][j] = (i == j) + S[i][j] + .5 * S2[i][j] + s / 6;
        }
      // Dyson series: order 1: d tau; order 2: a d tau^2 + ct a tau^2/3 (ct = size of the part which is linear in t' on the whole
      // interval); order 3: 3 a^2 (d+ct) tau^3/6; next orders: (a tau)^4/24 e^{a tau}
      double De =
          d * tau * (1 + at + .5 * at * at) + ct * tau * (at / 3 * 1.0001 + .5 * at * at) + at * at * at * at / 24 * ex + 2000 * U * ex;
      double eta = De * e0 + tau * ex * del;
      e.applique(Psi, eta);
      if (stat) {
        stat[0] += d * tau;
        stat[1] += De;
      }
      break;
    }
  }
}
