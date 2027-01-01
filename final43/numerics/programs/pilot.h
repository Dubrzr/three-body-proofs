// Pilot in ordinary precision (not a part of the proof) for the system of field.h
#pragma once
#include <memory>
#include "neck.h"
#include "error.h"
#include "dop.h"
template <class T> void depart9(const T &z1, const T &z2, const T &h1, const T &h2, const T &m, const T &ro, T *y) {
  T o[6];
  nf<T>(z1, z2, h1, h2, m, ro, -1, o);
  versnaz<T>(z1, z2, h1, h2, m, ro, o[4], o[5], y);
}
// (nu, Re w, (Im w)^2, sign of the dilation)
template <class T> void lecol9(const T *y, const T &m, const T &ro, int j, T *o) {
  T r2 = car(y[0]) + car(y[1]), r3 = car(y[2]) + car(y[3]);
  T X1 = car(y[0]) - car(y[1]), X2 = 2. * (y[0] * y[1]), Y1 = car(y[2]) - car(y[3]), Y2 = 2. * (y[2] * y[3]);
  T p1, p2, s1, s2;
  cm(y[0], y[1], y[4], y[5], p1, p2);
  cm(y[2], y[3], y[6], y[7], s1, s2);
  T i2 = inv(r2), i3 = inv(r3);
  T m3 = ro * m, m12 = 1. + m, M = m12 + m3, c = m * inv(m12);
  T A1 = p1 * i2, A2 = p2 * i2, B1 = s1 * i3, B2 = s2 * i3;
  T v1 = m12 * A1 + m3 * B1, v2 = m12 * A2 + m3 * B2;
  T V1 = (1. + m3) * B1 + m * A1 - c * v1, V2 = (1. + m3) * B2 + m * A2 - c * v2;
  T Q1 = Y1 - c * X1, Q2 = Y2 - c * X2;
  T e1 = X1 * V1 - X2 * V2 - (Q1 * v1 - Q2 * v2), e2 = X1 * V2 + X2 * V1 - (Q1 * v2 + Q2 * v1);
  T n2 = (car(e1) + car(e2)) * i2;
  T a2 = car(r3 * i2), b2 = (car(X1 - Y1) + car(X2 - Y2)) * car(i2);
  T u;
  ush2(a2, b2, m, ro, u);
  T K = 1. + ro * (car(m12) * inv(M)) * ((car(Q1) + car(Q2)) * car(i2));
  o[0] = u - 0.5 * (sqrt(m12) * (n2 * inv(sqrt(M) * sqrt(K))));
  T re = X1 * Y1 + X2 * Y2, im = X1 * Y2 - X2 * Y1;
  T k = j == 3 ? car(i2) : car(i3);
  o[1] = re * k;
  o[2] = car(im * k);
  o[3] = X1 * A1 + X2 * A2 + ro * (Y1 * B1 + Y2 * B2);
}
struct Pil {
  double m, ro, M, P[2][2];
  Se<double> g[2];
  Pil(double m_, double r_) : m(m_), ro(r_) {
    M = 1 + m + ro * m;
    double s3 = 1.7320508075688772;
    for (int k = 2; k <= NS; k++) {
      Se<double> E[2];
      residu<double>(m, ro, s3, g, E, P, M);
      double s = std::sqrt(2 * M) / 2;
      double Q[2][2] = {{s - P[0][0], -P[0][1]}, {-P[1][0], s - P[1][1]}};
      int n = 2 * (k + 1);
      vector<vector<double>> A(n, vector<double>(n, 0.)), B;
      for (int c = 0; c < 2; c++)
        for (int i = 0; i <= k; i++) {
          int col = c * (k + 1) + i, j = k - i;
          A[col][col] += i * P[0][0] + j * P[1][1];
          if (i > 0) A[col - 1][col] += i * P[0][1];
          if (j > 0) A[col + 1][col] += j * P[1][0];
          for (int d = 0; d < 2; d++) A[d * (k + 1) + i][col] -= Q[d][c];
        }
      if (!invmat(A, B)) throw runtime_error("pilot");
      for (int c = 0; c < 2; c++)
        for (int i = 0; i <= k; i++) {
          double v = 0;
          for (int d = 0; d < n; d++) v += B[c * (k + 1) + i][d] * E[d / (k + 1)].a[d % (k + 1)][k - d % (k + 1)];
          g[c].a[i][k - i] = v;
        }
    }
  }
  void y0(double chi, double *y) const {
    double x = .99999999 * EPS0 * std::cos(chi), w = .99999999 * EPS0 * std::sin(chi);
    double px[NS + 1], py[NS + 1];
    px[0] = py[0] = 1;
    for (int k = 1; k <= NS; k++) {
      px[k] = px[k - 1] * x;
      py[k] = py[k - 1] * w;
    }
    double h[2] = {P[0][0] * x + P[0][1] * w, P[1][0] * x + P[1][1] * w};
    for (int c = 0; c < 2; c++)
      for (int k = NS; k >= 2; k--)
        for (int i = 0; i <= k; i++) h[c] += g[c].a[i][k - i] * px[i] * py[k - i];
    depart9<double>((1 - m) / (2 * (1 + m)) + x, .8660254037844386 + w, h[0], h[1], m, ro, y);
  }
  void F(const double *y, double *f) const { naz<double>(y, m, ro, f, 0); }
  bool pas(double *y, double &h, double &t, double tf, double tol) const {
    double K[13][NE], z[NE], u[NE];
    for (int it = 0; it < 60; it++) {
      double hh = t + h > tf ? tf - t : h;
      F(y, K[0]);
      for (int i = 1; i < 12; i++) {
        for (int k = 0; k < NE; k++) {
          double w = 0;
          for (int j = 0; j < i; j++) w += RA[i][j] * K[j][k];
          u[k] = y[k] + hh * w;
        }
        F(u, K[i]);
      }
      for (int k = 0; k < NE; k++) {
        double w = 0;
        for (int j = 0; j < 12; j++) w += RB[j] * K[j][k];
        z[k] = y[k] + hh * w;
      }
      F(z, K[12]);
      double e5 = 0, e3 = 0;
      bool bad = false;
      for (int k = 0; k < NE; k++) {
        double a = 0, b = 0;
        for (int j = 0; j < 13; j++) {
          a += R5[j] * K[j][k];
          b += R3[j] * K[j][k];
        }
        a /= tol;
        b /= tol;
        e5 += a * a;
        e3 += b * b;
        if (!(z[k] == z[k])) bad = true;
      }
      double er = (e5 > 0 || e3 > 0) ? hh * e5 / std::sqrt((e5 + .01 * e3) * NE) : 0;
      if (bad || !(er <= 1)) {
        h = bad ? hh * .3 : hh * std::fmax(.2, .9 * std::pow(er, -1. / 8));
        if (!(h > 1e-9)) return false;
        continue;
      }
      memcpy(y, z, sizeof z);
      t += hh;
      double fa = er > 0 ? .9 * std::pow(er, -1. / 8) : 6;
      h = std::fmin(.2, hh * std::fmin(6., std::fmax(.3, fa)));
      return true;
    }
    return false;
  }
  bool flot(double *y, double T, double tol = 1e-12) const {
    double t = 0, h = .05;
    int n = 0;
    while (t < T * (1 - 1e-15)) {
      if (++n > 4000 || !pas(y, h, t, T, tol)) return false;
    }
    return true;
  }
  // o = {entry time, X, Z, exit time, side, min(r2,r3), min r23}; returns 1 if the orbit enters the neck (side = -1,+1; 2: no exit), 0
  // otherwise
  int arc(double chi, const Col &c, double *o, double tmax = 40, double tol = 1e-10) const {
    double y[NE], yp[NE], t = 0, h = .05, w[4];
    y0(chi, y);
    bool in = false;
    o[5] = o[6] = 1e9;
    o[4] = 2;
    int n = 0;
    while (t < tmax && ++n < 3000) {
      memcpy(yp, y, sizeof y);
      double tp = t;
      if (!pas(y, h, t, 1e9, tol)) return -1;
      double r2 = y[0] * y[0] + y[1] * y[1], r3 = y[2] * y[2] + y[3] * y[3];
      double x1 = y[0] * y[0] - y[1] * y[1] - y[2] * y[2] + y[3] * y[3], x2 = 2 * (y[0] * y[1] - y[2] * y[3]);
      o[5] = std::fmin(o[5], std::fmin(r2, r3));
      if (!in) o[6] = std::fmin(o[6], std::sqrt(x1 * x1 + x2 * x2));
      lecol9<double>(y, m, ro, c.j, w);
      if (!in && w[0] >= c.g && w[3] > 0) {
        double lo = tp, hi = t, ya[NE];
        for (int k = 0; k < 12; k++) {
          double q = .5 * (lo + hi);
          memcpy(ya, yp, sizeof y);
          double tt = tp, hh = q - tp;
          while (tt < q - 1e-15) {
            hh = q - tt;
            if (!pas(ya, hh, tt, q, tol)) return -1;
          }
          lecol9<double>(ya, m, ro, c.j, w);
          if (w[0] >= c.g && w[3] > 0) hi = q;
          else lo = q;
        }
        o[0] = hi;
        o[1] = w[1];
        o[2] = std::sqrt(std::fmax(0., w[2]));
        if (!(w[1] > c.wm && w[1] < c.wp && w[2] < c.zb * c.zb)) {
          o[3] = t;
          o[4] = 0;
          return 0;
        }
        in = true;
        lecol9<double>(y, m, ro, c.j, w);
      }
      if (in) {
        if (w[1] < c.wm) {
          o[3] = t;
          o[4] = -1;
          return 1;
        }
        if (w[1] > c.wp) {
          o[3] = t;
          o[4] = 1;
          return 1;
        }
      }
    }
    o[3] = t;
    return in ? 1 : 0;
  }
  bool centre(const Col &c, double chi, double w, double &x) const {
    double o[7];
    arc(chi, c, o);
    double c0 = o[4], a = chi, b = chi, ca = c0, cb = c0;
    for (int it = 0; it < 24 && ca * cb != -1; it++) {
      arc(chi - w, c, o);
      double p = o[4];
      arc(chi + w, c, o);
      double q = o[4];
      if (std::fabs(c0) == 1) {
        if (p == -c0) {
          a = chi - w;
          ca = p;
          b = chi;
          cb = c0;
          break;
        }
        if (q == -c0) {
          b = chi + w;
          cb = q;
          a = chi;
          ca = c0;
          break;
        }
        if (p == 0 && q == 0) return false;
      } else {
        if (std::fabs(p) == 1) {
          a = chi - w;
          ca = p;
        }
        if (std::fabs(q) == 1) {
          b = chi + w;
          cb = q;
        }
      }
      w *= 1.6;
      if (w > .3) return false;
    }
    if (ca * cb != -1) return false;
    for (int it = 0; it < 46; it++) {
      double q = .5 * (a + b);
      arc(q, c, o);
      if (std::fabs(o[4]) != 1) {
        if (o[4] == 2) {
          x = q;
          return true;
        }
        return false;
      }
      if (o[4] == ca) a = q;
      else b = q;
    }
    x = .5 * (a + b);
    return true;
  }
};
struct Traj {
  vector<double> J, X[3], D, Y, dY[3];
  double tau;
};
struct Bouts {
  double la;
  Traj b[2];
  bool ok;
}; // J: Jacobian matrices; X: their derivatives in (chi, m, rho); D: weights
struct Conn {
  std::shared_ptr<Traj> tr;
  std::shared_ptr<vector<Bouts>> bo;
  int j;
  double chi, gm, gr, larg, Dm, Dr, Dc, mind, min23, cout, tin, la, base, score;
  int cg;
  Col co;
  double m_ = -1, r_ = 0;
  int nc = 0;
  int K = 1;
};
// weights by blocks (u,z,a,b,E) which balance the matrix (Osborne), smoothed on slices of time, rounded to powers of 2
static void equilibre(Traj &T, int tranche, double cx) {
  static const int bl[NE] = {0, 0, 1, 1, 2, 2, 3, 3, 4};
  int n = T.J.size() / (NE * NE);
  T.D.assign(n * NE, 1.);
  for (int s = 0; s < n; s += tranche) {
    double N[5][5] = {};
    int e = std::min(n, s + tranche);
    for (int i = s; i < e; i++)
      for (int a = 0; a < NE; a++)
        for (int b = 0; b < NE; b++) {
          double q = T.J[NE * NE * i + NE * a + b];
          N[bl[a]][bl[b]] += q * q;
          (void)cx;
        }
    double l[5] = {};
    for (int it = 0; it < 40; it++)
      for (int p = 0; p < 5; p++) {
        double r = 1e-30, c = 1e-30;
        for (int q = 0; q < 5; q++)
          if (q != p) {
            r += N[p][q] * std::exp(2 * (l[p] - l[q]));
            c += N[q][p] * std::exp(2 * (l[q] - l[p]));
          }
        l[p] += .25 * std::log(c / r);
      }
    double m = .5 * (l[0] + l[1]);
    for (int i = s; i < e; i++)
      for (int a = 0; a < NE; a++) T.D[NE * i + a] = std::exp2(std::round((l[bl[a]] - m) / std::log(2.)));
  }
}
