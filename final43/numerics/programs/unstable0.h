// Unstable manifold of L+* for m in a complex disc |m| <= m2: same computation as in unstable.h, bounds by norms
#pragma once
#include "error.h"
template <int D, class B> inline Dv<D, B> operator/(const Dv<D, B> &a, const Dv<D, B> &b) { return a * inv(b); }
#include "error.h"
#include "unstable.h"
#ifndef DVDIV
#define DVDIV
#endif
struct Depart0 {
  P2 m, ro, s3, P[2][2], M;
  Se<P2> g[2];
  double c2, e2;
  int nit;
  Depart0(double m0, double dm, double r0, double dr) {
    m = P2::var(0, m0, dm);
    ro = P2::var(1, r0, dr);
    s3 = P2(1.7320508075688772);
    s3.r = 4e-16;
    double P0_[2][2], M0;
    Pplus<double>(m0, r0, 1.7320508075688772, P0_, M0);
    double s = std::sqrt(2 * M0) / 2;
    double Q[2][2] = {{s - P0_[0][0], -P0_[0][1]}, {-P0_[1][0], s - P0_[1][1]}};
    vector<vector<vector<double>>> L(NS + 1);
    for (int k = 2; k <= NS; k++) {
      int n = 2 * (k + 1);
      vector<vector<double>> A(n, vector<double>(n, 0.));
      for (int c = 0; c < 2; c++)
        for (int i = 0; i <= k; i++) {
          int col = c * (k + 1) + i, j = k - i;
          A[col][col] += i * P0_[0][0] + j * P0_[1][1];
          if (i > 0) A[col - 1][col] += i * P0_[0][1];
          if (j > 0) A[col + 1][col] += j * P0_[1][0];
          for (int d = 0; d < 2; d++) A[d * (k + 1) + i][col] -= Q[d][c];
        }
      if (!invmat(A, L[k])) throw runtime_error("lin");
    }
    Se<P2> E[2];
    double pre = 1e9;
    for (nit = 0; nit < 30; nit++) {
      residu<P2>(m, ro, s3, g, E, P, M);
      double t = 0, e = 1;
      for (int k = 2; k <= NS; k++) {
        for (int c = 0; c < 2; c++)
          for (int i = 0; i <= k; i++) {
            for (int q = 0; q < P2::NM; q++) t += std::fabs(E[c].a[i][k - i].c[q]) * e;
          }
        e *= EPS0;
      }
      if (t < 1e-13 || (t > .3 * pre && t < 1e-9)) break;
      pre = t;
      if (!(t < 1e6)) throw runtime_error("series g");
      for (int k = 2; k <= NS; k++)
        for (int q = 0; q < P2::NM; q++) {
          int n = 2 * (k + 1);
          for (int c = 0; c < 2; c++)
            for (int i = 0; i <= k; i++) {
              double v = 0;
              for (int d = 0; d < n; d++) v += L[k][c * (k + 1) + i][d] * E[d / (k + 1)].a[d % (k + 1)][k - d % (k + 1)].c[q];
              g[c].a[i][k - i].c[q] += v;
            }
        }
    }
    // upper bound of |residual|/|x|^2: the coefficients of degree 0 and 1 are exactly zero (rest point, P solves the Riccati equation)
    double s0 = 0;
    for (int c = 0; c < 2; c++) {
      double s = 0, e = 1;
      for (int k = 2; k <= NS; k++) {
        s += nk(E[c], k) * e;
        e *= EPS0;
      }
      s += E[c].rem * e;
      s0 += s * s;
    }
    e2 = std::sqrt(s0);
    // m complex with modulus <= dm (m0 = 0), rho real: everything is bounded by the norms of the coefficients. P = Pc + dP : lambda_min(Re
    // P) >= lambda_min(Pc) - |dP|_F
    double pc[2][2], dv = 0;
    for (int a = 0; a < 2; a++)
      for (int b = 0; b < 2; b++) {
        pc[a][b] = c00(P[a][b]);
        double e = mg(P[a][b] - P2(pc[a][b]));
        dv += e * e;
      }
    dv = std::sqrt(dv) * 1.0000001 + 1e-14;
    double tr = .5 * (pc[0][0] + pc[1][1]), di = .5 * (pc[0][0] - pc[1][1]), of = .5 * (pc[0][1] + pc[1][0]);
    double lup = -(-(tr - std::sqrt(di * di + of * of)) + dv + 1e-13);
    P2 rk = sqrt(2. * M) * .25;
    double kc = c00(rk), dk = mg(rk - P2(kc));
    double lsm = 2 * kc + 2 * dk + 1e-14 - lup;
    double hp = 0, dg = 0, e = EPS0;
    for (int k = 2; k <= NS; k++) {
      double s = 0;
      for (int c = 0; c < 2; c++) {
        double q = nk(g[c], k);
        s += q * q;
      }
      s = std::sqrt(s);
      hp += s * e;
      dg += k * s * e;
      e *= EPS0;
    }
    typedef Dv<2, Af> D;
    Af am, ar_;
    am.a[0] = dm;
    ar_.c = r0;
    ar_.a[1] = dr;
    double ct = 1.3 * e2 / (2 * lup);
    bool ok = false;
    double pn = mg(P[0][0]) + mg(P[0][1]) + mg(P[1][1]);
    for (int it = 0; it < 12 && !ok; it++) {
      double he = pn * EPS0 + hp * EPS0 + ct * EPS0 * EPS0;
      Af un(1.);
      auto boule = [](double r) {
        Af q;
        q.r = r;
        return q;
      };
      Af i2 = inv(2. * (un + am));
      Af zc = (un - am) * i2;
      Af s3a;
      s3a.c = .5 * 1.7320508075688772;
      s3a.r = 4e-16;
      D z1(zc + boule(EPS0)), z2(s3a + boule(EPS0)), h1(boule(he)), h2(boule(he)), o[6];
      h1.d[0] = un;
      h2.d[1] = un;
      nf(z1, z2, h1, h2, D(am), D(ar_), -1, o);
      double hs = 2 * kc;
      auto mo = [](const Af &q) { return std::fabs(q.c) + q.s() + q.r; };
      double q0 = mo(o[2].d[0] - Af(hs)) + 2 * dk, q1 = mo(o[3].d[1] - Af(hs)) + 2 * dk, q2 = mo(o[2].d[1]), q3 = mo(o[3].d[0]);
      double nb = std::sqrt(q0 * q0 + q1 * q1 + q2 * q2 + q3 * q3);
      double den = -(-2 * lup + 2 * (hp + ct * EPS0) + lsm + nb + dg);
      if (!(den > 0)) {
        ct *= .5;
        continue;
      }
      double need = e2 / den;
      if (need <= ct) {
        c2 = ct;
        ok = true;
      } else ct = need * 1.2;
    }
    if (!ok) throw runtime_error("Wu");
  }
};
