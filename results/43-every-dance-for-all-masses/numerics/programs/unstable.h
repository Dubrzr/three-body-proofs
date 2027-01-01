// Local unstable manifold of L+* (zero angular momentum), for all the masses of a box: eta = P x + g(x) + w , |w| <= c2 |x|^2 for |x| <=
// EPS0 coefficients of g: polynomials in (m-m0)/dm, (rho-rho0)/dr
#pragma once
#include "poly.h"

typedef Po<2> P2;
typedef Po<3> P3;
static const int NS = 14;
static const double EPS0 = .045;
inline double mg(double x) { return std::fabs(x); }
inline double mg(const P2 &x) { return x.norm() + x.r; }
inline double c00(double x) { return x; }
inline double c00(const P2 &x) { return x.c[0]; }
template <class C> struct Se {
  C a[NS + 1][NS + 1];
  double rem;
  Se(double x = 0) {
    for (auto &r : a)
      for (auto &q : r) q = C(0.);
    a[0][0] = C(x);
    rem = 0;
  }
};
template <class C> Se<C> cst(const C &x) {
  Se<C> s;
  s.a[0][0] = x;
  return s;
}
template <class C> double nk(const Se<C> &f, int k) {
  double s = 0;
  for (int i = 0; i <= k; i++) s += mg(f.a[i][k - i]);
  return s;
}
template <class C> Se<C> operator+(const Se<C> &f, const Se<C> &g) {
  Se<C> h;
  for (int i = 0; i <= NS; i++)
    for (int j = 0; i + j <= NS; j++) h.a[i][j] = f.a[i][j] + g.a[i][j];
  h.rem = f.rem + g.rem;
  return h;
}
template <class C> Se<C> operator-(const Se<C> &f) {
  Se<C> h;
  for (int i = 0; i <= NS; i++)
    for (int j = 0; i + j <= NS; j++) h.a[i][j] = -f.a[i][j];
  h.rem = f.rem;
  return h;
}
template <class C> Se<C> operator-(const Se<C> &f, const Se<C> &g) { return f + (-g); }
template <class C> Se<C> operator*(const Se<C> &f, const Se<C> &g) {
  Se<C> h;
  double u[NS + 1], v[NS + 1];
  for (int k = 0; k <= NS; k++) {
    u[k] = nk(f, k);
    v[k] = nk(g, k);
  }
  for (int i = 0; i <= NS; i++)
    for (int j = 0; i + j <= NS; j++) {
      if (mg(f.a[i][j]) == 0) continue;
      for (int k = 0; i + j + k <= NS; k++)
        for (int l = 0; i + j + k + l <= NS; l++)
          if (mg(g.a[k][l]) != 0) h.a[i + k][j + l] = h.a[i + k][j + l] + f.a[i][j] * g.a[k][l];
    }
  double e[2 * NS + 2];
  e[0] = 1;
  for (int k = 1; k < 2 * NS + 2; k++) e[k] = e[k - 1] * EPS0;
  double t = 0, sf = 0, sg = 0;
  for (int k = 0; k <= NS; k++) {
    sf += u[k] * e[k];
    sg += v[k] * e[k];
    for (int l = NS + 1 - k; l <= NS; l++) t += u[k] * v[l] * e[k + l - NS - 1];
  }
  h.rem = t + f.rem * sg + g.rem * sf + f.rem * g.rem * e[NS + 1];
  return h;
}
template <class C> Se<C> operator*(double c, const Se<C> &f) {
  Se<C> h;
  for (int i = 0; i <= NS; i++)
    for (int j = 0; i + j <= NS; j++) h.a[i][j] = c * f.a[i][j];
  h.rem = std::fabs(c) * f.rem;
  return h;
}
template <class C> Se<C> operator*(const Se<C> &f, double c) { return c * f; }
template <class C> Se<C> operator+(const Se<C> &f, double c) {
  Se<C> h = f;
  h.a[0][0] = h.a[0][0] + C(c);
  return h;
}
template <class C> Se<C> operator-(const Se<C> &f, double c) { return f + (-c); }
template <class C> Se<C> car(const Se<C> &f) { return f * f; }
inline double invC(double x) { return 1 / x; }
inline P2 invC(const P2 &x) { return inv(x); }
inline double sqC(double x) { return std::sqrt(x); }
inline P2 sqC(const P2 &x) { return sqrt(x); }
// inverse and square root: approximate solution q degree by degree, then the remainder from the residual; inf = lower bound of |f| on the
// box
template <class C> double infS(const Se<C> &f) {
  double s = mg(f.a[0][0] - C(c00(f.a[0][0])));
  double e = 1;
  for (int k = 1; k <= NS; k++) {
    e *= EPS0;
    s += nk(f, k) * e;
  }
  s += f.rem * e * EPS0;
  return -(-std::fabs(c00(f.a[0][0])) + s);
}
template <class C> double supR(const Se<C> &e) {
  double s = 0, x = 1;
  for (int k = 0; k <= NS; k++) {
    s += nk(e, k) * x;
    x *= EPS0;
  }
  return s + e.rem * x;
}
// the coefficients of degree <= NS of the residual are zero up to rounding: we keep them as remainders of the coefficients of q
template <class C> void addr(C &x, double r);
template <> inline void addr<double>(double &, double) {}
template <> inline void addr<P2>(P2 &x, double r) { x.r += r; }
template <class C> Se<C> inv(const Se<C> &f) {
  C i0 = invC(f.a[0][0]);
  Se<C> q;
  for (int k = 0; k <= NS; k++)
    for (int i = 0; i <= k; i++) {
      int j = k - i;
      C s(k == 0 ? 1. : 0.);
      for (int p = 0; p <= i; p++)
        for (int r = 0; r <= j; r++)
          if (p + r > 0) s = s - f.a[p][r] * q.a[i - p][j - r];
      q.a[i][j] = s * i0;
    }
  // q is exact in the sense of coefficients (each coefficient has its remainder): 1 - f q = O(|x|^{NS+1}), bounded by the remainder of the
  // product
  Se<C> z = f;
  Se<C> e = z * q;
  q.rem = e.rem / infS(f);
  return q;
}
template <class C> Se<C> operator/(const Se<C> &f, const Se<C> &g) { return f * inv(g); }
template <class C> Se<C> sqrt(const Se<C> &f) {
  C w0 = sqC(f.a[0][0]);
  C i0 = invC(2. * w0);
  Se<C> w;
  w.a[0][0] = w0;
  for (int k = 1; k <= NS; k++)
    for (int i = 0; i <= k; i++) {
      int j = k - i;
      C s = f.a[i][j];
      for (int p = 0; p <= i; p++)
        for (int r = 0; r <= j; r++)
          if (p + r > 0 && p + r < k) s = s - w.a[p][r] * w.a[i - p][j - r];
      w.a[i][j] = s * i0;
    }
  Se<C> e = w * w;
  double inf = infS(f), iw = infS(w);
  if (!(inf > 0 && iw > 0)) throw runtime_error("sqrtS");
  w.rem = (e.rem + f.rem) / (-(-sqrtlo(inf) - iw));
  return w;
}
template <class C> Se<C> dx(const Se<C> &f, int v) {
  Se<C> h;
  for (int i = 0; i <= NS; i++)
    for (int j = 0; i + j <= NS; j++) {
      if (v == 0 && i > 0) h.a[i - 1][j] = double(i) * f.a[i][j];
      if (v == 1 && j > 0) h.a[i][j - 1] = double(j) * f.a[i][j];
    }
  return h;
} // exact polynomial
// forces at the scale r12 = 1, zero angular momentum, zero energy (branch sg)
template <class T> void nf(const T &z1, const T &z2, const T &h1, const T &h2, const T &m, const T &ro, int sg, T *o) {
  T un(1.);
  T m12 = un + m, m3 = ro * m, M = m12 + m3, im = un / m12, c1 = m * im;
  T a1 = z1 + c1, a2 = z1 - im;
  T q1 = car(a1) + car(z2), q2 = car(a2) + car(z2);
  T s1 = sqrt(q1), s2 = sqrt(q2);
  T i1 = un / (q1 * s1), i2 = un / (q2 * s2);
  T fx = m3 * (a2 * i2 - a1 * i1), fy = m3 * (z2 * i2 - z2 * i1);
  T Mi = M * im;
  T AXx = -(Mi * (a1 * i1 + m * (a2 * i2))), AXy = -(Mi * (z2 * i1 + m * (z2 * i2)));
  T Gx = AXx - (z1 * (fx - m12) - z2 * fy), Gy = AXy - (z1 * fy + z2 * (fx - m12));
  T ka = ro * car(m12) / M;
  T zz = car(z1) + car(z2);
  T A = un + ka * zz;
  T w = -(ka * (z1 * h2 - z2 * h1)) / A;
  T U0 = m12 * (un + ro * (un / s1 + m / s2));
  T B = ka * (z1 * h1 + z2 * h2);
  T e1 = h1 - w * z2, e2 = h2 + w * z1;
  T C = 0.5 * car(w) + 0.5 * (ka * (car(e1) + car(e2))) - U0;
  T D = sqrt(car(B) - 2. * (A * C));
  T s = sg > 0 ? T((D - B) / A) : T((-B - D) / A);
  o[0] = h1;
  o[1] = h2;
  o[2] = Gx - 0.5 * (s * h1) + 2. * (w * h2);
  o[3] = Gy - 0.5 * (s * h2) - 2. * (w * h1);
  o[4] = s;
  o[5] = w;
}
template <class T> T Tc(double x) { return T(x); }
template <class T> void dgL(const T &m, const T &ro, const T &s3, T A[2][2], T &M) {
  T m12 = m + 1., m3 = ro * m;
  M = m12 + m3;
  T q = 0.5 * s3;
  for (int j = 0; j < 2; j++) {
    T al = j == 0 ? T(.5) : q, be = j == 0 ? T(-.5) : q;
    T c = 3. * invC(m12);
    A[0][j] = c * (M * (0.5 * al - m * be * .5) - m3 * (al * (-m - .5) + be * (1. + m * .5)));
    A[1][j] = c * (M * (al * q + m * be * q) - m3 * (al * q + be * m * q));
  }
}
template <class T> void Pplus(const T &m, const T &ro, const T &s3, T P[2][2], T &M) {
  T A[2][2];
  dgL(m, ro, s3, A, M);
  T k2 = M * .125;
  T a = A[0][0] + k2, b = 0.5 * (A[0][1] + A[1][0]), d = A[1][1] + k2;
  T dt = sqC(a * d - b * b);
  T s = sqC(a + d + 2. * dt);
  T is = invC(s);
  T k = sqC(2. * M) * .25;
  P[0][0] = (a + dt) * is + k;
  P[1][1] = (d + dt) * is + k;
  P[0][1] = b * is;
  P[1][0] = P[0][1];
}
// residual eta' - Dh h along eta = h(x) = P x + g(x)
template <class C> void residu(const C &m, const C &ro, const C &s3, const Se<C> *g, Se<C> *E, C P[2][2], C &M) {
  Pplus(m, ro, s3, P, M);
  Se<C> z1, z2;
  z1.a[1][0] = C(1.);
  z2.a[0][1] = C(1.);
  z1.a[0][0] = (1. - m) * invC(2. * (1. + m));
  z2.a[0][0] = .5 * s3;
  Se<C> h1 = g[0], h2 = g[1];
  h1.a[1][0] = P[0][0];
  h1.a[0][1] = P[0][1];
  h2.a[1][0] = P[1][0];
  h2.a[0][1] = P[1][1];
  Se<C> o[6];
  nf(z1, z2, h1, h2, cst(m), cst(ro), -1, o);
  E[0] = o[2] - (dx(h1, 0) * h1 + dx(h1, 1) * h2);
  E[1] = o[3] - (dx(h2, 0) * h1 + dx(h2, 1) * h2);
}
static bool invmat(vector<vector<double>> A, vector<vector<double>> &B) {
  int n = A.size();
  B.assign(n, vector<double>(n, 0.));
  for (int i = 0; i < n; i++) B[i][i] = 1;
  for (int c = 0; c < n; c++) {
    int p = c;
    for (int r = c; r < n; r++)
      if (std::fabs(A[r][c]) > std::fabs(A[p][c])) p = r;
    if (std::fabs(A[p][c]) < 1e-13) return false;
    std::swap(A[p], A[c]);
    std::swap(B[p], B[c]);
    double i0 = 1 / A[c][c];
    for (int k = 0; k < n; k++) {
      A[c][k] *= i0;
      B[c][k] *= i0;
    }
    for (int r = 0; r < n; r++)
      if (r != c) {
        double f = A[r][c];
        if (f == 0) continue;
        for (int k = 0; k < n; k++) {
          A[r][k] -= f * A[c][k];
          B[r][k] -= f * B[c][k];
        }
      }
  }
  return true;
}
struct Depart {
  P2 m, ro, s3, P[2][2], M;
  Se<P2> g[2];
  double c2, e2;
  int nit;
  Depart(double m0, double dm, double r0, double dr) {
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
    Iv im = m.iv(), ir = ro.iv(), S3 = im + ir * im + ir * car(im), IM = 1. + im + ir * im;
    Iv ds = 1. - 3. * S3 / car(IM);
    if (ds.l < 0) ds.l = 0;
    if (ds.h < 0) ds.h = 0;
    Iv Dm = 1.5 * IM * (1. - sqrt(ds));
    Iv kk = sqrt(2. * IM) * .25, rt = sqrt(car(kk) + Dm);
    double lup = (kk + rt).l, lsm = (kk - rt).h;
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
    typedef Du<2> D;
    double ct = 1.3 * e2 / (2 * lup);
    bool ok = false;
    double pn = mg(P[0][0]) + mg(P[0][1]) + mg(P[1][1]);
    for (int it = 0; it < 12 && !ok; it++) {
      double he = pn * EPS0 + hp * EPS0 + ct * EPS0 * EPS0;
      D z1((1. - im) / (2. * (1. + im)) + pm(EPS0)), z2(.5 * s3.iv() + pm(EPS0)), h1(pm(he)), h2(pm(he)), o[6];
      h1.d[0] = Iv(1.);
      h2.d[1] = Iv(1.);
      nf(z1, z2, h1, h2, D(im), D(ir), -1, o);
      Iv hs = .5 * sqrt(2. * IM);
      double nb = std::sqrt(car(mag(o[2].d[0] - hs)) + car(mag(o[3].d[1] - hs)) + car(mag(o[2].d[1])) + car(mag(o[3].d[0])));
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
