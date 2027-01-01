// Rigorous integration of a bundle of orbits: y(t,x) = sum c_{k,i} t^k x^i + e, |e| <= Er (Euclidean norm), x in [-1,1]^3. Four bundles at
// a time (SIMD lanes).
// 1. Taylor series in t whose coefficients are polynomials in x (ordinary arithmetic); 2. upper bound of the defect P' - f(P); 3.
// differential inequality.
#pragma once
#include "poly.h"
#ifndef KT
#define KT 18
#endif
#define VL 4
typedef double V __attribute__((vector_size(8 * VL)));
static inline V vs(double x) {
  V v;
  for (int i = 0; i < VL; i++) v[i] = x;
  return v;
}
static inline V vabs(V a) { return a < 0 ? -a : a; }
static inline V vmax(V a, V b) { return a > b ? a : b; }
static inline double hmax(V a) {
  double m = a[0];
  for (int i = 1; i < VL; i++) m = std::fmax(m, a[i]);
  return m;
}
typedef Tab<3> T3;
static const int NM = T3::NM;
struct Nd {
  V c[KT + 1][NM];
  V rem, S, St;
  V T[KT + 1][DEG + 1], C[KT + 2][DEG + 2];
}; // T: norms by order in t and degree in x (with h^k); C: cumulated sums; St: weighted norm for the rounding errors
struct Pa {
  int n;
  int id[NM];
  V c[NM];
  V r, S, St;
  V T[DEG + 1];
  void set(const Po<3> *p) {
    const T3 &t = tab<3>();
    n = 0;
    S = St = vs(0);
    for (int l = 0; l < VL; l++) r[l] = p[l].r;
    for (V &x : T) x = vs(0);
    for (int i = 0; i < NM; i++) {
      bool z = true;
      V q;
      for (int l = 0; l < VL; l++) {
        q[l] = p[l].c[i];
        if (q[l] != 0) z = false;
      }
      if (z) continue;
      id[n] = i;
      c[n++] = q;
      V a = vabs(q);
      S += a;
      St += a * t.pw[i];
      T[t.dg[i]] += a;
    }
  }
}; // parameter: polynomial in x, constant in t (one for each lane)
enum { ETAT, MUL, LIN, PLI, INV, RAC };
struct Op {
  int ty, c;
  int n;
  int a[6];
  double w[6];
  double w0;
  int p[6];
};
struct Flot {
  vector<Nd> nd;
  vector<Op> op;
  vector<Pa> pa;
  int ne;
  vector<int> f; // f[i]: node of the derivative of the state i
  int et() {
    op.push_back({ETAT, (int)nd.size(), 0});
    nd.emplace_back();
    return nd.size() - 1;
  }
  int mul(int a, int b, double w = 1) {
    Op o{MUL, (int)nd.size(), 2};
    o.a[0] = a;
    o.a[1] = b;
    o.w0 = w;
    op.push_back(o);
    nd.emplace_back();
    return nd.size() - 1;
  }
  int lin(double w0, vector<std::pair<double, int>> t) {
    Op o{LIN, (int)nd.size(), (int)t.size()};
    o.w0 = w0;
    for (size_t i = 0; i < t.size(); i++) {
      o.w[i] = t[i].first;
      o.a[i] = t[i].second;
    }
    op.push_back(o);
    nd.emplace_back();
    return nd.size() - 1;
  }
  int pli(vector<std::pair<int, int>> t) {
    Op o{PLI, (int)nd.size(), (int)t.size()};
    for (size_t i = 0; i < t.size(); i++) {
      o.p[i] = t[i].first;
      o.a[i] = t[i].second;
    }
    op.push_back(o);
    nd.emplace_back();
    return nd.size() - 1;
  } // sum pa[p]*nd[a]
  int inv(int a) {
    Op o{INV, (int)nd.size(), 1};
    o.a[0] = a;
    op.push_back(o);
    nd.emplace_back();
    return nd.size() - 1;
  }
  int rac(int a) {
    Op o{RAC, (int)nd.size(), 1};
    o.a[0] = a;
    op.push_back(o);
    nd.emplace_back();
    return nd.size() - 1;
  }
  static void inv0(const V *a, V *q) {
    const T3 &t = tab<3>();
    V z[NM];
    memset(z, 0, sizeof z);
    z[0] = vs(1);
    V i0 = 1. / a[0];
    for (int l = 0; l < NM; l++) {
      q[l] = z[l] * i0;
      for (int j = 1; j < t.nj[l]; j++) z[t.mp[l][j]] -= q[l] * a[j];
    }
  }
  static V vsq(V a) {
    V r;
    for (int i = 0; i < VL; i++) r[i] = std::sqrt(a[i]);
    return r;
  }
  static inline void acc(V *o, const V *a, const V *b) {
    const T3 &t = tab<3>();
    for (int i = 0; i < NM; i++) {
      V x = a[i];
      const short *m = t.mp[i];
      int n = t.nj[i];
      for (int j = 0; j < n; j++) o[m[j]] += x * b[j];
    }
  }
  void ordre(int k) {
    static thread_local V z[NM];
    for (const Op &o : op) {
      if (o.ty == ETAT) continue;
      V *c = nd[o.c].c[k];
      switch (o.ty) {
      case MUL: {
        memset(z, 0, sizeof z);
        const Nd &A = nd[o.a[0]], &B = nd[o.a[1]];
        if (o.a[0] == o.a[1]) {
          for (int k1 = 0; 2 * k1 < k; k1++) acc(z, A.c[k1], A.c[k - k1]);
          for (int i = 0; i < NM; i++) z[i] = z[i] + z[i];
          if (k % 2 == 0) acc(z, A.c[k / 2], A.c[k / 2]);
        } else
          for (int k1 = 0; k1 <= k; k1++) acc(z, A.c[k1], B.c[k - k1]);
        for (int i = 0; i < NM; i++) c[i] = o.w0 * z[i];
        break;
      }
      case LIN: {
        for (int i = 0; i < NM; i++) {
          V s = vs(0);
          for (int q = 0; q < o.n; q++) s += o.w[q] * nd[o.a[q]].c[k][i];
          c[i] = s;
        }
        if (k == 0) c[0] += o.w0;
        break;
      }
      case PLI: {
        const T3 &t = tab<3>();
        memset(c, 0, sizeof(V) * NM);
        for (int q = 0; q < o.n; q++) {
          const Pa &p = pa[o.p[q]];
          const V *a = nd[o.a[q]].c[k];
          for (int u = 0; u < p.n; u++) {
            const short *m = t.mp[p.id[u]];
            int n = t.nj[p.id[u]];
            V x = p.c[u];
            for (int j = 0; j < n; j++) c[m[j]] += x * a[j];
          }
        }
        break;
      }
      case RAC: {
        const Nd &A = nd[o.a[0]];
        Nd &W = nd[o.c];
        const T3 &t = tab<3>();
        static thread_local V i2[NM];
        if (k == 0) {
          V w0 = vsq(A.c[0][0]);
          V h = .5 / w0;
          W.c[0][0] = w0;
          for (int d = 1; d <= DEG; d++) {
            for (int l = t.deb[d]; l < t.deb[d + 1]; l++) z[l] = A.c[0][l];
            for (int i = 1; i < t.deb[d]; i++)
              for (int j = t.deb[d - t.dg[i]]; j < t.deb[d - t.dg[i] + 1]; j++) z[t.mp[i][j]] -= W.c[0][i] * W.c[0][j];
            for (int l = t.deb[d]; l < t.deb[d + 1]; l++) W.c[0][l] = z[l] * h;
          }
        } else {
          V dw[NM];
          for (int i = 0; i < NM; i++) dw[i] = 2. * W.c[0][i];
          inv0(dw, i2);
          memset(z, 0, sizeof z);
          for (int k1 = 1; 2 * k1 < k; k1++) acc(z, W.c[k1], W.c[k - k1]);
          for (int i = 0; i < NM; i++) z[i] = z[i] + z[i];
          if (k % 2 == 0) acc(z, W.c[k / 2], W.c[k / 2]);
          for (int i = 0; i < NM; i++) z[i] = A.c[k][i] - z[i];
          V y[NM];
          memset(y, 0, sizeof y);
          acc(y, z, i2);
          memcpy(c, y, sizeof y);
        }
        break;
      }
      case INV: {
        const Nd &A = nd[o.a[0]];
        Nd &Q = nd[o.c];
        if (k == 0) {
          inv0(A.c[0], Q.c[0]);
        } else {
          memset(z, 0, sizeof z);
          for (int k1 = 1; k1 <= k; k1++) acc(z, A.c[k1], Q.c[k - k1]);
          static thread_local V y[NM];
          memset(y, 0, sizeof y);
          acc(y, z, Q.c[0]);
          for (int i = 0; i < NM; i++) c[i] = -y[i];
        }
        break;
      }
      }
    }
  }
  void norme(Nd &n, double h, int K) {
    const T3 &t = tab<3>();
    V hk = vs(1);
    n.S = n.St = vs(0);
    for (int k = 0; k <= KT; k++) {
      for (int d = 0; d <= DEG; d++) n.T[k][d] = vs(0);
      if (k <= K) {
        for (int i = 0; i < NM; i++) {
          V a = vabs(n.c[k][i]) * hk;
          n.T[k][t.dg[i]] += a;
          n.St += a * (t.pw[i] * (k + 1));
        }
        for (int d = 0; d <= DEG; d++) n.S += n.T[k][d];
      }
      hk *= h;
    }
  }
  void cumul(Nd &n, int K) { // C[a][b] = sum of the T[k][d] with k>=a or d>=b, 0<=a<=K+1, 0<=b<=DEG+1
    static thread_local V R[KT + 2][DEG + 2];
    for (int a = 0; a <= K + 1; a++)
      for (int b = 0; b <= DEG + 1; b++) {
        V s = vs(0);
        (void)R;
        if (b <= DEG)
          for (int d = DEG; d >= b; d--) s += a > 0 ? (V)(n.T[a - 1][d]) : vs(0);
        R[a][b] = s;
      } // R[a][b] = sum for d>=b of T[a-1][d]
    V tot[KT + 2];
    tot[K + 1] = vs(0);
    for (int a = K; a >= 0; a--) {
      V s = vs(0);
      for (int d = 0; d <= DEG; d++) s += n.T[a][d];
      tot[a] = tot[a + 1] + s;
    }
    for (int b = 0; b <= DEG + 1; b++) {
      V s = vs(0);
      for (int a = 0; a <= K + 1; a++) {
        if (a > 0) s += R[a][b];
        n.C[a][b] = tot[a] + s;
      }
    }
  }
  V queue(const Nd &A, const Nd &B, int K) {
    V t = vs(0);
    for (int k = 0; k <= K; k++)
      for (int d = 0; d <= DEG; d++) t += A.T[k][d] * B.C[K + 1 - k][DEG + 1 - d];
    return t;
  } // terms of degree > DEG or of order > K
  V prem(const Nd &A, const Nd &B, int K) { return queue(A, B, K) + 2.0001 * U * A.St * B.St + A.S * B.rem + A.rem * B.S + A.rem * B.rem; }
  // pass of the remainders on [0,h]; gives the defect (norm) in del
  V defaut(double h) {
    const int K = KT - 1;
    for (const Op &o : op) {
      Nd &N = nd[o.c];
      norme(N, h, K);
      switch (o.ty) {
      case ETAT: {
        V s = vs(0);
        double hk = 1;
        for (int k = 0; k < KT; k++) hk *= h;
        for (int i = 0; i < NM; i++) s += vabs(N.c[KT][i]);
        N.rem = s * hk;
        break;
      }
      case MUL:
        N.rem = std::fabs(o.w0) * prem(nd[o.a[0]], nd[o.a[1]], K) + U * N.S;
        break;
      case LIN: {
        V r = vs(0), s = vs(std::fabs(o.w0));
        for (int q = 0; q < o.n; q++) {
          double w = std::fabs(o.w[q]);
          r += w * nd[o.a[q]].rem;
          s += w * nd[o.a[q]].S;
        }
        N.rem = r + (o.n + 2) * U * s;
        break;
      }
      case PLI: {
        V r = vs(0);
        for (int q = 0; q < o.n; q++) {
          const Pa &p = pa[o.p[q]];
          const Nd &A = nd[o.a[q]];
          V t = vs(0);
          for (int d = 1; d <= DEG; d++) {
            V s = vs(0);
            for (int e = DEG + 1 - d; e <= DEG; e++)
              for (int k = 0; k <= K; k++) s += A.T[k][e];
            t += p.T[d] * s;
          }
          r += t + (o.n + 1) * 1.0001 * U * p.St * A.St * 2. + p.S * A.rem + p.r * (A.S + A.rem);
        }
        N.rem = r;
        break;
      }
      case RAC: {
        const Nd &A = nd[o.a[0]];
        V ia = -(-A.c[0][0] + (A.S - vabs(A.c[0][0])) + A.rem), iw = -(-N.c[0][0] + (N.S - vabs(N.c[0][0])));
        for (int l = 0; l < VL; l++)
          if (!(ia[l] > 0 && iw[l] > 0)) throw runtime_error("root flow");
        static thread_local V z[NM];
        V e = vs(0);
        double hk = 1;
        for (int k = 0; k <= K; k++) {
          memset(z, 0, sizeof z);
          for (int k1 = 0; 2 * k1 < k; k1++) acc(z, N.c[k1], N.c[k - k1]);
          for (int i = 0; i < NM; i++) z[i] = z[i] + z[i];
          if (k % 2 == 0) acc(z, N.c[k / 2], N.c[k / 2]);
          V s = vs(0);
          for (int i = 0; i < NM; i++) s += vabs(z[i] - A.c[k][i]);
          e += s * hk;
          hk *= h;
        }
        cumul(N, K);
        N.rem = vs(0);
        V q = queue(N, N, K) + 2.0001 * U * N.St * N.St + 2 * U * (A.S + N.S * N.S) + A.rem;
        V dn;
        for (int l = 0; l < VL; l++) dn[l] = -(-sqrtlo(ia[l]) - iw[l]);
        N.rem = (e + q) / dn;
        break;
      }
      case INV: {
        const Nd &A = nd[o.a[0]];
        V inf = -(-vabs(A.c[0][0]) + (A.S - vabs(A.c[0][0])) + A.rem);
        for (int l = 0; l < VL; l++)
          if (!(inf[l] > 0)) throw runtime_error("inv flow");
        static thread_local V z[NM];
        V e = vs(0);
        double hk = 1;
        for (int k = 0; k <= K; k++) {
          memset(z, 0, sizeof z);
          for (int k1 = 0; k1 <= k; k1++) acc(z, A.c[k1], N.c[k - k1]);
          if (k == 0) z[0] -= 1.;
          V s = vs(0);
          for (int i = 0; i < NM; i++) s += vabs(z[i]);
          e += s * hk;
          hk *= h;
        }
        cumul(N, K);
        N.rem = vs(0);
        V q = queue(A, N, K) + 2.0001 * U * A.St * N.St + A.rem * N.S + U;
        N.rem = (e + q) / inf;
        break;
      }
      }
      cumul(N, K);
    }
    V s = vs(0);
    for (int i = 0; i < ne; i++) {
      const Nd &F = nd[f[i]];
      V d = F.rem + 3 * U * F.S;
      s += d * d;
    }
    for (int l = 0; l < VL; l++) s[l] = std::sqrt(s[l]);
    return s;
  }
  void serie() {
    for (int k = 0; k < KT; k++) {
      ordre(k);
      double ik = 1. / (k + 1);
      for (int i = 0; i < ne; i++) {
        const V *F = nd[f[i]].c[k];
        V *c = nd[i].c[k + 1];
        for (int q = 0; q < NM; q++) c[q] = F[q] * ik;
      }
    }
  } // (k+1) c_{k+1} = F_k up to 3U
  double pas(double tol) {
    double b = 1e9;
    for (int kk = KT - 1; kk <= KT; kk++) {
      V s = vs(0);
      for (int i = 0; i < ne; i++)
        for (int q = 0; q < NM; q++) s = vmax(s, vabs(nd[i].c[kk][q]));
      double m = hmax(s);
      if (m > 0) b = std::fmin(b, std::pow(tol / m, 1. / kk));
    }
    return b;
  }
  // state at the time h (new initial data); returns the rounding error (norm)
  V avance(double h) {
    V s = vs(0);
    const T3 &t = tab<3>();
    for (int i = 0; i < ne; i++) {
      Nd &N = nd[i];
      V e = vs(0);
      for (int q = 0; q < NM; q++) {
        V v = N.c[KT][q];
        V a = vabs(v);
        for (int k = KT - 1; k >= 0; k--) {
          v = v * h + N.c[k][q];
          a = a * h + vabs(N.c[k][q]) * (k == 0 ? 1. : 1.);
        }
        N.c[0][q] = v;
        e += a;
      }
      e = e * U;
      (void)t;
      e = e * (2. * KT + 2);
      s += e * e;
    }
    for (int l = 0; l < VL; l++) s[l] = std::sqrt(s[l]);
    return s;
  }
  Iv range(int i, double ta, double tb, int l, double E) { // values of the state i on [ta,tb], for all x
    double tm = .5 * (ta + tb), dt = std::fmax(tb - tm, tm - ta);
    const Nd &N = nd[i];
    double lo = 0, hi = 0;
    for (int k = KT; k >= 0; k--) {
      double c = N.c[k][0][l];
      hi = hi * tm + c;
      lo = lo * tm - c;
    }
    double r = E;
    double p = 1, pm1 = 0;
    for (int k = 0; k <= KT; k++) {
      if (k > 0) r += k * std::fabs(N.c[k][0][l]) * pm1 * dt;
      double s = 0;
      for (int q = 1; q < NM; q++) s += std::fabs(N.c[k][q][l]);
      r += s * p;
      pm1 = p;
      p *= tb;
    }
    return Iv(-(lo + r), hi + r);
  }
};
