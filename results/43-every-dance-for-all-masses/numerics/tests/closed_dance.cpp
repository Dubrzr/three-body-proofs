// A numerical experiment, not a part of the proof. It closes a periodic solution with zero angular momentum which is built as in Section 2
// of the paper, for the masses 1, 0.6, 0.35 and the energy -1. Newton's equations are integrated with Taylor series. The solution is
// symmetric. It starts on a line, with velocities perpendicular to this line, at the middle of the letter 2; it passes near a triple
// collision, oscillates around the alignment E_2, is almost at rest, and does a similar path backwards until the middle of the letter 3,
// where the three bodies are again on a line with perpendicular velocities. So two pieces are computed, one from each of these two
// symmetric states, until the size of the triangle is the largest; the shapes and the velocities of the two pieces must agree there (the
// second one is seen in a mirror, backwards). Unknowns: two numbers for each piece (R, b).
//   g++ -O3 -march=native closed_dance.cpp -o closed_dance -lquadmath && ./closed_dance 1e-4 1e-7 < closed_dance.txt         a few seconds
//   g++ -O3 -march=native -DQUAD closed_dance.cpp -o closed_dance -lquadmath && ./closed_dance 1e-8 1e-22 < closed_dance.txt  ten minutes
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <string>
#include <cmath>
#include <quadmath.h>
using namespace std;
#ifdef QUAD
typedef __float128 T;
static T sq(T x) { return sqrtq(x); }
static T lg(T x) { return logq(x); }
static T ex(T x) { return expq(x); }
static T co(T x) { return cosq(x); }
static T si(T x) { return sinq(x); }
static T ab(T x) { return fabsq(x); }
static const int N = 34;
static const T EP = 1e-33Q;
#else
typedef long double T;
static T sq(T x) { return sqrtl(x); }
static T lg(T x) { return logl(x); }
static T ex(T x) { return expl(x); }
static T co(T x) { return cosl(x); }
static T si(T x) { return sinl(x); }
static T ab(T x) { return fabsl(x); }
static const int N = 26;
static const T EP = 1e-20L;
#endif
static T M1, M2, M3;
static void taylor(const T *y, T a[4][N + 1]) {
  T d[3][2][N + 1], q[3][N + 1], p[3][N + 1], f[3][2][N + 1];
  for (int i = 0; i < 4; i++) {
    a[i][0] = y[i];
    a[i][1] = y[4 + i];
  }
  for (int n = 0; n <= N - 2; n++) {
    for (int c = 0; c < 2; c++) {
      d[0][c][n] = a[c][n];
      d[1][c][n] = a[2 + c][n];
      d[2][c][n] = a[2 + c][n] - a[c][n];
    }
    for (int k = 0; k < 3; k++) {
      T s = 0;
      for (int i = 0; i <= n; i++) s += d[k][0][i] * d[k][0][n - i] + d[k][1][i] * d[k][1][n - i];
      q[k][n] = s;
      if (!n) p[k][0] = 1 / (s * sq(s));
      else {
        s = 0;
        for (int i = 1; i <= n; i++) s += (-(T)3 * i / 2 - (n - i)) * q[k][i] * p[k][n - i];
        p[k][n] = s / (n * q[k][0]);
      }
      for (int c = 0; c < 2; c++) {
        s = 0;
        for (int i = 0; i <= n; i++) s += d[k][c][i] * p[k][n - i];
        f[k][c][n] = s;
      }
    }
    for (int c = 0; c < 2; c++) {
      a[c][n + 2] = (-(M1 + M2) * f[0][c][n] + M3 * (f[2][c][n] - f[1][c][n])) / ((n + 1) * (n + 2));
      a[2 + c][n + 2] = (-(M1 + M3) * f[1][c][n] - M2 * (f[2][c][n] + f[0][c][n])) / ((n + 1) * (n + 2));
    }
  }
}
static void ev(const T a[4][N + 1], T h, T *y) {
  for (int i = 0; i < 4; i++) {
    T s = 0, t = 0;
    for (int n = N; n >= 0; n--) s = s * h + a[i][n];
    for (int n = N; n >= 1; n--) t = t * h + n * a[i][n];
    y[i] = s;
    y[4 + i] = t;
  }
}
static void inert(const T *y, T &I, T &Id) {
  T M = M1 + M2 + M3, x = y[0], yy = y[1], X = y[2], Y = y[3];
  I = (M1 * M2 * (x * x + yy * yy) + M1 * M3 * (X * X + Y * Y) + M2 * M3 * ((X - x) * (X - x) + (Y - yy) * (Y - yy))) / M;
  Id = 2 *
       (M1 * M2 * (x * y[4] + yy * y[5]) + M1 * M3 * (X * y[6] + Y * y[7]) +
        M2 * M3 * ((X - x) * (y[6] - y[4]) + (Y - yy) * (y[7] - y[5]))) /
       M;
}
static int middle(const T *y) {
  T s = y[0] * y[2] + y[1] * y[3], r2 = y[0] * y[0] + y[1] * y[1], r3 = y[2] * y[2] + y[3] * y[3];
  return s < 0 ? 1 : r2 < r3 ? 2 : 3;
}
struct State {
  int c;
  T y[8];
  string w;
  double rmin, dmin;
  T t;
};
static State follow(const T *y0, bool trace = false, FILE *out = 0) {
  T y[8], z[8], a[4][N + 1];
  for (int i = 0; i < 8; i++) y[i] = y0[i];
  State E;
  E.rmin = 1e9;
  E.dmin = 1e9;
  bool down = false, up = false;
  T I, Id, cr = y[0] * y[3] - y[1] * y[2], t = 0;
  const int ns = 8;
  for (int it = 0; it < 6000; it++) {
    taylor(y, a);
    T e0 = sq(y[0] * y[0] + y[1] * y[1]), e1 = sq(y[2] * y[2] + y[3] * y[3]),
      e2 = sq((y[2] - y[0]) * (y[2] - y[0]) + (y[3] - y[1]) * (y[3] - y[1])), s0 = min(e0, min(e1, e2));
    double h = 1e9;
    for (int n = N - 1; n <= N; n++) {
      T c = 0;
      for (int i = 0; i < 4; i++) c = max(c, ab(a[i][n]));
      if (c > 0) h = min(h, (double)ex(lg(EP * s0 / c) / n));
    }
    if (trace && out)
      for (int k = 0; k < 4; k++) {
        ev(a, (T)h * k / 4, z);
        fprintf(out, "%.12g %.12g %.12g %.12g %.12g\n", (double)(t + (T)h * k / 4), (double)z[0], (double)z[1], (double)z[2], (double)z[3]);
      }
    for (int k = 1; k <= ns; k++) {
      ev(a, (T)h * k / ns, z);
      T J, Jd;
      inert(z, J, Jd);
      T c2 = z[0] * z[3] - z[1] * z[2];
      double r = (double)sq(J);
      double f0 = (double)sq(z[0] * z[0] + z[1] * z[1]), f1 = (double)sq(z[2] * z[2] + z[3] * z[3]),
             f2 = (double)sq((z[2] - z[0]) * (z[2] - z[0]) + (z[3] - z[1]) * (z[3] - z[1])), fm = min(f0, min(f1, f2));
      E.rmin = min(E.rmin, r);
      E.dmin = min(E.dmin, fm / r);
      if (Jd < 0) down = true;
      if (down && Jd > 0) up = true;
      if (up && Jd <= 0) {
        T lo = (T)h * (k - 1) / ns, hi = (T)h * k / ns;
        for (int q = 0; q < 115; q++) {
          T mi = (lo + hi) / 2;
          ev(a, mi, z);
          inert(z, J, Jd);
          if (Jd <= 0) hi = mi;
          else lo = mi;
        }
        ev(a, hi, z);
        E.c = 0;
        for (int i = 0; i < 8; i++) E.y[i] = z[i];
        E.t = t + hi;
        return E;
      }
      if (c2 * cr < 0) E.w += char('0' + middle(z));
      if (c2 != 0) cr = c2;
      if (up && r > 5 * E.rmin && fm < .12 * r) {
        E.c = f0 <= min(f1, f2) ? 12 : f1 <= f2 ? 13 : 23;
        return E;
      }
    }
    t += h;
    for (int i = 0; i < 8; i++) y[i] = z[i];
    if (t > 20) break;
  }
  E.c = -1;
  return E;
}
static void symmetric_start(int x, T R, T b, T *y) {
  T m[3] = {M1, M2, M3}, M = M1 + M2 + M3, q[3], v[3];
  if (x != 2) {
    int k = x == 1 ? 2 : 0, X = x - 1;
    T mx = m[X], mk = m[k];
    q[1] = -b * b * mx / (mx + M2);
    q[X] = b * b * M2 / (mx + M2);
    q[k] = R;
    T mp = mx * M2 / (mx + M2), mR = mk * (mx + M2) / M, c = mp * b * b / (mR * R);
    T U = M1 * M2 / ab(q[0] - q[1]) + M1 * M3 / ab(q[0] - q[2]) + M2 * M3 / ab(q[1] - q[2]), K = U - 1, w = sq(2 * K / (mp + mR * c * c)),
      W = c * w;
    v[1] = w * mx / (mx + M2);
    v[X] = -w * M2 / (mx + M2);
    v[k] = W;
  } else {
    q[0] = 0;
    q[1] = R;
    q[2] = 1;
    T g = (M2 * R + M3) / M;
    for (int i = 0; i < 3; i++) q[i] -= g;
    v[0] = M2 * M3 * (q[2] - q[1]);
    v[1] = M1 * M3 * (q[0] - q[2]);
    v[2] = M1 * M2 * (q[1] - q[0]);
    T U = M1 * M2 / ab(q[0] - q[1]) + M1 * M3 / ab(q[0] - q[2]) + M2 * M3 / ab(q[1] - q[2]), s = U * (1 - b * b);
    for (int i = 0; i < 3; i++) q[i] *= s;
    U /= s;
    T K = b * b * U, k0 = (M1 * v[0] * v[0] + M2 * v[1] * v[1] + M3 * v[2] * v[2]) / 2, f = sq(K / k0);
    for (int i = 0; i < 3; i++) v[i] *= f;
  }
  y[0] = q[1] - q[0];
  y[1] = 0;
  y[2] = q[2] - q[0];
  y[3] = 0;
  y[4] = 0;
  y[5] = v[1] - v[0];
  y[6] = 0;
  y[7] = v[2] - v[0];
}
static void shape(const T *y, T *o) { // zeta = x3/x2 and its derivative
  T n = y[0] * y[0] + y[1] * y[1], zr = (y[0] * y[2] + y[1] * y[3]) / n, zi = (y[0] * y[3] - y[1] * y[2]) / n;
  o[0] = zr;
  o[1] = zi;
  T ar = y[6] - (zr * y[4] - zi * y[5]), ai = y[7] - (zr * y[5] + zi * y[4]);
  o[2] = (y[0] * ar + y[1] * ai) / n;
  o[3] = (y[0] * ai - y[1] * ar) / n;
}
struct Piece {
  int x;
  T p[2], Ji[2][2], a0;
  double width;
  void q(T e, T a, T *o) {
    T c = e * co(a), s = e * si(a);
    o[0] = p[0] + Ji[0][0] * c + Ji[0][1] * s;
    o[1] = p[1] + Ji[1][0] * c + Ji[1][1] * s;
  }
  int sg(T e, T a, T v, T *f, State &E) {
    T o[2], y[8];
    q(e, a, o);
    symmetric_start(x, o[0], o[1], y);
    E = follow(y);
    if (E.c == 12) return 1;
    if (E.c == 23) return -1;
    if (E.c) return 0;
    shape(E.y, f);
    return f[2] > v ? 1 : -1;
  }
  bool inner(T e, T v, T *f, State &E, T &a) {
    T lo, hi, g[4];
    State F;
    int gl = 0, gh = 0;
    double W;
    for (W = width; W < .1; W *= 6) {
      lo = a0 - W;
      hi = a0 + W;
      gl = sg(e, lo, v, g, F);
      gh = sg(e, hi, v, g, F);
      if (gl * gh < 0) break;
    }
    if (gl * gh >= 0) return false;
    bool ok = false;
    for (int i = 0; i < 120; i++) {
      T mi = (lo + hi) / 2;
      int s = sg(e, mi, v, g, F);
      if (!s) return false;
      if (F.c == 0) {
        ok = true;
        E = F;
        a = mi;
        for (int k = 0; k < 4; k++) f[k] = g[k];
      }
      if (s == gl) lo = mi;
      else hi = mi;
      if (hi - lo < ab(hi) * (sizeof(T) == 16 && EP < (T)1e-30 ? (T)1e-33 : (T)1e-19)) break;
    }
    return ok;
  }
};
int main(int ac, char **av) {
  // input: m1 = 1, m2, m3; for each piece: letter, R, b (triple collision), a 2x2 matrix, an angle and a distance (polar coordinates around
  // it); then the velocity of the shape along the line, at the meeting point
  double d;
  if (scanf("%lf", &d) != 1) return 1;
  M1 = 1;
  char s[2][80];
  if (scanf("%79s %79s", s[0], s[1]) != 2) return 1;
  M2 = strtoflt128(s[0], 0);
  M3 = strtoflt128(s[1], 0);
  Piece L[2];
  T u[3];
  u[2] = 0; // u[2]: velocity of the shape along the line, at the meeting point
  for (int l = 0; l < 2; l++) {
    char c[9][80];
    for (int i = 0; i < 9; i++)
      if (scanf("%79s", c[i]) != 1) return 1;
    L[l].x = atoi(c[0]);
    L[l].p[0] = strtoflt128(c[1], 0);
    L[l].p[1] = strtoflt128(c[2], 0);
    for (int i = 0; i < 4; i++) L[l].Ji[i / 2][i % 2] = strtoflt128(c[3 + i], 0);
    L[l].a0 = strtoflt128(c[7], 0);
    u[l] = lg(strtoflt128(c[8], 0));
    L[l].width = 2e-4;
  }
  if (scanf("%79s", s[0]) == 1) u[2] = strtoflt128(s[0], 0);
  State E[2];
  T A[2];
  auto H = [&](const T *u, T *F) -> bool {
    T f[4], g[4];
    if (!L[0].inner(ex(u[0]), u[2], f, E[0], A[0]) || !L[1].inner(ex(u[1]), -u[2], g, E[1], A[1])) return false;
    F[0] = f[0] - g[0];
    F[1] = f[1] + g[1];
    F[2] = f[3] - g[3];
    return true;
  };
  T F[3];
  if (!H(u, F)) {
    puts("failure");
    return 1;
  }
  double hh = ac > 1 ? atof(av[1]) : 1e-4, tol = ac > 2 ? atof(av[2]) : 1e-7;
  for (int it = 0; it < 25; it++) {
    double n = (double)sq(F[0] * F[0] + F[1] * F[1] + F[2] * F[2]);
    printf("step %d  mismatch %.3g  (%.6f %.6f %.6f)\n", it, n, (double)ex(u[0]), (double)ex(u[1]), (double)u[2]);
    fflush(stdout);
    if (n < tol) break;
    T J[3][4], q[3], X[3], Y[3];
    for (int i = 0; i < 3; i++) {
      for (int k = 0; k < 3; k++) q[k] = u[k];
      q[i] += hh;
      if (!H(q, X)) {
        puts("J");
        return 1;
      }
      q[i] -= 2 * (T)hh;
      if (!H(q, Y)) {
        puts("J");
        return 1;
      }
      for (int k = 0; k < 3; k++) J[k][i] = (X[k] - Y[k]) / (2 * (T)hh);
    }
    for (int k = 0; k < 3; k++) J[k][3] = F[k];
    for (int i = 0; i < 3; i++) {
      int p = i;
      for (int k = i; k < 3; k++)
        if (ab(J[k][i]) > ab(J[p][i])) p = k;
      for (int c = 0; c < 4; c++) swap(J[i][c], J[p][c]);
      for (int k = 0; k < 3; k++)
        if (k != i) {
          T r = J[k][i] / J[i][i];
          for (int c = i; c < 4; c++) J[k][c] -= r * J[i][c];
        }
    }
    T dl[3];
    for (int i = 0; i < 3; i++) dl[i] = J[i][3] / J[i][i];
    T k = 1;
    bool ok = false;
    for (int t = 0; t < 14; t++) {
      for (int i = 0; i < 3; i++) q[i] = u[i] - k * dl[i];
      if (H(q, X) && (double)sq(X[0] * X[0] + X[1] * X[1] + X[2] * X[2]) < n) {
        ok = true;
        break;
      }
      k /= 2;
    }
    if (!ok) {
      puts("stuck");
      break;
    }
    for (int i = 0; i < 3; i++) {
      u[i] = q[i];
      F[i] = X[i];
    }
  }
  H(u, F);
  for (int l = 0; l < 2; l++) {
    T o[2], f[4];
    L[l].q(ex(u[l]), A[l], o);
    shape(E[l].y, f);
    char b0[60], b1[60];
    quadmath_snprintf(b0, 60, "%.32Qg", (__float128)o[0]);
    quadmath_snprintf(b1, 60, "%.32Qg", (__float128)o[1]);
    printf("letter %d  R %s  b %s\n   word %s  smallest size %.3g  smallest distance/size %.3g  time %.8f  shape %.10f%+.10fi  its "
           "velocity %.3e%+.3ei\n",
           L[l].x, b0, b1, E[l].w.c_str(), E[l].rmin, E[l].dmin, (double)E[l].t, (double)f[0], (double)f[1], (double)f[2], (double)f[3]);
    if (ac > 3) {
      string n = string(av[3]) + char('0' + L[l].x) + ".txt";
      FILE *g = fopen(n.c_str(), "w");
      T y[8];
      symmetric_start(L[l].x, o[0], o[1], y);
      follow(y, true, g);
      fclose(g);
    }
  }
}
