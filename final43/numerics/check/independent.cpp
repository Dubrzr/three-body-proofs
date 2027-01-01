// Independent check of Proposition 2 with the library CAPD (capd.ii.uj.edu.pl), for given masses 1, ma, mb.
// Statement checked: on the triple collision manifold of angular momentum zero, W^u(L*) crosses W^s(E), where E is the alignment with b
// between 1 and a. Nothing is shared with the main program: other coordinates, other integrator, other treatment of the unstable manifold.
// State: z = x_b/x_a (2 numbers), D = z'/z (2), sg = |x_a|'/|x_a| (1), time ds = dt/|x_a|^{3/2}; the rotation w of x_a comes from J = 0.
#include <iostream>
#include <cstdio>
#include <vector>
#include <cmath>
#include "capd/capdlib.h"
using namespace capd;
using namespace std;
using capd::autodiff::Node;
static void champ(Node, Node in[], int, Node out[], int, Node par[], int) {
  Node zr = in[0], zi = in[1], a = in[2], b = in[3], s = in[4], A = par[0], B = par[1];
  Node M = 1 + A + B, n = sqr(zr) + sqr(zi);
  double e = -1.5;
  Node T3 = n ^ e;
  Node er = zr - 1;
  Node T = (sqr(er) + sqr(zi)) ^ e;
  // rotation of x_a, from J = 0
  Node dz = zr * b + zi * a;
  Node w = (B * A * dz - B * (1 + A) * n * b) / (A * (1 + B) + B * (1 + A) * n - 2 * A * B * zr);
  // accelerations divided by x_a, times |x_a|^3
  Node a2r = B * (er * T - zr * T3) - (1 + A), a2i = B * (zi * T - zi * T3);
  Node a3r = -(1 + B) * zr * T3 - A * (er * T + 1), a3i = -(1 + B) * zi * T3 - A * (zi * T);
  Node gr = (a3r * zr + a3i * zi) / n - a2r, gi = (a3i * zr - a3r * zi) / n - a2i;
  double e2 = .75;
  Node h = (n / (1 + n)) ^ e2; // positive factor: another choice of the time, better when b passes near the heavy body
  out[0] = h * (zr * a - zi * b);
  out[1] = h * dz;
  out[2] = h * (gr - 0.5 * s * a + 2 * w * b - sqr(a) + sqr(b));
  out[3] = h * (gi - 0.5 * s * b - 2 * w * a - 2 * a * b);
  out[4] = h * (0.5 * sqr(s) + sqr(w) + a2r);
}
template <class T> T carre(const T &x) { return x * x; }
template <> interval carre(const interval &x) { return sqr(x); }
template <class T> struct Q_ {
  T I, U, v2, S;
}; // moment of inertia, potential, v^2/2, sign of v
template <class T> static Q_<T> niveau(const T &zr, const T &zi, const T &a, const T &b, const T &s, const T &A, const T &B) {
  T M = 1. + A + B, n = carre(zr) + carre(zi);
  Q_<T> q;
  q.I = A + B * n - (carre(A + B * zr) + carre(B * zi)) / M;
  q.U = sqrt(q.I) * (A + B / sqrt(n) + A * B / sqrt(carre(zr - 1.) + carre(zi)));
  q.v2 = q.U - A * B / (2. * M) * n * (carre(a) + carre(b)) / sqrt(q.I);
  // S = <x,x'>: x_a = 1, x_a' = s + i w ; the terms with w cancel in the sum up to J = 0, so we compute with w too
  T dz = zr * b + zi * a;
  T w = (B * A * dz - B * (1. + A) * n * b) / (A * (1. + B) + B * (1. + A) * n - 2. * A * B * zr);
  T v3r = zr * (s + a) - zi * (w + b), v3i = zr * (w + b) + zi * (s + a);
  q.S = A * s + B * (zr * v3r + zi * v3i) - ((A + B * zr) * (A * s + B * v3r) + B * zi * (A * w + B * v3i)) / M;
  return q;
}
// at a door: the two values of Re z'' when Re z' = 0, for the speed 0 and for the largest speed allowed by v^2/2 >= nu
template <class T> static void porte(const T &zr, const T &zi, const T &nu, const T &A, const T &B, T &n0, T &n1, bool &vide) {
  T M = 1. + A + B, n = carre(zr) + carre(zi), er = zr - 1., r = sqrt(carre(er) + carre(zi)), rz = sqrt(n);
  T K = 1. / (r * r * r), K3 = 1. / (rz * rz * rz);
  T a2r = B * (er * K - zr * K3) - (1. + A), a2i = B * (zi * K - zi * K3), a3r = -(1. + B) * zr * K3 - A * (er * K + 1.);
  // z'' = a3 - z a2 - (s/2 + 2 i w) z', z' = i y : Re = Re(a3 - z a2) + 2 w y ; w = c y with J = 0 (D = i y/z : z D = i y, so dz = y, b n =
  // zr y)
  n0 = a3r - (zr * a2r - zi * a2i);
  T c = (B * A - B * (1. + A) * zr) / (A * (1. + B) + B * (1. + A) * n - 2. * A * B * zr);
  T I = A + B * n - (carre(A + B * zr) + carre(B * zi)) / M;
  T U = sqrt(I) * (A + B / rz + A * B / r);
  T y2 = 2. * M / (A * B) * sqrt(I) * (U - nu);
  vide = !(y2 > 0.) && (y2 < 0.);
  n1 = n0 + 2. * c * y2;
}
struct Col {
  double zm, zp, z0, nu;
};
static bool colsur(const Col &c, const interval &A, const interval &B) { // rigorous check of the neck
  interval nu(c.nu);
  int N = 64;
  for (int i = 0; i < N; i++) {
    interval zr = interval(c.zm) + (interval(c.zp) - interval(c.zm)) * interval(i, i + 1) / interval(N);
    interval M = 1. + A + B, n = sqr(zr) + sqr(interval(c.z0));
    interval I = A + B * n - (sqr(A + B * zr) + sqr(B * interval(c.z0))) / M;
    interval U = sqrt(I) * (A + B / sqrt(n) + A * B / sqrt(sqr(zr - 1.) + sqr(interval(c.z0))));
    if (!(U < nu)) return false;
  }
  for (int s = -1; s <= 1; s += 2) {
    int N2 = 400;
    for (int i = 0; i < N2; i++) {
      interval zi = interval(c.z0) * interval(i, i + 1) / interval(N2), zr(s < 0 ? c.zm : c.zp), n0, n1;
      bool v;
      porte(zr, zi, nu, A, B, n0, n1, v);
      if (v) continue;
      if (s > 0 ? !(n0 > 0. && n1 > 0.) : !(n0 < 0. && n1 < 0.)) return false;
    }
  }
  return true;
}
static double mi(double a, double b) { return a < b ? a : b; }
static double mx(double a, double b) { return a > b ? a : b; }
int main(int ac, char **av) {
  double ma = atof(av[1]), mb = atof(av[2]);
  bool bavard = ac > 3;
  cout.precision(10);
  try {
    interval A(ma), B(mb);
    double M = 1 + ma + mb;
    IMap f(champ, 5, 5, 2);
    f.setParameter(0, A);
    f.setParameter(1, B);
    DMap g(champ, 5, 5, 2);
    g.setParameter(0, ma);
    g.setParameter(1, mb);
    // the alignment E: minimum of U on the segment ; then a neck
    auto U = [&](double x, double y) {
      double n = x * x + y * y, I = ma + mb * n - ((ma + mb * x) * (ma + mb * x) + mb * mb * y * y) / M;
      return sqrt(I) * (ma + mb / sqrt(n) + ma * mb / sqrt((x - 1) * (x - 1) + y * y));
    };
    double lo = .02, hi = .999;
    for (int k = 0; k < 200; k++) {
      double a = lo + (hi - lo) * .382, b = lo + (hi - lo) * .618;
      if (U(a, 0) < U(b, 0)) hi = b;
      else lo = a;
    }
    double ze = .5 * (lo + hi), UE = U(ze, 0), UL = U(.5, sqrt(.75));
    Col best;
    best.nu = 1e9;
    for (double th = .02; th < .98; th += .02)
      for (double k1 = .1; k1 < .95; k1 *= 1.15)
        for (double k2 = .1; k2 < .95; k2 *= 1.15) {
          Col c;
          c.nu = UE - th * (UE - UL);
          c.zm = ze * (1 - k1);
          c.zp = ze + (1 - ze) * k2;
          double y = 0;
          bool ok = true;
          for (int i = 0; i <= 12 && ok; i++) {
            double x = c.zm + (c.zp - c.zm) * i / 12, l = y, h = .86;
            if (U(x, h) >= c.nu) {
              ok = false;
              break;
            }
            if (U(x, l) < c.nu) continue;
            for (int q = 0; q < 30; q++) {
              double m = .5 * (l + h);
              if (U(x, m) < c.nu) h = m;
              else l = m;
            }
            y = h;
          }
          if (!ok) continue;
          c.z0 = y * 1.03;
          if (c.nu >= best.nu) continue;
          for (int s = -1; s <= 1 && ok; s += 2)
            for (int i = 0; i <= 24 && ok; i++) {
              double n0, n1;
              bool v;
              porte<double>(s < 0 ? c.zm : c.zp, c.z0 * i / 24, c.nu, ma, mb, n0, n1, v);
              if (v) continue;
              if (s > 0 ? !(n0 > 1e-3 && n1 > 1e-3 * fabs(n0)) : !(n0 < -1e-3 && n1 < -1e-3 * fabs(n0))) ok = false;
            }
          if (ok && colsur(c, A, B)) best = c;
        }
    if (best.nu > 1e8) {
      printf("%.17g %.17g NO NECK\n", ma, mb);
      return 0;
    }
    Col c = best;
    if (bavard) printf("neck: E z=%.6f U %.8f ; nu %.8f, U(L) %.8f ; doors %.4f %.4f height %.4f\n", ze, UE, c.nu, UL, c.zm, c.zp, c.z0);
    // linear part at L*: z = e^{i pi/3}, D = 0, sg = -sqrt(2M)
    DVector x0(5);
    x0[0] = .5;
    x0[1] = sqrt(.75);
    x0[2] = x0[3] = 0;
    x0[4] = -sqrt(2 * M);
    DMatrix J = g.derivative(x0);
    DVector rV(5), iV(5);
    DMatrix rP(5, 5), iP(5, 5);
    capd::alglib::computeEigenvaluesAndEigenvectors(J, rV, iV, rP, iP);
    int id[5], nu_ = 0, ns = 2;
    for (int i = 0; i < 5; i++) {
      if (fabs(iV[i]) > 1e-9) {
        printf("complex eigenvalues\n");
        return 0;
      }
      if (rV[i] > 0) {
        if (nu_ > 1) {
          printf("too many unstable directions\n");
          return 0;
        }
        id[nu_++] = i;
      } else {
        if (ns > 4) {
          printf("too many stable directions\n");
          return 0;
        }
        id[ns++] = i;
      }
    }
    DMatrix P(5, 5);
    for (int j = 0; j < 5; j++) {
      double n = 0;
      for (int i = 0; i < 5; i++) n += rP[i][id[j]] * rP[i][id[j]];
      n = sqrt(n);
      for (int i = 0; i < 5; i++) P[i][j] = rP[i][id[j]] / n;
    }
    double l1 = rV[id[0]], l2 = rV[id[1]];
    if (bavard) printf("eigenvalues %.4f %.4f | %.4f %.4f %.4f\n", l1, l2, rV[id[2]], rV[id[3]], rV[id[4]]);
    // rigorous local unstable manifold: isolating block |u| <= del, |s| <= sig, with cone condition
    IMatrix IP(5, 5), IPi(5, 5);
    for (int i = 0; i < 5; i++)
      for (int j = 0; j < 5; j++) IP[i][j] = interval(P[i][j]);
    IPi = matrixAlgorithms::gaussInverseMatrix(IP);
    IVector X0(5);
    X0[0] = interval(.5);
    X0[1] = sqrt(interval(3.)) / 2.;
    X0[2] = X0[3] = interval(0.);
    X0[4] = -sqrt(2. * (1. + A + B));
    double del = 1e-6, sig = 0;
    bool bloc = false;
    for (int essai = 0; essai < 12 && !bloc; essai++) {
      sig = del * del * 2 * pow(2., essai);
      IVector q(5);
      for (int i = 0; i < 5; i++) q[i] = interval(-1, 1) * (i < 2 ? del : sig);
      IVector X = X0 + IP * q;
      IMatrix D = IPi * (f.derivative(X) * IP); // field in the coordinates q: F(q) = D q for some matrix in D (mean value, F(0)=0)
      bool ok = true;                           // cones: Qf = diag(1,1,-1,-1,-1), D^T Qf + Qf D > 0 by Gershgorin
      double sg[5] = {1, 1, -1, -1, -1};
      for (int i = 0; i < 5 && ok; i++) {
        interval s(0.);
        for (int j = 0; j < 5; j++)
          if (j != i) s += abs(sg[i] * D[i][j] + sg[j] * D[j][i]);
        if (!(2. * sg[i] * D[i][i] - s > 0.)) ok = false;
      }
      // exit: |u| = del ; entrance: |s| = sig. In s the field is D_ss s + (second order in u): use a Taylor bound through the derivative on
      // the block with s = 0 included
      interval eu(0.);
      {
        for (int i = 0; i < 2; i++) {
          interval s(0.);
          for (int j = 0; j < 2; j++)
            if (j != i) s += abs(D[i][j] + D[j][i]) / 2.;
          interval e = D[i][i] - s;
          for (int j = 2; j < 5; j++) e -= abs(D[i][j]) * (sig / del);
          if (!(e > 0.)) ok = false;
        }
      }
      // second order: F_s(q) = D_s(theta q) q, and D_su(theta q) = O(|q|) is already enclosed in D
      for (int i = 2; i < 5 && ok; i++) {
        interval e = D[i][i];
        interval s(0.);
        for (int j = 2; j < 5; j++)
          if (j != i) s += abs(D[i][j]);
        interval t = abs(D[i][0]) + abs(D[i][1]);
        if (!(e + s + t * (del / sig) < 0.)) ok = false;
      }
      if (ok) bloc = true;
    }
    if (!bloc) {
      printf("%.17g %.17g NO BLOCK\n", ma, mb);
      return 0;
    }
    if (bavard) printf("block: del %.2g sig %.2g\n", del, sig);
    // the arc: u = (ea cos, eb sin)(chi), the image of a circle of radius 0.05 by the backward linear flow, so that it lies in the block
    double t0 = log(.05 / del) / mi(l1, l2), ea = .05 * exp(-l1 * t0) * (1 - 1e-9), eb = .05 * exp(-l2 * t0) * (1 - 1e-9);
    // non rigorous search of the connections
    DOdeSolver ds(g, 16);
    ds.setAbsoluteTolerance(1e-13);
    ds.setRelativeTolerance(1e-13);
    auto depart = [&](double ch) {
      DVector y(5);
      for (int i = 0; i < 5; i++) y[i] = x0[i] + P[i][0] * ea * cos(ch) + P[i][1] * eb * sin(ch);
      return y;
    };
    // result: side of the exit (0: none), tin, tout, smallest distance to a collision
    auto suit = [&](double ch, double &tin, double &tout, double &dmin) -> int {
      DVector y = depart(ch);
      double t = 0;
      tin = tout = -1;
      dmin = 9;
      bool in = false;
      int nb = 0;
      try {
        DTimeMap dt(ds);
        dt.stopAfterStep(true);
        while (t < 40 && nb++ < 4000) {
          y = dt(40., y, t);
          double r = hypot(y[0], y[1]), r1 = hypot(y[0] - 1, y[1]);
          double q = mi(mi(r, 1 / r), r1 / mx(1., r));
          dmin = mi(dmin, q);
          if (q < .0002 || !(fabs(y[4]) < 60)) return 0;
          Q_<double> n = niveau<double>(y[0], y[1], y[2], y[3], y[4], ma, mb);
          bool d = n.S > 0 && n.v2 >= c.nu && y[0] > c.zm && y[0] < c.zp && fabs(y[1]) < c.z0;
          if (d && !in) {
            in = true;
            tin = t;
          }
          if (in && !d) {
            tout = t;
            return y[0] >= c.zp ? 1 : y[0] <= c.zm ? -1 : 0;
          }
          if (!in && n.S > 0 && n.v2 > UE * 3) return 0;
        }
      } catch (exception &e) {
        return 0;
      }
      tout = t;
      return 0;
    };
    int N = ac > 4 ? atoi(av[4]) : 12000;
    vector<int> s(N + 1);
    vector<double> ti(N + 1);
    for (int i = 0; i <= N; i++) {
      double a, b, d;
      s[i] = suit(2 * M_PI * i / N, a, b, d);
      ti[i] = a;
    }
    if (bavard) {
      int c[3] = {0, 0, 0}, e = 0;
      for (int i = 0; i < N; i++) {
        c[s[i] + 1]++;
        if (ti[i] > 0) e++;
      }
      printf("scan: left %d nothing %d right %d; entered the neck %d\n", c[0], c[1], c[2], e);
      for (double ch : {.3, 1.5, 2.7, 4., 5.5}) {
        double a, b, d;
        int r = suit(ch, a, b, d);
        printf("  chi %.1f -> %d tin %.3f tout %.3f dmin %.4f\n", ch, r, a, b, d);
      }
    }
    struct Cx {
      double ch, et, tin, d;
      int cg;
    };
    vector<Cx> L;
    for (int i = 0; i < N; i++)
      if (s[i] * s[i + 1] == -1) {
        double a = 2 * M_PI * i / N, b = 2 * M_PI * (i + 1) / N, ti1, to, d;
        for (int k = 0; k < 45; k++) {
          double m = .5 * (a + b);
          int r = suit(m, ti1, to, d);
          if (r == 0) break;
          if (r == s[i]) a = m;
          else b = m;
        }
        double m = .5 * (a + b), t2, o2, d2;
        suit(m, t2, o2, d2);
        if (d2 < .003 || t2 < 0 || o2 - t2 < 1.) continue;
        Cx x;
        x.ch = m;
        x.d = d2;
        x.cg = s[i];
        x.tin = t2;
        double et = 1e-2;
        for (; et > 1e-9; et *= .5) {
          double u1, u2, u3, w1, w2, w3;
          if (suit(m - et, u1, u2, u3) == s[i] && suit(m + et, w1, w2, w3) == -s[i] && mi(u2, w2) > mx(mx(u1, w1), t2) + .05 &&
              mi(u3, w3) > .5 * d2)
            break;
        }
        if (et < 1e-9) continue;
        x.et = et;
        L.push_back(x);
      }
    sort(L.begin(), L.end(), [](const Cx &a, const Cx &b) { return a.et > b.et; });
    if (bavard)
      for (auto &x : L) printf("connection chi %.9f half arc %.2g entry %.3f distance %.3f\n", x.ch, x.et, x.tin, x.d);
    if (L.empty()) {
      printf("%.17g %.17g NO CONNECTION\n", ma, mb);
      return 0;
    }
    // rigorous part
    auto boite = [&](double ch, double h) -> C0HOTripletonSet {
      interval C(ch);
      interval cs = cos(C), sn = sin(C); // u = del (cos, sin)(ch + x), |x| <= h : centre + tangent x + remainder
      interval EA(ea), EB(eb);
      interval H = interval(-h, h);
      IVector q(5);
      q[0] = EA * cs;
      q[1] = EB * sn;
      IMatrix R(5, 5);
      R[0][0] = -EA * sn;
      R[1][0] = EB * cs;
      R[0][1] = EA * cs;
      R[1][1] = EB * sn;
      for (int i = 2; i < 5; i++) R[i][i] = interval(1.);
      IVector r(5);
      r[0] = sin(H);
      r[1] = cos(H) - 1.;
      for (int i = 2; i < 5; i++) r[i] = interval(-1, 1) * sig;
      IMatrix C2 = IP * R;
      IVector x = X0 + IP * q;
      IVector zero(5);
      return C0HOTripletonSet(x, C2, r, zero);
    };
    auto dans = [&](const IVector &y) {
      Q_<interval> n = niveau<interval>(y[0], y[1], y[2], y[3], y[4], A, B);
      return n.S > 0. && n.v2 > c.nu && y[0] > c.zm && y[0] < c.zp && abs(y[1]) < c.z0;
    };
    for (auto &x0_ : L)
      for (double red : {.01, .001, .0001}) {
        Cx x = x0_;
        x.et *= red;
        try {
          IOdeSolver is(f, 20);
          is.setAbsoluteTolerance(1e-15);
          is.setRelativeTolerance(1e-15);
          double a1, a2, a3, b1, b2, b3;
          suit(x.ch - x.et, a1, a2, a3);
          suit(x.ch + x.et, b1, b2, b3);
          double T = .5 * (mx(mx(a1, b1), x.tin) + mi(a2, b2));
          int K = 8;
          bool ok = false;
          double wid = 0;
          for (; K <= 64 && !ok; K *= 8) {
            ok = true;
            for (int k = 0; k < K && ok; k++) {
              double h = x.et / K, m = x.ch - x.et + (2 * k + 1) * h;
              try {
                ITimeMap tm(is);
                C0HOTripletonSet S = boite(m, h * (1 + 1e-9));
                IVector y = tm(interval(T), S);
                wid = maxDiam(y).rightBound();
                if (!dans(y)) {
                  ok = false;
                  if (bavard && K >= 64) cout << "not in the neck " << y << endl;
                }
              } catch (exception &e) {
                ok = false;
                if (bavard) printf("  K %d : %.150s\n", K, e.what());
              }
            }
            if (ok) break;
          }
          if (!ok) {
            if (bavard) printf("arc not certified, width %.2g\n", wid);
            continue;
          }
          // the ends leave by the opposite doors, and never touch the other door before
          bool bouts = true;
          double tm_ = 0;
          for (int e = -1; e <= 1 && bouts; e += 2) {
            int cote = e < 0 ? x.cg : -x.cg;
            ITimeMap tm(is);
            tm.stopAfterStep(true);
            C0HOTripletonSet S = boite(x.ch + e * x.et, 0.);
            interval pt = S.getCurrentTime();
            bool sorti = false;
            double tf = 30;
            int nb = 0;
            do {
              IVector y = tm(interval(tf), S);
              IVector enc = S.getLastEnclosure();
              double tc = S.getCurrentTime().leftBound();
              if (tc >= T) {
                if (cote > 0 ? !(enc[0] > c.zm) : !(enc[0] < c.zp)) {
                  bouts = false;
                  if (bavard) cout << "end " << e << " side " << cote << " t " << tc << " enc " << enc[0] << endl;
                  break;
                }
                IVector yy(S);
                if (cote > 0 ? yy[0] > c.zp : yy[0] < c.zm) {
                  sorti = true;
                  tm_ = mx(tm_, tc);
                  break;
                }
              }
            } while (!tm.completed() && nb++ < 5000);
            if (!sorti) {
              bouts = false;
              if (bavard) printf("end %d has not left, t %.3f\n", e, S.getCurrentTime().leftBound());
            }
          }
          if (!bouts) {
            if (bavard) printf("ends not certified\n");
            continue;
          }
          printf("%.17g %.17g OK chi %.8f half arc %.2g pieces %d S %.3f exit %.3f width %.2g distance %.3f\n", ma, mb, x.ch, x.et, K, T,
                 tm_, wid, x.d);
          return 0;
        } catch (exception &e) {
          if (bavard) printf("exception %.80s\n", e.what());
        }
      }
    printf("%.17g %.17g FAILED\n", ma, mb);
  } catch (exception &e) {
    printf("%.17g %.17g EXCEPTION %.100s\n", ma, mb, e.what());
  }
}
