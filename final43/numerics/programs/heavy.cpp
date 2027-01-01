// Lemma 10 of the paper: for all the masses (1, m, rho m) of a box, an arc of W^u(L+*) (zero angular momentum) crosses W^s(E_j).
// input: one cell on each line, "m0 dm r0 dr". output: the certified boxes, and the ones which resist (FAIL).
#include "pilot.h"
#include <chrono>
#include <string>
#include <iostream>
#include <sstream>
static double cible = 8e-5;
static int force = -1;
static int NB = 8;
static double TOL = 1e-14;
static int verb = 0;
static double tms() { return std::chrono::duration<double>(std::chrono::steady_clock::now().time_since_epoch()).count(); }
static void jacd(const Pil &P, const double *y, double J[NE][NE]) {
  double a[NE], b[NE], z[NE];
  for (int k = 0; k < NE; k++) {
    memcpy(z, y, sizeof z);
    double e = 1e-6;
    z[k] = y[k] + e;
    P.F(z, a);
    z[k] = y[k] - e;
    P.F(z, b);
    for (int i = 0; i < NE; i++) J[i][k] = (a[i] - b[i]) / (2 * e);
  }
}
static double nrm(const double *a, const double *b) {
  double s = 0;
  for (int i = 0; i < NE; i++) {
    double d = (a[i] - b[i]);
    s += d * d;
  }
  return std::sqrt(s);
}
// sensitivities of a connection: derivatives of the orbit with respect to the angle and to the masses
static bool mesure(double m, double ro, Conn &c, const Col &col) {
  Pil P(m, ro);
  double x, x0 = c.chi;
  if (c.m_ > 0) x0 += c.gm * (m - c.m_) + c.gr * (ro - c.r_);
  if (!P.centre(col, x0, 1e-4, x) && !P.centre(col, c.chi, 1e-4, x)) return false;
  c.chi = x;
  c.m_ = m;
  c.r_ = ro;
  double o[7];
  double h = 1e-3 * m, k = std::fmin(1e-3, .2 * ro);
  double sm = m + h > 1 ? -1 : 1, sr = ro + k > 1 ? -1 : 1;
  Pil A(m + sm * h, ro), B(m, ro + sr * k);
  double xa, xb;
  if (!A.centre(col, x, 1e-4, xa) || !B.centre(col, x, 1e-4, xb)) return false;
  c.gm = (xa - x) / (sm * h);
  c.gr = (xb - x) / (sr * k);
  P.arc(x, col, o);
  c.tin = o[0];
  c.mind = o[5];
  c.min23 = o[6];
  c.Dm = c.Dr = c.Dc = 0;
  double y[4][NE];
  P.y0(x, y[0]);
  P.y0(x + 1e-6, y[1]);
  A.y0(xa, y[2]);
  B.y0(xb, y[3]);
  const int n = c.mind < .008 ? 960 : c.mind < .05 ? 640 : c.mind < .1 ? 320 : 160;
  double T = c.tin + .3;
  c.tr = std::make_shared<Traj>();
  c.tr->tau = T / n;
  for (int i = 0; i <= n; i++) {
    if (i) {
      P.flot(y[0], T / n);
      P.flot(y[1], T / n);
      A.flot(y[2], T / n);
      B.flot(y[3], T / n);
    }
    for (int a = 0; a < NE; a++) {
      c.tr->Y.push_back(y[0][a]);
      c.tr->dY[0].push_back((y[1][a] - y[0][a]) / 1e-6);
      c.tr->dY[1].push_back((y[2][a] - y[0][a]) / h);
      c.tr->dY[2].push_back((y[3][a] - y[0][a]) / k);
    }
    M7 J[4], X;
    jacd(P, y[0], J[0]);
    jacd(P, y[1], J[1]);
    jacd(A, y[2], J[2]);
    jacd(B, y[3], J[3]);
    double pas = T / n * (i == 0 || i == n ? .5 : 1);
    for (int q = 1; q < 4; q++) {
      double de = q == 1 ? 1e-6 : q == 2 ? h : k;
      for (int a = 0; a < NE; a++)
        for (int b = 0; b < NE; b++) X[a][b] = (J[q][a][b] - J[0][a][b]) / de;
      double nx = n2(X);
      (q == 1 ? c.Dc : q == 2 ? c.Dm : c.Dr) += pas * nx;
      auto &XX = c.tr->X[q - 1];
      for (int a = 0; a < NE; a++)
        for (int b = 0; b < NE; b++) XX.push_back(X[a][b]);
    }
    for (int a = 0; a < NE; a++)
      for (int b = 0; b < NE; b++) c.tr->J.push_back(J[0][a][b]);
  }
  double lo = 1e-7, hi = .3;
  auto bon = [&](double w) {
    double u[7], v[7];
    int a = P.arc(x - w, col, u), b = P.arc(x + w, col, v);
    return a == 1 && b == 1 && u[4] * v[4] == -1;
  };
  if (!bon(lo)) return false;
  for (int i = 0; i < 14; i++) {
    double q = std::sqrt(lo * hi);
    if (bon(q)) lo = q;
    else hi = q;
  }
  c.larg = lo;
  double u[7];
  P.arc(x - lo * .5, col, u);
  c.cg = u[4] > 0 ? 1 : -1;
  equilibre(*c.tr, 10, 0);
  // the two ends, from T to the exit, for several half-widths
  c.bo = std::make_shared<vector<Bouts>>();
  T = c.tin + .15;
  for (double f : {.3, .12, .05, .02, .005, .001, .0002, .00004}) {
    if (f < .01 && c.mind > .03) break;
    Bouts b;
    b.la = f * c.larg;
    b.ok = true;
    for (int e = 0; e < 2 && b.ok; e++) {
      double s = e ? 1 : -1;
      double w[7];
      if (P.arc(x + s * b.la, col, w) != 1 || std::fabs(w[4]) != 1 || w[3] < T + .1) {
        b.ok = false;
        break;
      }
      double D = w[3] - T + .1;
      const int n = 40;
      double z[3][NE];
      P.y0(x + s * b.la, z[0]);
      A.y0(xa + s * b.la, z[1]);
      B.y0(xb + s * b.la, z[2]);
      P.flot(z[0], T);
      A.flot(z[1], T);
      B.flot(z[2], T);
      Traj &t = b.b[e];
      t.tau = D / n;
      for (int i = 0; i <= n; i++) {
        if (i) {
          P.flot(z[0], D / n);
          A.flot(z[1], D / n);
          B.flot(z[2], D / n);
        }
        for (int a = 0; a < NE; a++) {
          t.Y.push_back(z[0][a]);
          t.dY[0].push_back(0);
          t.dY[1].push_back((z[1][a] - z[0][a]) / h);
          t.dY[2].push_back((z[2][a] - z[0][a]) / k);
        }
        M7 J[3], X;
        jacd(P, z[0], J[0]);
        jacd(A, z[1], J[1]);
        jacd(B, z[2], J[2]);
        for (int q = 1; q < 3; q++) {
          for (int a = 0; a < NE; a++)
            for (int d = 0; d < NE; d++) X[a][d] = (J[q][a][d] - J[0][a][d]) / (q == 1 ? h : k);
          for (int a = 0; a < NE; a++)
            for (int d = 0; d < NE; d++) t.X[q].push_back(X[a][d]);
        }
        for (int a = 0; a < NE; a++)
          for (int d = 0; d < NE; d++) t.J.push_back(J[0][a][d]);
      }
      equilibre(t, 5, 0);
    }
    c.bo->push_back(b);
  }
  return true;
}
// final error which is expected for a cell of half-sizes hm, hr and a half-width la of the arc
static bool suit(const Traj &T, Err &e, double hm, double hr, double la, double &mx) {
  const int N2 = NE * NE;
  int n = T.J.size() / N2 - 1;
  double hh[3] = {la, hm, hr};
  for (int i = 0; i < n; i++) {
    try {
      e.poids(&T.D[NE * i]);
    } catch (std::exception &) { return false; }
    M7 S, S2, P;
    for (int a = 0; a < NE; a++)
      for (int b = 0; b < NE; b++) S[a][b] = .5 * (T.J[N2 * i + NE * a + b] + T.J[N2 * (i + 1) + NE * a + b]) * T.tau * (e.w[a] / e.w[b]);
    for (int a = 0; a < NE; a++)
      for (int b = 0; b < NE; b++) {
        double s = 0;
        for (int k = 0; k < NE; k++) s += S[a][k] * S[k][b];
        S2[a][b] = s;
      }
    for (int a = 0; a < NE; a++)
      for (int b = 0; b < NE; b++) {
        double s = 0;
        for (int k = 0; k < NE; k++) s += S[a][k] * S2[k][b];
        P[a][b] = (a == b) + S[a][b] + .5 * S2[a][b] + s / 6;
      }
    double d = 0;
    for (int q = 0; q < 3; q++) {
      if (T.X[q].empty() || hh[q] == 0) continue;
      M7 X;
      for (int a = 0; a < NE; a++)
        for (int b = 0; b < NE; b++) X[a][b] = .5 * (T.X[q][N2 * i + NE * a + b] + T.X[q][N2 * (i + 1) + NE * a + b]) * (e.w[a] / e.w[b]);
      d += n2(X) * hh[q];
    }
    double E = e.norme();
    mx = std::fmax(mx, E);
    if (!(E < .1)) return false;
    try {
      e.applique(P, (d * 1.15 + .03) * T.tau * E + 7e-13 * T.tau);
    } catch (std::exception &) { return false; }
  }
  mx = std::fmax(mx, e.norme());
  return true;
}
static double prevoit(const Conn &c, double hm, double hr, double &la, int K = 1) {
  double best = 1e9;
  for (const Bouts &b : *c.bo) {
    if (!b.ok) continue;
    Err e;
    e.init(4e-13);
    double mx = 0;
    if (!suit(*c.tr, e, hm, hr, b.la / K, mx)) continue;
    double E = mx * 5;
    for (int s = 0; s < 2; s++) {
      Err f = e;
      double my = 0;
      if (!suit(b.b[s], f, hm, hr, 0, my)) {
        E = 1e9;
        break;
      }
      E = std::fmax(E, my);
    }
    if (E < best) {
      best = E;
      la = b.la;
    }
  }
  return best;
}

static double RAT = 3.5, PLAF = 5e-4;
extern double SEUIL;
static bool simule(const Conn &c, double m, double ro, double hm, double hr, double &la, double &best, double lmax = 1e9, int K = 1);
static const int NK = 6, KS[NK] = {1, 4, 12, 22, 40, 120};
static const double WK[NK] = {1, 1.6, 3, 5, 8, 9.9};
// score: forecast by a rehearsal of the propagation, for K pieces; >= 10: cannot be certified at this size
static double note(Conn &c, double hm, double hr, int i0 = 0) {
  double best = 1e9;
  c.K = 1;
  c.base = 0;
  c.cout = 1e9;
  for (int i = i0; i < NK; i++) {
    double la = 0, E = 1e9;
    simule(c, c.m_, c.r_, hm, hr, la, E, 1e9, KS[i]);
    if (E < 1e8) {
      double q = E / SEUIL * WK[i] + (E < SEUIL ? 0 : 10);
      if (q < best) {
        best = q;
        c.la = la;
        c.K = KS[i];
        c.cout = E;
      }
      if (E < SEUIL) break;
    }
  }
  c.score = best < 1e8 ? best : 1e9;
  return c.score;
}
// rehearsal of the propagation of the error (same formulas as in error.h) along the orbits of the pilot
static bool rejoue(const Traj &T, Err &e, double m, double ro, double hm, double hr, double la, double &mx) {
  typedef Dv<NE, Af> D;
  int n = T.Y.size() / NE - 1;
  double hh[3] = {la, hm, hr};
  Af am(m), ar(ro);
  am.a[2] = hm;
  ar.a[3] = hr;
  double tau = T.tau;
  for (int i = 0; i < n; i++) {
    try {
      e.poids(&T.D[NE * i]);
      double E = e.norme();
      mx = std::fmax(mx, E);
      if (!(E < .02)) return false;
      D y[NE], f[NE];
      for (int a = 0; a < NE; a++) {
        double c = 0;
        for (int j = 0; j < NE; j++) c += std::fabs(e.Q[a][j]) * e.r[j];
        c = 1.6 * std::fmin(c, E) / e.w[a];
        Af v(.5 * (T.Y[NE * i + a] + T.Y[NE * (i + 1) + a]));
        double s = 0;
        for (int q = 0; q < 3; q++) {
          v.a[q + 1] = .5 * (T.dY[q][NE * i + a] + T.dY[q][NE * (i + 1) + a]) * hh[q];
          s += std::fabs(v.a[q + 1]);
        }
        v.r = c + 1.0 * s * s;
        y[a] = D(v);
        y[a].d[a] = Af(1.);
      }
      naz<D>(y, D(am), D(ar), f, 0);
      M7 C0, X;
      for (int a = 0; a < NE; a++)
        for (int b = 0; b < NE; b++) {
          double k = e.w[a] / e.w[b];
          C0[a][b] = f[a].d[b].c * k * tau;
          X[a][b] = f[a].d[b].r * k;
        }
      double d = n2(X);
      for (int v = 1; v < 4; v++) {
        for (int a = 0; a < NE; a++)
          for (int b = 0; b < NE; b++) X[a][b] = f[a].d[b].a[v] * (e.w[a] / e.w[b]);
        d += n2(X);
      }
      M7 S2, P;
      for (int a = 0; a < NE; a++)
        for (int b = 0; b < NE; b++) {
          double s = 0;
          for (int k = 0; k < NE; k++) s += C0[a][k] * C0[k][b];
          S2[a][b] = s;
        }
      for (int a = 0; a < NE; a++)
        for (int b = 0; b < NE; b++) {
          double s = 0;
          for (int k = 0; k < NE; k++) s += C0[a][k] * S2[k][b];
          P[a][b] = (a == b) + C0[a][b] + .5 * S2[a][b] + s / 6;
        }
      e.applique(P, (d * 1.05 + .01) * tau * E + 1.2e-12 * tau);
    } catch (std::exception &) { return false; }
  }
  mx = std::fmax(mx, e.norme());
  return true;
}
double SEUIL = 6e-4;
static bool simule(const Conn &c, double m, double ro, double hm, double hr, double &la, double &best, double lmax, int K) {
  best = 1e9;
  for (const Bouts &b : *c.bo) {
    if (!b.ok || b.la > lmax) continue;
    Err e;
    e.init(5e-13);
    double mx = 0;
    if (!rejoue(*c.tr, e, m, ro, hm, hr, b.la / K, mx) || mx > 3e-3) continue;
    double E = mx * 3;
    for (int s = 0; s < 2; s++) {
      Err f = e;
      double my = 0;
      if (!rejoue(b.b[s], f, m, ro, hm, hr, 0, my)) {
        E = 1e9;
        break;
      }
      E = std::fmax(E, 1.9 * my);
    }
    if (E < best) {
      best = E;
      la = b.la;
    }
  }
  return best < SEUIL;
}
static vector<Conn> balaye(double m, double ro, const Col *col, int N) {
  Pil P(m, ro);
  vector<Conn> L;
  for (int q = 0; q < 2; q++) {
    if (col[q].j == 0) continue;
    vector<int> s(N + 1);
    double o[7];
    for (int i = 0; i <= N; i++) {
      int r = P.arc(2 * M_PI * i / N, col[q], o, 60, 1e-8);
      s[i] = r == 1 ? (int)o[4] : 0;
    }
    for (int i = 0; i < N; i++) {
      if ((s[i] * s[i + 1] == -1) || (s[i] != 0 && s[i + 1] == 0 && s[(i + N - 1) % N] == 0)) {
        Conn c;
        c.j = col[q].j;
        c.gm = c.gr = 0;
        double x;
        if (!P.centre(col[q], 2 * M_PI * (i + (s[i] * s[i + 1] == -1 ? .5 : 0)) / N, M_PI / N, x)) continue;
        c.chi = x;
        c.co = col[q];
        if (mesure(m, ro, c, col[q])) L.push_back(c);
      }
    }
  }
  return L;
}
static double wmax(const Err &e) {
  double m = 0;
  for (int i = 0; i < NE; i++) m = std::fmax(m, e.w[i]);
  return m;
}
struct Res {
  bool ok;
  std::string pb;
  double E, t;
};
static Flot9 F;
static double ldel = 0;
static Af affine(const P3 &p) {
  Af a;
  a.c = p.c[0];
  a.a[0] = 0;
  a.a[1] = p.c[1];
  a.a[2] = p.c[2];
  a.a[3] = p.c[3];
  double r = p.r;
  for (int i = 4; i < NM; i++) r += std::fabs(p.c[i]);
  a.r = r;
  return a;
} // monomials 1,2,3 = x1,x2,x3
static P3 comp3(const P2 &a, const vector<vector<P3>> &pu) {
  P3 o;
  const Tab<2> &t = tab<2>();
  for (int i = 0; i < P2::NM; i++)
    if (a.c[i] != 0) o = o + a.c[i] * pu[t.ex[i][0]][t.ex[i][1]];
  o.r += a.r;
  return o;
}
static Iv Xiv(const Iv *a, int j) {
  Iv X1 = car(a[0]) - car(a[1]), X2 = 2. * (a[0] * a[1]), Y1 = car(a[2]) - car(a[3]), Y2 = 2. * (a[2] * a[3]);
  Iv k = j == 3 ? car(inv(car(a[0]) + car(a[1]))) : car(inv(car(a[2]) + car(a[3])));
  return (X1 * Y1 + X2 * Y2) * k;
}
// no collision 1-2 or 1-3 during [ta,tb]: the vectors u and z are not zero, or one of the two angular momenta keeps its sign; otherwise the
// interval of time is cut in two
static bool libre(Flot9 &F, const Err &e, int l, double ta, double tb, int prof) {
  Iv a[NE];
  for (int i = 0; i < 8; i++) a[i] = F.range(i, ta, tb, l, e.tu[i]);
  bool z = false;
  for (int k = 0; k < 2; k++) {
    int u = 2 * k, v = 2 * k + 1;
    if (a[u].l <= 0 && a[u].h >= 0 && a[v].l <= 0 && a[v].h >= 0) z = true;
  }
  if (!z) return true;
  for (int k = 0; k < 2; k++) {
    Iv w = a[2 * k] * a[2 * k + 5] - a[2 * k + 1] * a[2 * k + 4];
    if (w.l > 0 || w.h < 0) return true;
  }
  if (prof >= 9) return false;
  double tm = .5 * (ta + tb);
  return libre(F, e, l, ta, tm, prof + 1) && libre(F, e, l, tm, tb, prof + 1);
}
// certifies the cell (m0+-dm)x(r0+-dr) with the connection c: 4 lanes = 4 quarters of the cell
static Res certifie(double m0, double dm, double r0, double dr, const Conn &c, const Col &col, double la) {
  Res R{false, "", 0, 0};
  double t0 = tms();
  try {
    Depart D(m0, dm, r0, dr);
    P3 mm[VL], rr[VL];
    Af am[VL], ar_[VL];
    double chi[VL];
    double tin = 0, tout = 1e9;
    Err er[VL];
    P3 par[NPAR + 1][VL];
    for (int l = 0; l < VL; l++) {
      double sx = l & 1 ? .5 : -.5, sy = l & 2 ? .5 : -.5;
      double mc = m0 + sx * dm, rc = r0 + sy * dr;
      Pil P(mc, rc);
      double x0 = c.chi + c.gm * (mc - m0) + c.gr * (rc - r0), x;
      if (!P.centre(col, x0, la * .2, x)) {
        R.pb = "center";
        return R;
      }
      chi[l] = x;
      double o[7];
      for (int s = -1; s <= 1; s += 2) {
        if (P.arc(x + s * la, col, o) != 1) {
          R.pb = "edge";
          return R;
        }
        tin = std::fmax(tin, o[0]);
        tout = std::fmin(tout, o[3]);
        if (o[4] != (s < 0 ? c.cg : -c.cg)) {
          R.pb = "side";
          return R;
        }
      }
      vector<vector<P3>> pu(DEG + 1, vector<P3>(DEG + 1));
      {
        P3 u = P3::var(1, sx, .5), v = P3::var(2, sy, .5), a(1.);
        for (int i = 0; i <= DEG; i++) {
          P3 b = a;
          for (int j = 0; i + j <= DEG; j++) {
            pu[i][j] = b;
            b = b * v;
          }
          a = a * u;
        }
      }
      P3 m = comp3(D.m, pu), ro = comp3(D.ro, pu);
      mm[l] = m;
      rr[l] = ro;
      {
        P3 m3 = ro * m;
        par[P_M][l] = m;
        par[P_RM][l] = m3;
        par[P_HM][l] = .5 * m;
        par[P_HM3][l] = .5 * m3;
        par[P_HP2][l] = .5 * (1. + m);
        par[P_HP3][l] = .5 * (1. + m3);
        par[P_M3][l] = m3;
        par[P_MM][l] = m * m;
        par[P_MM3][l] = m * m3;
        par[NPAR][l] = ro;
      }
      am[l] = affine(m);
      ar_[l] = affine(ro);
      P3 d = P3::var(0, 0, la) + P3::var(1, 0, c.gm * dm * .5) + P3::var(2, 0, c.gr * dr * .5);
      double xc = .99999999 * EPS0 * std::cos(x), yc = .99999999 * EPS0 * std::sin(x);
      P3 cs(1.), sn = d, pw = d;
      double fa = 1;
      for (int k = 2; k <= 9; k++) {
        pw = pw * d;
        fa *= k;
        double s = (k / 2) % 2 ? -1 : 1;
        if (k % 2 == 0) cs = cs + (s / fa) * pw;
        else sn = sn + (s / fa) * pw;
      }
      {
        double q = d.norm() + d.r, p = 1;
        for (int k = 0; k < 10; k++) p *= q;
        cs.r += p / 3e6 + 1e-16;
        sn.r += p / 3e6 + 1e-16;
      }
      P3 x1 = xc * cs - yc * sn, x2 = yc * cs + xc * sn;
      P3 px[NS + 1], py[NS + 1];
      px[1] = x1;
      py[1] = x2;
      for (int k = 2; k <= NS; k++) {
        px[k] = px[k - 1] * x1;
        py[k] = py[k - 1] * x2;
      }
      P3 h[2];
      for (int q = 0; q < 2; q++) {
        h[q] = comp3(D.P[q][0], pu) * x1 + comp3(D.P[q][1], pu) * x2;
        for (int k = 2; k <= NS; k++)
          for (int i = 0; i <= k; i++) {
            P3 t = comp3(D.g[q].a[i][k - i], pu);
            if (i > 0) t = t * px[i];
            if (k > i) t = t * py[k - i];
            h[q] = h[q] + t;
          }
        h[q].r += D.c2 * EPS0 * EPS0;
      }
      P3 z1 = (1. - m) / (2. * (1. + m)) + x1, z2 = .5 * comp3(D.s3, pu) + x2, y[NE];
      depart9<P3>(z1, z2, h[0], h[1], m, ro, y);
      double s = 0;
      for (int i = 0; i < NE; i++) {
        for (int q = 0; q < NM; q++) F.nd[i].c[0][q][l] = y[i].c[q];
        double e = y[i].r;
        s += e * e;
      }
      er[l].init(std::sqrt(s));
      if (verb > 1 && l == 0) printf("   E0 %.3g c2e2 %.3g\n", std::sqrt(s), D.c2 * EPS0 * EPS0);
    }
    if (!(tout > tin + .2)) {
      R.pb = "time";
      return R;
    }
    for (int k = 0; k <= NPAR; k++) F.pa[k].set(par[k]);
    const Traj *Tr = c.tr.get();
    double tT = 0;
    auto unpas = [&](double hmax_, double &h) {
      {
        int n = Tr->J.size() / (NE * NE) - 1;
        int i = std::min(n, (int)(tT / Tr->tau + .5));
        for (int l = 0; l < VL; l++) er[l].poids(&Tr->D[NE * i]);
      }
      F.serie();
      h = std::fmin(F.pas(TOL), hmax_);
      V del = F.defaut(h);
      ldel = hmax(del);
      double Em = 0;
      for (int l = 0; l < VL; l++) {
        propage(F, er[l], h, NB, l, del[l], am[l], ar_[l]);
        double e = er[l].norme();
        if (!(e < .02)) throw runtime_error("E");
        Em = std::fmax(Em, e);
      }
      R.E = Em;
      tT += h;
    };
    auto fini = [&](double h) {
      V ar = F.avance(h);
      for (int l = 0; l < VL; l++)
        for (int i = 0; i < NE; i++) er[l].r[i] += 1.0001 * ar[l] * wmax(er[l]);
    };
    auto aucol = [&]() -> bool {
      for (int l = 0; l < VL; l++) {
        P3 y[NE], o[4];
        double E = er[l].norme();
        for (int i = 0; i < NE; i++) {
          for (int q = 0; q < NM; q++) y[i].c[q] = F.nd[i].c[0][q][l];
          y[i].r = E / er[l].w[i];
        }
        lecol9<P3>(y, mm[l], rr[l], col.j, o);
        Iv n = o[0].iv(), X = o[1].iv(), Z = o[2].iv();
        if (!(o[3].iv().l > 0 && n.l >= col.g && X.l > col.wm && X.h < col.wp && Z.h < -((-col.zb) * col.zb))) {
          char b[200];
          snprintf(b, 200, "neck nu %.4f/%.4f X [%.3f,%.3f] Z2 %.3f E %.2g", n.l, col.g, X.l, X.h, Z.h, E);
          R.pb = b;
          return false;
        }
      }
      return true;
    };
    double t = 0, T1 = tin + .12, Tf = tout - .05;
    bool dedans = false;
    while (true) {
      double h;
      unpas(t < T1 ? T1 - t : std::fmin(.15, Tf - t), h);
      R.t = t;
      for (int l = 0; l < VL; l++)
        for (int q = 0; q < 4; q++)
          if (!libre(F, er[l], l, h * q / 4, h * (q + 1) / 4, 0)) {
            R.pb = "collision";
            return R;
          } // at a collision 1-2 or 1-3 the two angular momenta are zero (u x a = - rho z x b, rho > 0)
      if (verb > 1) printf("   t %.3f h %.3f E %.2g del %.2g\n", t, h, R.E, ldel);
      fini(h);
      t += h;
      if (t >= T1 * (1 - 1e-12)) {
        if (aucol()) {
          dedans = true;
          break;
        }
        if (t >= Tf * (1 - 1e-12)) break;
      }
    }
    if (!dedans) return R;
    R.pb = "";
    if (verb > 2) {
      double pire = 0, pireE = 0;
      srand(7);
      for (int l = 0; l < VL; l++)
        for (int k = 0; k < 12; k++) {
          double xx[3];
          for (double &q : xx) q = 2 * (rand() / (double)RAND_MAX) - 1;
          if (k < 8) {
            xx[0] = k & 1 ? 1 : -1;
            xx[1] = k & 2 ? 1 : -1;
            xx[2] = k & 4 ? 1 : -1;
          }
          double mv = 0, rv = 0, dv = 0;
          (void)dv;
          const T3 &tb = tab<3>();
          auto ev = [&](const P3 &p) {
            double s = 0;
            for (int q = 0; q < NM; q++) {
              double t = p.c[q];
              for (int v = 0; v < 3; v++)
                for (int e = 0; e < tb.ex[q][v]; e++) t *= xx[v];
              s += t;
            }
            return s;
          };
          mv = ev(mm[l]);
          rv = ev(rr[l]);
          Pil P(mv, rv);
          double ch = chi[l] + la * xx[0] + c.gm * dm * .5 * xx[1] + c.gr * dr * .5 * xx[2];
          double y[NE];
          P.y0(ch, y);
          P.flot(y, t, 1e-13);
          double e = 0;
          for (int i = 0; i < NE; i++) {
            double s = 0;
            for (int q = 0; q < NM; q++) {
              double w = F.nd[i].c[0][q][l];
              for (int v = 0; v < 3; v++)
                for (int a = 0; a < tb.ex[q][v]; a++) w *= xx[v];
              s += w;
            }
            double d = (s - y[i]) * er[l].w[i];
            e += d * d;
          }
          e = std::sqrt(e);
          pire = std::fmax(pire, e / er[l].norme());
          pireE = std::fmax(pireE, e);
        }
      printf("   check at T=%.3f : largest true error %.2g, bound %.2g, largest ratio %.3g\n", t, pireE, er[0].norme(), pire);
    }
    // the two ends leave by the opposite doors
    static V sv[NE][NM];
    for (int i = 0; i < NE; i++) memcpy(sv[i], F.nd[i].c[0], sizeof sv[i]);
    Err e0[VL];
    memcpy(e0, er, sizeof er);
    static const T3 &tb = tab<3>();
    static int im1[NM];
    static bool ini = false;
    if (!ini) {
      ini = true;
      for (int q = 0; q < NM; q++) {
        int e[3] = {0, tb.ex[q][1], tb.ex[q][2]};
        im1[q] = tb.id(e);
      }
    }
    for (int s = -1; s <= 1; s += 2) {
      int cote = s < 0 ? c.cg : -c.cg;
      memcpy(er, e0, sizeof er);
      for (int i = 0; i < NE; i++) {
        V z[NM];
        memset(z, 0, sizeof z);
        V a = vs(0);
        for (int q = 0; q < NM; q++) {
          double sg = (tb.ex[q][0] % 2 && s < 0) ? -1 : 1;
          z[im1[q]] += sg * sv[i][q];
          a += vabs(sv[i][q]);
        }
        memcpy(F.nd[i].c[0], z, sizeof z);
        for (int l = 0; l < VL; l++)
          for (int k = 0; k < NE; k++) er[l].r[k] += 9 * U * a[l] * wmax(er[l]);
      }
      for (const Bouts &b : *c.bo)
        if (b.la == la) {
          Tr = &b.b[s < 0 ? 0 : 1];
          tT = 0;
        }
      bool sorti[VL] = {};
      int ns = 0;
      double t1 = 0;
      while (ns < VL) {
        if (t1 > 15) {
          R.pb = "long way out";
          return R;
        }
        double h;
        unpas(.6, h);
        for (int l = 0; l < VL; l++) {
          if (sorti[l]) continue;
          for (int q = 0; q < 4 && !sorti[l]; q++) {
            Iv a[4];
            for (int i = 0; i < 4; i++) a[i] = F.range(i, h * q / 4, h * (q + 1) / 4, l, er[l].tu[i]);
            Iv X = Xiv(a, col.j);
            if (cote > 0 ? !(X.l > col.wm) : !(X.h < col.wp)) {
              R.pb = "wrong door";
              return R;
            }
            if (cote > 0 ? X.l > col.wp : X.h < col.wm) {
              sorti[l] = true;
              ns++;
            }
          }
        }
        fini(h);
        t1 += h;
      }
    }
    R.ok = true;
  } catch (std::exception &e) { R.pb = e.what(); }
  R.t = tms() - t0 + 0 * R.t;
  return R;
}
// the arc [-la,la] is cut into K pieces, all followed until the same instant S; the two ends start from the first and from the last piece
static Res certifieK(double m0, double dm, double r0, double dr, const Conn &c, const Col &col, double la, int K) {
  Res R{false, "", 0, 0};
  double t0 = tms();
  try {
    Depart D(m0, dm, r0, dr);
    P3 mm[VL], rr[VL];
    Af am[VL], ar_[VL];
    double chi[VL];
    double tin = 0, tout = 1e9;
    Err er[VL];
    P3 par[NPAR + 1][VL];
    vector<vector<P3>> PU[VL];
    for (int l = 0; l < VL; l++) {
      double sx = l & 1 ? .5 : -.5, sy = l & 2 ? .5 : -.5;
      double mc = m0 + sx * dm, rc = r0 + sy * dr;
      Pil P(mc, rc);
      double x0 = c.chi + c.gm * (mc - m0) + c.gr * (rc - r0), x;
      if (!P.centre(col, x0, la * .2, x)) {
        R.pb = "center";
        return R;
      }
      chi[l] = x;
      double o[7];
      for (int s = -1; s <= 1; s += 2) {
        if (P.arc(x + s * la, col, o) != 1) {
          R.pb = "edge";
          return R;
        }
        tin = std::fmax(tin, o[0]);
        tout = std::fmin(tout, o[3]);
        if (o[4] != (s < 0 ? c.cg : -c.cg)) {
          R.pb = "side";
          return R;
        }
      }
      vector<vector<P3>> pu(DEG + 1, vector<P3>(DEG + 1));
      {
        P3 u = P3::var(1, sx, .5), v = P3::var(2, sy, .5), a(1.);
        for (int i = 0; i <= DEG; i++) {
          P3 b = a;
          for (int j = 0; i + j <= DEG; j++) {
            pu[i][j] = b;
            b = b * v;
          }
          a = a * u;
        }
      }
      P3 m = comp3(D.m, pu), ro = comp3(D.ro, pu);
      mm[l] = m;
      rr[l] = ro;
      {
        P3 m3 = ro * m;
        par[P_M][l] = m;
        par[P_RM][l] = m3;
        par[P_HM][l] = .5 * m;
        par[P_HM3][l] = .5 * m3;
        par[P_HP2][l] = .5 * (1. + m);
        par[P_HP3][l] = .5 * (1. + m3);
        par[P_M3][l] = m3;
        par[P_MM][l] = m * m;
        par[P_MM3][l] = m * m3;
        par[NPAR][l] = ro;
      }
      am[l] = affine(m);
      ar_[l] = affine(ro);
      PU[l] = pu;
    }
    if (!(tout > tin + .2)) {
      R.pb = "time";
      return R;
    }
    for (int k = 0; k <= NPAR; k++) F.pa[k].set(par[k]);
    auto depart = [&](int p) {
      for (int l = 0; l < VL; l++) {
        const vector<vector<P3>> &pu = PU[l];
        const P3 &m = mm[l], &ro = rr[l];
        double x = chi[l];
        P3 d = P3::var(0, (2 * p + 1 - K) * la / K, la / K * (1 + 1e-9)) + P3::var(1, 0, c.gm * dm * .5) + P3::var(2, 0, c.gr * dr * .5);
        double xc = .99999999 * EPS0 * std::cos(x), yc = .99999999 * EPS0 * std::sin(x);
        P3 cs(1.), sn = d, pw = d;
        double fa = 1;
        for (int k = 2; k <= 9; k++) {
          pw = pw * d;
          fa *= k;
          double s = (k / 2) % 2 ? -1 : 1;
          if (k % 2 == 0) cs = cs + (s / fa) * pw;
          else sn = sn + (s / fa) * pw;
        }
        {
          double q = d.norm() + d.r, p = 1;
          for (int k = 0; k < 10; k++) p *= q;
          cs.r += p / 3e6 + 1e-16;
          sn.r += p / 3e6 + 1e-16;
        }
        P3 x1 = xc * cs - yc * sn, x2 = yc * cs + xc * sn;
        P3 px[NS + 1], py[NS + 1];
        px[1] = x1;
        py[1] = x2;
        for (int k = 2; k <= NS; k++) {
          px[k] = px[k - 1] * x1;
          py[k] = py[k - 1] * x2;
        }
        P3 h[2];
        for (int q = 0; q < 2; q++) {
          h[q] = comp3(D.P[q][0], pu) * x1 + comp3(D.P[q][1], pu) * x2;
          for (int k = 2; k <= NS; k++)
            for (int i = 0; i <= k; i++) {
              P3 t = comp3(D.g[q].a[i][k - i], pu);
              if (i > 0) t = t * px[i];
              if (k > i) t = t * py[k - i];
              h[q] = h[q] + t;
            }
          h[q].r += D.c2 * EPS0 * EPS0;
        }
        P3 z1 = (1. - m) / (2. * (1. + m)) + x1, z2 = .5 * comp3(D.s3, pu) + x2, y[NE];
        depart9<P3>(z1, z2, h[0], h[1], m, ro, y);
        double s = 0;
        for (int i = 0; i < NE; i++) {
          for (int q = 0; q < NM; q++) F.nd[i].c[0][q][l] = y[i].c[q];
          double e = y[i].r;
          s += e * e;
        }
        er[l].init(std::sqrt(s));
        if (verb > 1 && l == 0) printf("   E0 %.3g c2e2 %.3g\n", std::sqrt(s), D.c2 * EPS0 * EPS0);
      }
    };
    const Traj *Tr = c.tr.get();
    double tT = 0;
    auto unpas = [&](double hmax_, double &h) {
      {
        int n = Tr->J.size() / (NE * NE) - 1;
        int i = std::min(n, (int)(tT / Tr->tau + .5));
        for (int l = 0; l < VL; l++) er[l].poids(&Tr->D[NE * i]);
      }
      F.serie();
      h = std::fmin(F.pas(TOL), hmax_);
      V del = F.defaut(h);
      ldel = hmax(del);
      double Em = 0;
      for (int l = 0; l < VL; l++) {
        propage(F, er[l], h, NB, l, del[l], am[l], ar_[l]);
        double e = er[l].norme();
        if (!(e < .02)) throw runtime_error("E");
        Em = std::fmax(Em, e);
      }
      R.E = Em;
      tT += h;
    };
    auto fini = [&](double h) {
      V ar = F.avance(h);
      for (int l = 0; l < VL; l++)
        for (int i = 0; i < NE; i++) er[l].r[i] += 1.0001 * ar[l] * wmax(er[l]);
    };
    auto aucol = [&]() -> bool {
      for (int l = 0; l < VL; l++) {
        P3 y[NE], o[4];
        double E = er[l].norme() + (K > 1 ? 1e-12 * wmax(er[l]) : 0);
        for (int i = 0; i < NE; i++) {
          for (int q = 0; q < NM; q++) y[i].c[q] = F.nd[i].c[0][q][l];
          y[i].r = E / er[l].w[i];
        }
        lecol9<P3>(y, mm[l], rr[l], col.j, o);
        Iv n = o[0].iv(), X = o[1].iv(), Z = o[2].iv();
        if (!(o[3].iv().l > 0 && n.l >= col.g && X.l > col.wm && X.h < col.wp && Z.h < -((-col.zb) * col.zb))) {
          char b[200];
          snprintf(b, 200, "neck nu %.4f/%.4f X [%.3f,%.3f] Z2 %.3f E %.2g", n.l, col.g, X.l, X.h, Z.h, E);
          R.pb = b;
          return false;
        }
      }
      return true;
    };
    static const T3 &tb = tab<3>();
    static int im1[NM];
    static bool ini = false;
    if (!ini) {
      ini = true;
      for (int q = 0; q < NM; q++) {
        int e[3] = {0, tb.ex[q][1], tb.ex[q][2]};
        im1[q] = tb.id(e);
      }
    }
    double TS = -1;
    for (int p = 0; p < K; p++) {
      depart(p);
      Tr = c.tr.get();
      tT = 0;
      double t = 0, T1 = TS < 0 ? tin + .12 : TS, Tf = tout - .05;
      bool dedans = false;
      while (true) {
        double h;
        unpas(t < T1 ? T1 - t : std::fmin(.15, Tf - t), h);
        R.t = t;
        for (int l = 0; l < VL; l++)
          for (int q = 0; q < 4; q++)
            if (!libre(F, er[l], l, h * q / 4, h * (q + 1) / 4, 0)) {
              R.pb = "collision";
              return R;
            } // at a collision 1-2 or 1-3 the two angular momenta are zero (u x a = - rho z x b, rho > 0)
        if (verb > 1) printf("   t %.3f h %.3f E %.2g del %.2g\n", t, h, R.E, ldel);
        fini(h);
        t += h;
        if (t >= T1 * (1 - 1e-12)) {
          if (aucol()) {
            dedans = true;
            break;
          }
          if (TS >= 0 || t >= Tf * (1 - 1e-12)) break;
        }
      }
      if (!dedans) return R;
      R.pb = "";
      if (TS < 0) TS = t;
      // the two ends leave by the opposite doors
      static V sv[NE][NM];
      for (int i = 0; i < NE; i++) memcpy(sv[i], F.nd[i].c[0], sizeof sv[i]);
      Err e0[VL];
      memcpy(e0, er, sizeof er);
      for (int s = -1; s <= 1; s += 2) {
        if (s < 0 ? p > 0 : p < K - 1) continue;
        int cote = s < 0 ? c.cg : -c.cg;
        memcpy(er, e0, sizeof er);
        for (int i = 0; i < NE; i++) {
          V z[NM];
          memset(z, 0, sizeof z);
          V a = vs(0);
          for (int q = 0; q < NM; q++) {
            double sg = (tb.ex[q][0] % 2 && s < 0) ? -1 : 1;
            z[im1[q]] += sg * sv[i][q];
            a += vabs(sv[i][q]);
          }
          memcpy(F.nd[i].c[0], z, sizeof z);
          for (int l = 0; l < VL; l++)
            for (int k = 0; k < NE; k++) er[l].r[k] += 9 * U * a[l] * wmax(er[l]);
        }
        for (const Bouts &b : *c.bo)
          if (b.la == la) {
            Tr = &b.b[s < 0 ? 0 : 1];
            tT = 0;
          }
        bool sorti[VL] = {};
        int ns = 0;
        double t1 = 0;
        while (ns < VL) {
          if (t1 > 15) {
            R.pb = "long way out";
            return R;
          }
          double h;
          unpas(.6, h);
          for (int l = 0; l < VL; l++) {
            if (sorti[l]) continue;
            for (int q = 0; q < 4 && !sorti[l]; q++) {
              Iv a[4];
              for (int i = 0; i < 4; i++) a[i] = F.range(i, h * q / 4, h * (q + 1) / 4, l, er[l].tu[i]);
              Iv X = Xiv(a, col.j);
              if (cote > 0 ? !(X.l > col.wm) : !(X.h < col.wp)) {
                R.pb = "wrong door";
                return R;
              }
              if (cote > 0 ? X.l > col.wp : X.h < col.wm) {
                sorti[l] = true;
                ns++;
              }
            }
          }
          fini(h);
          t1 += h;
        }
      }
    } // pieces
    R.ok = true;
  } catch (std::exception &e) { R.pb = e.what(); }
  R.t = tms() - t0 + 0 * R.t;
  return R;
}
static int N00 = 6000;
static long nbox = 0, nfail = 0;
static double aire = 0;

// complete search at the centre of a cell; large: all the necks are tried, otherwise some of them
static vector<Conn> cherche(double m0, double dm, double r0, double dr, int N, bool large = false) {
  Col col[2];
  for (int q = 0; q < 2; q++)
    if (!choix(q + 2, m0, r0, dm * .2, dr * .2, col[q])) col[q].j = 0;
  vector<Conn> L = balaye(m0, r0, col, N);
  if (verb)
    for (Conn &c : L) printf("  found E%d chi %.6f width %.3g mind %.3g tin %.2f\n", c.j, c.chi, c.larg, c.mind, c.tin);
  vector<Col> K[2];
  for (int q = 0; q < 2; q++) {
    K[q] = cols(q + 2, m0, r0, dm * .5, dr * .5);
    if (K[q].empty() && large) K[q] = cols(q + 2, m0, r0, dm * .05, dr * .05);
  }
  auto tri = [](vector<Conn> &G) { std::sort(G.begin(), G.end(), [](const Conn &a, const Conn &b) { return a.score < b.score; }); };
  // each connection is tried at the size of the cell, then at a tenth and at a hundredth of it: the ones which work only at a smaller size
  // are kept for the parts of the cell
  vector<Conn> A;
  for (const Conn &c0 : L) {
    const vector<Col> &k = K[c0.j - 2];
    vector<Conn> M;
    size_t pas = large ? 1 : std::max<size_t>(1, k.size() / 5);
    double lmax = 0;
    for (size_t i = 0; i < k.size(); i += pas) {
      Conn c = c0;
      if (!mesure(m0, r0, c, k[i])) continue;
      c.co = k[i];
      lmax = std::fmax(lmax, c.larg);
      M.push_back(c);
      if (!large && M.size() == 1) {
        note(M[0], dm * .5, dr * .5);
        if (M[0].score < .3) break;
      }
    }
    Conn best;
    best.score = 1e18;
    double pen = 0;
    for (double fac = 1; fac > 5e-3 && best.score > 1e8; fac *= .1, pen += 1000)
      for (const Conn &c1 : M) {
        Conn c = c1;
        note(c, dm * fac * .5, dr * fac * .5);
        if (c.score >= 10) continue;
        c.score += pen;
        if (c.score < best.score) best = c;
        if (best.score < pen + .25) break;
      }
    if (best.score < 1e8) A.push_back(best);
  }
  tri(A);
  if (A.size() > 9) A.resize(9);
  if (verb)
    for (Conn &c : A)
      printf("  choice E%d chi %.6f width %.3g la %.2g K %d cost %.3g score %.4g col [%.3f %.3f] f %.2f mind %.2g tin %.2f\n", c.j, c.chi,
             c.larg, c.la, c.K, c.cout, c.score, c.co.wm, c.co.wp, c.co.f, c.mind, c.tin);
  return A;
}
static long nech = 0;
static double tdeb = 0, TMAX = 3000;
static bool tfin = false;
static void
traite(double m0, double dm, double r0, double dr, vector<Conn> L, int prof,
       int frais = 0) { // divides until the size which is expected to work, then certifies; frais: depth of the last complete search
  if (nech > 40) return;
  if (tms() - tdeb > TMAX) {
    if (!tfin) tfin = true;
    nfail++;
    printf("FAIL %.17g %.17g %.17g %.17g time\n", m0, dm, r0, dr);
    fflush(stdout);
    return;
  }
  vector<Conn> G, Pe;
  for (Conn c0 : L) {
    if ((int)G.size() >= (prof > frais + 1 ? 3 : 6) && prof > 0) {
      Pe.push_back(c0);
      continue;
    }
    Col k;
    Pe.push_back(c0);
    if (!refait(c0.co, m0, r0, dm, dr, k) && !choix(c0.j, m0, r0, dm, dr, k, c0.co.f, c0.co.a, c0.co.b) && !choix(c0.j, m0, r0, dm, dr, k))
      continue;
    Conn c = c0;
    if (!mesure(m0, r0, c, k)) continue;
    if (c.mind < 1e-9) continue;
    c.co = k;
    note(c, dm * .5, dr * .5, prof == frais || c0.score >= 10 ? 0 : c0.K == 120 ? 4 : c0.K == 40 ? 2 : c0.K == 22 ? 1 : c0.K == 12 ? 1 : 0);
    if (c.score > 1e8) continue;
    G.push_back(c);
    Pe.pop_back();
  }
  auto cle = [](const Conn &a) { return a.score + (a.nc >= 2 ? 4 : 0); };
  std::sort(G.begin(), G.end(), [&](const Conn &a, const Conn &b) { return cle(a) < cle(b); });
  if (verb > 1)
    for (Conn &c : G)
      printf("   depth %d dm %.2g dr %.2g E%d %.5f score %.3g K %d cost %.3g la %.2g width %.2g mind %.2g nc %d\n", prof, dm, dr, c.j, c.chi,
             c.score, c.K, c.cout, c.la, c.larg, c.mind, c.nc);
  if (G.empty() && prof >= frais + (frais ? 3 : 1)) {
    vector<Conn> N = cherche(m0, dm, r0, dr, 20000, true);
    if (!N.empty()) {
      traite(m0, dm, r0, dr, N, prof + 1, prof + 1);
      return;
    }
  }
  vector<Conn> suite_ = G;
  for (const Conn &c : Pe) suite_.push_back(c);
  if (suite_.size() > 12) suite_.resize(12);
  auto coupe = [&]() {
    bool cm = true, cr = true;
    if (!G.empty()) {
      const Conn &c = G[0];
      double w, a, b;
      simule(c, m0, r0, dm * .25, dr * .5, w, a, 1e9, c.K);
      simule(c, m0, r0, dm * .5, dr * .25, w, b, 1e9, c.K);
      if (a >= 1e8 && b >= 1e8) {
        if (c.Dm * dm > c.Dr * dr) a = 0;
        else b = 0;
      }
      cm = a <= b;
      cr = !cm;
      if (dm * 400 < dr) {
        cm = false;
        cr = true;
      } else if (dr * 400 < dm) {
        cm = true;
        cr = false;
      }
    }
    for (int i = 0; i < (cm ? 2 : 1); i++)
      for (int k = 0; k < (cr ? 2 : 1); k++)
        traite(cm ? m0 + (i ? .5 : -.5) * dm : m0, cm ? dm * .5 : dm, cr ? r0 + (k ? .5 : -.5) * dr : r0, cr ? dr * .5 : dr, suite_,
               prof + 1, frais);
  };
  auto echec = [&](const char *w) {
    nfail++;
    nech++;
    printf("FAIL %.17g %.17g %.17g %.17g %s\n", m0, dm, r0, dr, w);
    fflush(stdout);
  };
  if (G.empty()) {
    if (prof > frais + 6) {
      echec("no connection");
      return;
    }
    coupe();
    return;
  }
  // fewer pieces if the cell is cut in two: this is cheaper
  if (G[0].score < 10 && G[0].K > 4 && prof < 24) {
    const Conn &c = G[0];
    int K1 = c.K == 120 ? 40 : c.K == 40 ? 12 : 4;
    double w, a = 1e9, b = 1e9;
    if (simule(c, m0, r0, dm * .25, dr * .5, w, a, 1e9, K1) || simule(c, m0, r0, dm * .5, dr * .25, w, b, 1e9, K1)) {
      bool cm = a <= b;
      for (int i = 0; i < 2; i++)
        traite(cm ? m0 + (i ? .5 : -.5) * dm : m0, cm ? dm * .5 : dm, cm ? r0 : r0 + (i ? .5 : -.5) * dr, cm ? dr : dr * .5, suite_,
               prof + 1, frais);
      return;
    }
  }
  int essais = 0;
  vector<double> vus;
  for (size_t i = 0; i < G.size() && (int)vus.size() < 4 && essais < 24; i++) {
    Conn &c = G[i];
    if (c.score >= 10) continue;
    bool deja = false;
    for (double x : vus)
      if (std::fabs(x - c.chi) < 1e-7) deja = true;
    if (deja) continue;
    vus.push_back(c.chi);
    double la = c.la, E = c.cout;
    int K = c.K;
    for (int es = 0; es < 10; es++) {
      essais++;
      double tt = tms();
      Res R = K == 1 ? certifie(m0, dm, r0, dr, c, c.co, la) : certifieK(m0, dm, r0, dr, c, c.co, la, K);
      tt = tms() - tt;
      if (verb || R.ok)
        printf("%s %.17g %.17g %.17g %.17g E%d chi %.10g la %.3g forecast %.2g mind %.2g E %.2g %.2fs K %d %s\n", R.ok ? "OK" : "no", m0, dm,
               r0, dr, c.j, c.chi, la, E, c.mind, R.E, tt, K, R.pb.c_str()),
            fflush(stdout);
      if (R.ok) {
        nbox++;
        aire += 4 * dm * dr;
        return;
      }
      bool coll = R.pb == "collision";
      if (coll) {
        c.nc++;
        for (Conn &d : suite_)
          if (d.j == c.j && std::fabs(d.chi - c.chi) < 1e-9) d.nc = c.nc;
      }
      double lm = la * .9;
      K = 0;
      if (coll) {
        double l2 = 0, lim = lm * .25;
        for (const Bouts &b : *c.bo)
          if (b.ok && b.la < lim && b.la > l2) l2 = b.la;
        if (es >= (dm < 2e-5 ? 5 : dm < 1.5e-4 ? 3 : 2)) l2 = 0;
        if (l2 > 0) {
          la = l2;
          K = 1;
          E = -1;
        }
        if (!K) break;
        continue;
      }
      for (int k = 0; k < (coll ? 3 : NK); k++) {
        if (!coll && KS[k] < c.K) continue;
        if (simule(c, m0, r0, dm * .5, dr * .5, la, E, lm, KS[k])) {
          K = KS[k];
          break;
        }
      }
      if (!K || (!coll && es >= 1)) break;
    }
  }
  if (prof >= frais + 9) {
    vector<Conn> N = cherche(m0, dm, r0, dr, 20000, true);
    if (!N.empty()) {
      traite(m0, dm, r0, dr, N, prof + 1, prof + 1);
      return;
    }
  }
  if (prof > 34) {
    echec("too small");
    return;
  }
  coupe();
}
int main(int ac, char **av) {
  fesetround(FE_UPWARD);
  for (int i = 1; i < ac; i++) {
    std::string s = av[i];
    if (s == "-v") verb = 1;
    else if (s == "-vv") verb = 2;
    else if (s == "-c") verb = 3;
    else if (s.substr(0, 2) == "t=") TMAX = atof(s.c_str() + 2);
    else if (s.substr(0, 2) == "c=") RAT = atof(s.c_str() + 2);
    else if (s.substr(0, 2) == "n=") N00 = atoi(s.c_str() + 2);
    else if (s.substr(0, 2) == "f=") force = atoi(s.c_str() + 2);
  }
  std::string line;
  while (std::getline(std::cin, line)) {
    std::istringstream is(line);
    double m0, dm, r0, dr;
    if (!(is >> m0 >> dm >> r0 >> dr)) continue;
    double t0 = tms();
    nech = 0;
    tdeb = t0;
    tfin = false;
    vector<Conn> L = cherche(m0, dm, r0, dr, N00);
    if (L.empty()) { Col c0[2]; }
    if (force >= 0 && force < (int)L.size()) L = {L[force]};
    double tb = tms() - t0;
    long n0 = nbox, f0 = nfail;
    double a0 = aire;
    traite(m0, dm, r0, dr, L, 0);
    printf("CELL %.17g %.17g %.17g %.17g boxes %ld failures %ld area %.6f search %.1fs total %.1fs\n", m0, dm, r0, dr, nbox - n0,
           nfail - f0, (aire - a0) / (4 * dm * dr), tb, tms() - t0);
    fflush(stdout);
  }
}
