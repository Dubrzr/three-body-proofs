// Lemma 7 of the paper. First passage through phi = 0 between the two walls: the level is larger there than the potential at phi = pi/3.
// Lower bound step by step (y decreases from ya = min(.45/kappa, 1) to 0), for all the masses.
#define NOMAIN
#include "walls.cpp"
static double Ylo(double x) { return x; }
int main(int ac, char **av) {
  fesetround(FE_UPWARD);
  if (ac > 1) CN = atof(av[1]);
  const double PA = getenv("PAV") ? atof(getenv("PAV")) : .45;
  auto cns = [](double e) { return 0 * e + (getenv("CNV") ? atof(getenv("CNV")) : .9); }; /* level which is guaranteed at the time S */
  double emin = 1e9;
  (void)emin;
  const int NK = 120, NR = 12, NY = 80, NX = 30;
  bool carte_ = false;
  double pire = 1e9;
  double pk = 0, pr = 0;
  int mal = 0;
  double kmin = 9;
  for (int i = 0; i < NK; i++)
    for (int j = 0; j < NR; j++) {
      Iv k(.4544 * i / NK, .4544 * (i + 1) / NK), ro(double(j) / NR, double(j + 1) / NR);
      if (k.l * k.l * k.l * (1 - 1e-12) > .046875 * (1 + ro.h)) continue;
      const double CN = cns(k.h * k.h * k.h);
      Iv mu = inv(1. + ro), k2 = car(k), k3 = k2 * k, m = k3 * mu, m3 = ro * m, M = 1. + m + m3, m12 = 1. + m, c = m * inv(m12),
         kM = ro * car(m12) * inv(M), W0 = 1. + ro * m12, XL = W0 * sqrt(W0);
      auto pot = [&](const Iv &x, const Iv &y, Iv &KK, Iv &p) -> Iv { // (u - uL)/kappa^2 at the point (kappa x, kappa y)
        p = k * x;
        Iv phi = k * y;
        Iv ep = mono(p, 0), co = deco(phi, 0), si = deco(phi, 1), sh = deco(.5 * phi, 1);
        Iv dr = ep * co, di = ep * phi * si;
        Iv er = x * mono(p, 1) - ep * (.5 * k * car(y) * car(sh)), ei = ep * y * si;
        Iv r2 = car(er) + car(ei);
        r2.l = std::fmax(r2.l, 0.);
        Iv ir = r2.l > 0 ? inv(sqrt(r2)) : Iv(-((-1.) / std::sqrt(r2.h)), 1e6);
        Iv t2 = 2. * p;
        Iv b1 = -(x * mono(-p, 1)) + k * mu * ir - k2 * mu, a1 = 2. * x * mono(t2, 1) + k2 * mu * (k2 * r2 - Iv(1.)),
           s = car(x) * (4. * mono(t2, 2) + 2. * mono(-p, 2)) + k * mu * (k2 * r2 - Iv(3.)) + 2. * mu * ir;
        KK = 1. + kM * (car(dr - c) + car(di));
        Iv XA = sqrt(W0 + ro * k * a1) * (W0 + ro * k * b1);
        return (car(W0) * s + W0 * ro * b1 * (2. * a1 + b1) + car(ro) * k * a1 * car(b1)) * inv(XA + XL);
      };
      // target: upper bound of the potential at phi = pi/3 between the walls (theta+ <= 1.5 eps/(phi^2) , -theta- bounded with intervals)
      double cible_ = -1e9;
      {
        Iv f(1.0471975511965974, 1.0471975511965979);
        Iv e(std::fmax(k3.l, 0.), k3.h);
        Iv kk = k2;
        Iv tp = Iv(TC) * inv(car(f) + Iv(TH) * kk);
        Iv q = e * f;
        q.l = std::fmax(q.l, 0.);
        Iv tm = (Iv(TB) * f - Iv(TA) * sqrt(sqrt(q))) * Iv(TK) * inv(Iv(TK) * e + f * car(f)) + Iv(TP) * car(f);
        const int NP = 16;
        for (int q_ = 0; q_ < NP; q_++) {
          Iv P(-tm.h + (tp.h + tm.h) * q_ / NP,
               -tm.h + (tp.h + tm.h) * (q_ + 1) /
                           NP); // p = eps P, x = p/kappa = kappa^2 P ; phi = pi/3 fixed: formulas which are regular in eps
          Iv p = e * P, ep = mono(p, 0), co = deco(f, 0);
          Iv r2 = car(ep - Iv(1.)) + 2. * ep * (1. - co);
          Iv ir = inv(sqrt(r2));
          Iv t2 = 2. * p;
          Iv a_ = 2. * P * mono(t2, 1) + mu * (r2 - Iv(1.)), b_ = -(P * mono(-p, 1)) + mu * (ir - Iv(1.));
          Iv Q = 4. * mono(t2, 2) + 2. * mono(-p, 2);
          Iv X_ = sqrt(W0 + ro * e * a_) * (W0 + ro * e * b_);
          Iv n = (car(W0) * (e * car(P) * Q + mu * (r2 - Iv(3.) + 2. * ir)) + W0 * ro * e * b_ * (2. * a_ + b_) +
                  car(ro) * car(e) * a_ * car(b_)) *
                 inv(X_ + XL);
          cible_ = std::fmax(cible_, (n * Iv(k.h)).h);
          cible_ = std::fmax(cible_, (n * Iv(k.l)).h);
        }
      }
      Iv uE(cible_);
      double ya = std::fmin(1., -((-PA) / k.h) * (1 - 1e-14));
      double u = -(CN * k.h);
      double cible = uE.h; // u: lower bound of (level - uL)/kappa^2
      for (int n = 0; n < NY; n++) {
        double y1 = ya * (NY - n) / NY, y0 = ya * (NY - n - 1) / NY;
        Iv y(y0, y1);
        double umin = 1e9, gmin = 1e9;
        Iv ym(std::fmax(y0, 1e-9), y1);
        double xh = (Iv(TC) * inv(Iv(y0) * Iv(y0) + Iv(TH))).h; // theta+ is decreasing
        double xl;
        {
          double b = 1e9;
          for (int q = 0; q < 4; q++) {
            Iv yy(y0 + (y1 - y0) * q / 4, y0 + (y1 - y0) * (q + 1) / 4);
            yy.l = std::fmax(yy.l, 0.);
            Iv r4 = sqrt(sqrt(yy));
            Iv t = (Iv(TA) * r4 - Iv(TB) * yy) * inv(1. + yy * car(yy) / Iv(TK)) - Iv(TP) * car(k2) * car(yy);
            b = std::fmin(b, t.l);
          }
          xl = b;
        }
        for (int q = 0; q < NX; q++) {
          Iv x(xl + (xh - xl) * q / NX, xl + (xh - xl) * (q + 1) / NX), KK, p;
          Iv v = pot(x, y, KK, p);
          umin = std::fmin(umin, v.l);
          Iv Xl = XL + ro * k2 * Iv(-(CN * k.h));
          Iv g = mono(p, 0) * m12 * sqrt(Xl) * inv(sqrt(M) * KK);
          gmin = std::fmin(gmin, g.l);
        }
        double dy = -((-y1) + y0); // rounding downwards
        double t = u;
        if (umin > u) {
          double e = .999 * dy * gmin * std::sqrt(umin - u);
          for (int it = 0; it < 60; it++) {
            double w = u + e;
            if (umin > w) {
              double s = sqrtlo(-((-umin) + w));
              double gain = -((-dy) * gmin * s);
              double nu = -((-u) + (-gain));
              if (nu >= w) {
                t = w;
                break;
              }
            }
            e *= .97;
          }
        }
        u = t;
      }
      double mg = -((-u) + cible);
      double rel = mg;
      if (carte_) {
        if (!(mg > 0) && k.l < kmin) kmin = k.l;
      }
      if (!(mg > 0)) {
        mal++;
        if (mal < 8 && !carte_) printf("FAIL k [%.3f,%.3f] ro [%.2f,%.2f] level %.4g target %.4g\n", k.l, k.h, ro.l, ro.h, u, cible);
      }
      if (rel < pire) {
        pire = rel;
        pk = k.h;
        pr = ro.h;
      }
      if (i % 40 == 39 && j % 11 == 0 && !carte_)
        printf("k %.3f ro %.2f : level at phi=0 >= %.4f, potential at pi/3 <= %.4f\n", k.h, ro.h, u, cible);
    }
  if (carte_) {
    printf("CN %.2f PA %.2f : good up to kappa %.3f eps %.4f (rho=0 : m %.4f, rho=1 : m %.4f)\n", CN, PA, kmin, kmin * kmin * kmin,
           kmin * kmin * kmin, kmin * kmin * kmin / 2);
    return 0;
  }
  printf("failures %d ; smallest margin (level - target)/kappa^2 : %.4g (kappa %.3f rho %.2f)\n", mal, pire, pk, pr);
}
