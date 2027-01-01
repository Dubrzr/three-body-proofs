// The system of field.h, node by node, for the polynomial integrator
#pragma once
#include "flow.h"
#include "field.h"
static const int NE = 9;
enum { P_M, P_RM, P_HM, P_HM3, P_HP2, P_HP3, P_M3, P_MM, P_MM3, NPAR }; // m, rho m (=m3), m/2, m3/2, (1+m)/2, (1+m3)/2, m3, m^2, m m3
struct Flot9 : Flot {
  Flot9() {
    nd.reserve(230);
    pa.resize(NPAR + 2);
    ne = 9;
    for (int i = 0; i < 9; i++) et();
    const int u1 = 0, u2 = 1, z1 = 2, z2 = 3, a1 = 4, a2 = 5, b1 = 6, b2 = 7, E = 8;
    typedef vector<std::pair<double, int>> L;
    int U1 = mul(u1, u1), U2 = mul(u2, u2), Z1 = mul(z1, z1), Z2 = mul(z2, z2);
    int r2 = lin(0, L{{1, U1}, {1, U2}}), r3 = lin(0, L{{1, Z1}, {1, Z2}});
    int X1 = lin(0, L{{1, U1}, {-1, U2}}), X2 = mul(u1, u2, 2), Y1 = lin(0, L{{1, Z1}, {-1, Z2}}), Y2 = mul(z1, z2, 2);
    int x1 = lin(0, L{{1, X1}, {-1, Y1}}), x2 = lin(0, L{{1, X2}, {-1, Y2}});
    int iq = inv(lin(0, L{{1, mul(x1, x1)}, {1, mul(x2, x2)}}));
    int i1 = rac(iq), i3 = mul(i1, iq);
    int ua = mul(u1, a1), ub = mul(u2, a2), zc = mul(z1, b1), zd = mul(z2, b2);
    int p1 = lin(0, L{{1, ua}, {-1, ub}}), p2 = lin(0, L{{1, mul(u1, a2)}, {1, mul(u2, a1)}}), s1 = lin(0, L{{1, zc}, {-1, zd}}),
        s2 = lin(0, L{{1, mul(z1, b2)}, {1, mul(z2, b1)}});
    int D = lin(0, L{{1, mul(p1, s1)}, {1, mul(p2, s2)}});
    int mD = pli({{P_M, D}});
    int B = lin(0, L{{1, mul(r2, E)}, {1, mD}});
    int mi = pli({{P_M, i1}});
    int q0 = mul(r3, lin(0, L{{1, mi}, {-1, E}}));
    int A = pli({{NPAR, mD}, {NPAR, q0}}); // NPAR : rho
    auto cbar = [&](int a, int b, int c, int d, int &x, int &y) {
      x = lin(0, L{{1, mul(a, c)}, {1, mul(b, d)}});
      y = lin(0, L{{1, mul(a, d)}, {-1, mul(b, c)}});
    };
    int h1, h2, k1, k2, c1, c2, d1, d2, e1, e2, g1, g2;
    cbar(u1, u2, s1, s2, h1, h2);
    cbar(z1, z2, p1, p2, k1, k2);
    cbar(a1, a2, s1, s2, c1, c2);
    cbar(u1, u2, x1, x2, d1, d2);
    cbar(b1, b2, p1, p2, e1, e2);
    cbar(z1, z2, x1, x2, g1, g2);
    int fu1 = pli({{P_HP2, mul(r3, a1)}, {P_HM3, h1}}), fu2 = pli({{P_HP2, mul(r3, a2)}, {P_HM3, h2}}),
        fz1 = pli({{P_HP3, mul(r2, b1)}, {P_HM, k1}}), fz2 = pli({{P_HP3, mul(r2, b2)}, {P_HM, k2}});
    int r2i = mul(r2, i3), K = mul(r3, r2i);
    int fa1 = lin(0, L{{1, mul(A, u1)}, {-1, pli({{P_HM3, c1}, {P_M3, mul(K, d1)}})}}),
        fa2 = lin(0, L{{1, mul(A, u2)}, {-1, pli({{P_HM3, c2}, {P_M3, mul(K, d2)}})}});
    int fb1 = lin(0, L{{1, mul(B, z1)}, {-1, pli({{P_HM, e1}})}, {1, pli({{P_M, mul(K, g1)}})}}),
        fb2 = lin(0, L{{1, mul(B, z2)}, {-1, pli({{P_HM, e2}})}, {1, pli({{P_M, mul(K, g2)}})}});
    int C23 = lin(0, L{{1, mul(X1, s1)}, {1, mul(X2, s2)}}), C32 = lin(0, L{{1, mul(Y1, p1)}, {1, mul(Y2, p2)}});
    int hg = pli({{P_HP2, mul(r3, lin(0, L{{1, ua}, {1, ub}}))},
                  {P_HM3, C23},
                  {P_HP3, mul(r2, lin(0, L{{1, zc}, {1, zd}}))},
                  {P_HM, C32}}); // hg = g/2
    int G2 = mul(r3, lin(0, L{{1, mul(lin(0, L{{1, mul(a1, a1)}, {-1, mul(a2, a2)}}), s1)}, {1, mul(mul(a1, a2, 2), s2)}})),
        G3 = mul(r2, lin(0, L{{1, mul(lin(0, L{{1, mul(b1, b1)}, {-1, mul(b2, b2)}}), p1)}, {1, mul(mul(b1, b2, 2), p2)}}));
    int sx = lin(0, L{{1, mul(s1, x1)}, {1, mul(s2, x2)}}), px = lin(0, L{{1, mul(p1, x1)}, {1, mul(p2, x2)}});
    int t0 = lin(0, L{{1, C32}, {-1, mul(C32, B)}, {-1, C23}, {1, mul(C23, A)}, {1, mul(r2i, sx)}});
    int t1 = pli({{P_HP2, G2}, {P_M3, mul(K, sx)}, {P_M, mul(K, px)}}), t2 = pli({{P_HP3, G3}});
    int t3 = lin(0, L{{1, t0}, {1, t1}, {-1, t2}});
    int fE = lin(0, L{{1, pli({{P_M, t3}})}, {2, mul(hg, E)}});
    int fu[4] = {fu1, fu2, fz1, fz2};
    f.clear();
    for (int i = 0; i < 4; i++) f.push_back(lin(0, L{{1, fu[i]}, {-1, mul(hg, i)}}));
    f.push_back(fa1);
    f.push_back(fa2);
    f.push_back(fb1);
    f.push_back(fb2);
    f.push_back(fE);
  }
};
