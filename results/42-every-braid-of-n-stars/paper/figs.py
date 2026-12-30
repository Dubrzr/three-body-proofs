"""Figures 1 and 2 of the paper."""
import numpy as np, matplotlib; matplotlib.use('Agg'); import matplotlib.pyplot as plt
from matplotlib.collections import LineCollection
from matplotlib.patches import Circle, FancyArrowPatch, ConnectionPatch
from scipy.integrate import solve_ivp
BLEU, ROUGE, OR, GRIS = '#1240be', '#c8102e', '#f2a010', '#9a958c'
plt.rcParams.update({'font.family': 'serif', 'mathtext.fontset': 'cm', 'font.size': 11, 'pdf.fonttype': 42})
O = {'K': (.15075539080368805, .7353679743716611j), 'p': (-1.21727908241, -1.89126765318j), 'q_3': (-1.34569817578, -1.33485611601j),
     'q_4': (-.598837889997, 1.06848707127j), 'r': (-.0439939447863+.755041021031j, 0j)}
def ch(E, y):
    q, u, c = y[0]+1j*y[1], y[2]+1j*y[3], 1+np.cos(E); a = c/2; g = -(c/2)*((q+a)/abs(q+a)**3+(q-a)/abs(q-a)**3); d = c*u; return [d.real, d.imag, g.real, g.imag]
def orbite(nom, T, n=1500):
    q, u = O[nom]; s = solve_ivp(ch, (0, T), [np.real(q), np.imag(q), np.real(u), np.imag(u)], method='DOP853', rtol=1e-12, atol=1e-13, t_eval=np.linspace(0, T, n)); return s.y[0]+1j*s.y[1]
K = orbite('K', 4*np.pi)
def soleils(a, t=1.):
    a.plot([-1, 1], [0, 0], color='#d9d4c8', lw=3.2*t, solid_capstyle='round', zorder=0)
    for s in (-1, 1): a.add_patch(Circle((s, 0), .075, fc=OR, ec='#b87400', lw=.6, zorder=6))
def fleche(a, z, k, coul, t=9):
    a.add_patch(FancyArrowPatch((z[k].real, z[k].imag), (z[k+6].real, z[k+6].imag), arrowstyle='-|>', mutation_scale=t, color=coul, lw=0, shrinkA=0, shrinkB=0, zorder=5))
def danse(a, nom, T, lw=1.5):
    z = orbite(nom, T); av = z[::-1] if nom == 'r' else np.conj(z)[::-1]          # before E=0, in the order of time
    if nom == 'r':
        a.plot(z.real, z.imag, color=ROUGE, lw=lw, zorder=3); fleche(a, z, 620, ROUGE); fleche(a, z[::-1], 560, ROUGE)
    else:
        a.plot(av.real, av.imag, color='#ee8a96', lw=lw, zorder=2); a.plot(z.real, z.imag, color=ROUGE, lw=lw, zorder=3)
        for k in (500, 1000): fleche(a, av, k, '#ee8a96')
        for k in (420, 1000): fleche(a, z, k, ROUGE)
    a.plot([z[0].real], [z[0].imag], 'o', color='k', ms=3.6, zorder=7)

def figure2():
    fig, ax = plt.subplots(1, 5, figsize=(10.4, 2.12))
    for a, nom in zip(ax, O):
        soleils(a)
        if nom == 'K':
            a.plot(K.real, K.imag, color=BLEU, lw=1.5, zorder=3); [fleche(a, K, k, BLEU) for k in (190, 560, 930, 1310)]; a.plot([K[0].real], [0], 'o', color='k', ms=3.6, zorder=7)
        else: a.plot(K.real, K.imag, color=BLEU, lw=.6, alpha=.45, zorder=1); danse(a, nom, 2*np.pi, 1.35)
        a.set_aspect('equal'); a.set_xlim(-1.45, 1.45); a.set_ylim(-1.0, .98); a.axis('off'); a.set_title('$%s$' % nom, fontsize=18, pad=2)
    fig.subplots_adjust(.004, 0, .996, .84, .03, 0); fig.savefig('dances.pdf'); fig.savefig('dances.png', dpi=170)

def anneau(a, n, passages, coul, R=1., e=.17, lw=3.):
    """closed braid: time turns around the ring, the place in the row is the distance to the centre (left end = outside).
    passages: (time, k): the star of the left end dances and goes to the place k, below the others"""
    T = 1.; N = 2400; t = np.linspace(0, T, N+1); place = list(range(n)); Y = [np.zeros(N+1) for _ in range(n)]; under = []
    ys = [np.full(N+1, float(i)) for i in range(n)]; larg = .24; ordre = list(range(n))
    cur = np.array([float(i) for i in range(n)]); res = np.tile(cur[:, None], (1, N+1))
    for t0, k in passages:
        s = np.clip((t-t0)/larg+.5, 0, 1); s = s*s*s*(10-15*s+6*s*s); i0 = ordre[0]; new = ordre[1:k+1]+[i0]+ordre[k+1:]
        for i in range(n): d = new.index(i)-ordre.index(i); res[i] += d*s
        under.append((t0, i0)); ordre = new
    rad = R+e*((n-1)/2-res); ang = np.pi/2-2*np.pi*t; X = rad*np.cos(ang); Z = rad*np.sin(ang)
    for i in range(n): a.plot(X[i], Z[i], color=coul[i], lw=lw, solid_capstyle='butt', zorder=2)
    for t0, i0 in under:                                                        # the others pass over the star that has danced
        m = abs(t-t0) < larg*.17
        for i in range(n):
            if i != i0 and abs(res[i][abs(t-t0) < larg*.5][-1]-res[i][abs(t-t0) < larg*.5][0]) > .5:
                a.plot(X[i][m], Z[i][m], color='w', lw=lw*2.5, solid_capstyle='butt', zorder=3); a.plot(X[i][abs(t-t0) < larg*.2], Z[i][abs(t-t0) < larg*.2], color=coul[i], lw=lw, solid_capstyle='butt', zorder=4)
    return ordre

def figure1():
    fig = plt.figure(figsize=(9.6, 3.15)); a = fig.add_axes([0, 0, .50, 1]); b = fig.add_axes([.49, .02, .20, .96]); c = fig.add_axes([.695, .015, .305, .97])
    soleils(a, 1.3); a.plot(K.real, K.imag, color=BLEU, lw=2.1, zorder=3); [fleche(a, K, k, BLEU, 13) for k in (190, 560, 930, 1310)]
    z = orbite('p', 2*np.pi); av = np.conj(z)[::-1]; a.plot(av.real, av.imag, color=ROUGE, lw=.95, zorder=2); a.plot(z.real, z.imag, color=ROUGE, lw=.95, zorder=2); fleche(a, z, 420, ROUGE, 9); fleche(a, av, 1080, ROUGE, 9)
    k0 = K[0]; a.plot([k0.real], [0], 'o', color=BLEU, ms=5.2, zorder=8); a.set_aspect('equal'); a.set_xlim(-1.5, 1.42); a.set_ylim(-.98, .98); a.axis('off')
    for s in (-1, 1): a.add_patch(FancyArrowPatch((s*.9, 0), (s*.68, 0), arrowstyle='-|>', mutation_scale=11, color='#b87400', lw=1.4, zorder=6))
    a.text(.82, .80, '$K$', color=BLEU, fontsize=20); a.text(-1.49, .62, 'a dance', color=ROUGE, fontsize=14, ha='left'); a.text(1.0, -.27, 'sun', color='#9a6200', fontsize=14, ha='center')
    # the row, seen from near
    b.set_aspect('equal'); b.set_xlim(-1.12, 1.12); b.set_ylim(-1.7, 1.7); b.axis('off'); b.add_patch(Circle((0, 0), 1.03, fc='w', ec=GRIS, lw=1.))
    P = [(-.62, .11), (-.2, .035), (.22, -.04), (.62, -.11)]
    for i, (x, y) in enumerate(P): b.plot([x], [y], 'o', color=ROUGE if i == 0 else BLEU, ms=6.6, zorder=5)
    b.add_patch(FancyArrowPatch((-.70, .13), (-1.08, .20), arrowstyle='-|>', mutation_scale=11, color=ROUGE, lw=1.3)); b.add_patch(FancyArrowPatch((-1.08, -.24), (.40, -.15), connectionstyle='arc3,rad=.36', arrowstyle='-|>', mutation_scale=11, color=ROUGE, lw=1.3, ls=(0, (4, 2))))
    b.text(0, 1.17, 'the stars wait', ha='center', fontsize=14); b.text(0, -1.42, 'in a row', ha='center', fontsize=14)
    for y, yy in ((.09, .55), (-.09, -.55)): fig.add_artist(ConnectionPatch((k0.real+.03, y*.35), (-.86, yy), 'data', 'data', axesA=a, axesB=b, color=GRIS, lw=.7, zorder=0))
    # three dances: a trefoil
    c.set_aspect('equal'); c.axis('off'); c.set_xlim(-1.36, 1.36); c.set_ylim(-1.36, 1.36)
    o = anneau(c, 2, [(1/6, 1), (1/2, 1), (5/6, 1)], [BLEU, ROUGE], e=.36, lw=4.2)
    for t0 in (1/6-.085, 1/2-.085, 5/6-.085): pass
    c.add_patch(FancyArrowPatch((0-.36, .37), (.40, .33), connectionstyle='arc3,rad=-.35', arrowstyle='-|>', mutation_scale=11, color=GRIS, lw=1.1)); c.text(0, .13, 'time', ha='center', color='#6f6a61', fontsize=14); c.text(0, -.25, 'three dances:\na trefoil', ha='center', va='center', fontsize=14)
    fig.savefig('idea.pdf'); fig.savefig('idea.png', dpi=200)
if __name__ == '__main__': figure1(); figure2()
