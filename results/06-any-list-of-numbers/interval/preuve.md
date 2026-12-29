# Trois corps, masses égales, moment cinétique nul : une infinité de chorégraphies, et un mouvement pour chaque suite d'entiers

Démonstration assistée par ordinateur. Le texte est complet ; les seuls points confiés à la machine sont listés dans la partie 3.
Rien ici n'est passé par Coq.

## 1. Les énoncés

Trois corps ponctuels de masse 1 dans le plan, constante de gravitation 1, loi de Newton. Le centre de masse est fixe à l'origine,
le moment cinétique est nul et l'énergie vaut -1 (un changement d'échelle ramène à ce cas toute énergie négative).
Un **alignement** est un instant où les trois corps sont sur une même droite ; on le note par le numéro du corps du milieu.

On pose

    w = 1231321321323123                       (16 lettres)
    v = w w w 1231321312312                    (61 lettres, la dernière est 2)
    H = v suivi de (1 et 3 échangés dans v lu à l'envers, sans sa dernière lettre) suivi de 1      (122 lettres)
    X(n) = w^n H                               (122 + 16 n lettres)
    s : 1 -> 2, 2 -> 3, 3 -> 1
    W(n) = X(n) s(X(n)) s(s(X(n)))             (3 (122 + 16 n) lettres)

**Théorème A.** Pour tout entier n >= 0, il existe une solution sans collision, définie pour tout temps et périodique, de période T, telle que

    q1(t + T/3) = q3(t),   q3(t + T/3) = q2(t),   q2(t + T/3) = q1(t)   pour tout t,

et dont les alignements, sur une période, sont exactement ceux du mot circulaire W(n).
Les trois corps parcourent donc la même courbe fermée, à un tiers de période d'écart : c'est une *chorégraphie*.

**Conséquence.** Les mots W(n) n'ont pas deux lettres voisines égales, aucun n'est la répétition d'un mot plus court, et leurs longueurs sont
toutes différentes. Ils désignent donc une infinité de classes d'homotopie libre, toutes différentes et primitives, de l'espace des triangles
sans collision. À masses égales et moment nul, une infinité de familles sont réalisées, et même par des chorégraphies.

**Théorème B.** Soit (n_j), j dans Z, une suite quelconque d'entiers >= 0. Il existe une solution sans collision, définie pour tout temps, dont la suite
des alignements est ... X(n_-1) s(X(n_0)) s(s(X(n_1))) X(n_2) ..., s étant appliqué une fois de plus à chaque bloc.
Si la suite (n_j) est périodique, on peut choisir une solution périodique à une rotation près.

En mots : entre deux « figures », les trois corps font 6 + n_j tours d'un même manège (le mot w), et l'on peut imposer n'importe quelle suite n_j,
par exemple les décimales de pi.

## 2. Un alignement en quatre nombres

Soit un alignement où le corps k est strictement entre les corps i < j. Notons r_i = |q_i - q_k|, r_j = |q_j - q_k|, e_i et e_j = -e_i les directions de k vers i
et vers j, p les vitesses, A_i = p_i.e_i et A_j = p_j.e_j. La quantité de mouvement est nulle, donc p_k = -p_i - p_j. En travers de la droite, quantité de mouvement
et moment nuls donnent des composantes proportionnelles à (r_j, r_i, -(r_i + r_j)) pour (i, j, k). Le facteur c vérifie, d'après l'énergie,

    c² (r_i² + r_j² + (r_i + r_j)²) = 2 (1/r_i + 1/r_j + 1/(r_i + r_j) - 1) - A_i² - A_j² - (A_i - A_j)²,

et une réflexion par rapport à la droite change son signe. Si c n'est pas nul, l'état est donc déterminé, **à une isométrie du plan près**, par (k, r_i, r_j, A_i, A_j).
On utilise les coordonnées

    u = (a_i, a_j, b_i, b_j),   a_i = ± racine(r_i),  a_j = ± racine(r_j),  b_i = 2 a_i A_i,  b_j = 2 a_j A_j.

(a_i, b_i) et (-a_i, -b_i) désignent le même état ; le signe est fixé une fois pour toutes dans chaque boîte. Le flot commute aux isométries,
aux renumérotations des corps et (temps inversé) au renversement des vitesses. Dans la suite, « état » veut dire état à une isométrie près.

## 3. Ce que la machine certifie

Une **boîte** N est un ensemble d'états alignés, avec le même corps k au milieu :

    N = { c + W (x1, x2, y1, y2) : |x1| <= t1, |x2| <= t2, |y1| <= t3, |y2| <= t4 }

(c centre, W matrice, t tailles). Les x sont les directions étirées, les y les directions contractées.
Le fichier boites.txt donne deux chaînes de boîtes, avec leurs centres et leurs matrices, en binaire exact :

* chaîne P : B = P0, P1, ..., P8 = A ;
* chaîne Q : Q0, Q1, ..., Q61 = K, où Q0 (« la porte ») est la partie |x1 - xq1| <= a1, |x2 - xq2| <= a2 de la boîte B.

B a pour tailles (r1, r2, r1, r2). Les autres tailles sont calculées et imprimées par le programme. Pour chacun des 8 + 61 = 69 couples (N, M) de boîtes successives,
le programme démontre, par arithmétique d'intervalles :

* **(V)** tout état de N vérifie c² > 0 ; la solution qui en part atteint un nouvel alignement sans collision ; c'est le corps annoncé pour M qui est alors au milieu,
  l'alignement est franchi transversalement, et il n'y en a pas d'autre entre les deux. L'application F : N -> états alignés ainsi définie est donc continue ;
* **(R)** en notant F1, F2 (étirées), F3, F4 (contractées) les coordonnées de l'image lues dans le repère (centre, matrice) de M, et t' les tailles de M,
  il y a 0 < d1, d2 < 1 et des signes s1, s2 tels que, pour tout (x, y) dans N,
  1. si |x1| >= d1 t1, alors s1 sgn(x1) F1 > t1' ;
  2. si |x1| <= d1 t1 et |x2| >= d2 t2, alors s2 sgn(x2) F2 > t2' ;
  3. si |x1| <= d1 t1 et |x2| <= d2 t2, alors |F3| < t3' et |F4| < t4'.
  Pour la porte, x1 et x2 sont comptés à partir de xq1 et xq2, et (t1, t2) = (a1, a2) ;
* **(T)** en A et en K, les tailles trouvées vérifient t1 > t3 et t2 > t4 ; et |xq1| + a1 < r1, |xq2| + a2 < r2 ;
* **(S)** les boîtes B, A et K sont symétriques, au sens exact de la partie 5, avec le corps 3 au milieu en B et en A, et le corps 2 au milieu en K.

Deux programmes le font. Ils partagent ce fichier et la forme des inégalités finales, mais ni les équations, ni l'intégrateur, ni l'arithmétique d'intervalles :

* preuve1.cpp, avec la bibliothèque CAPD, sur les équations réduites et régularisées (alpha.h) ;
* preuve2.cpp, sans bibliothèque, sur les équations de Newton telles quelles, en coordonnées cartésiennes.

Ils écrivent F(c + W x) = F(c) + F'(c) W x + reste, bornent F(c), F'(c) et les dérivées secondes sur toute la boîte, et en déduisent (R).

## 4. Le lemme de la chaîne

**Lemme 1.** Soit F : N -> R^4 continue vérifiant (R). Soit h_d(x) = max(-d, min(d, x)). Pour (x, y) dans N et (x', y') dans R^4, posons

    G1 = s1 (F1(x1, x2, y) - x1')
    G2 = s2 (F2(h1(x1), x2, y) - x2')
    G3 = y1' - F3(h1(x1), h2(x2), y)
    G4 = y2' - F4(h1(x1), h2(x2), y)          (h1 = troncature à ± d1 t1, h2 à ± d2 t2).

Supposons |x1'| <= t1' et |x2'| <= t2'. Alors G1 a le signe de x1 si |x1| = t1 ; G2 a le signe de x2 si |x2| = t2 ;
G3 a le signe de y1' si |y1'| >= t3' ; G4 a le signe de y2' si |y2'| >= t4'. Et si G1 = G2 = G3 = G4 = 0, alors F(x, y) = (x', y').

*Preuve.* Les signes viennent de (R1), (R2), (R3). Si G1 = 0, alors |F1(x1, x2, y)| = |x1'| <= t1', donc |x1| < d1 t1 par (R1), et h1(x1) = x1.
Alors G2 = 0 donne |F2(x1, x2, y)| <= t2', donc |x2| < d2 t2 par (R2), et h2(x2) = x2. Les quatre égalités disent F(x, y) = (x', y'). ∎

On dira que cette égalité **use** les variables x1, x2 du départ et y1, y2 de l'arrivée.

**Lemme 2 (Poincaré-Miranda).** Une application continue G d'un pavé de R^m dans R^m, dont chaque composante G_i est >= 0 sur la face supérieure de la i-ème variable
et <= 0 sur sa face inférieure (ou l'inverse), s'annule dans le pavé.

## 5. Parcourir une chaîne à l'envers

Notons R_ij l'opération « renverser les vitesses et échanger les noms des corps i et j ». Elle transforme une solution en une solution parcourue à l'envers :
si F(e) = e' (alignement suivant), alors l'alignement qui suit R_ij e' est R_ij e. Pour un état aligné avec k au milieu et i, j aux bouts, R_ij s'écrit

    (a_i, a_j, b_i, b_j) -> (s a_j, s a_i, -s b_j, -s b_i),       s = signe de a_i a_j.

Une boîte M est **symétrique** si cette application linéaire fixe son centre et échange la première direction étirée avec la première contractée, la seconde avec la seconde.
Alors : *si e a pour coordonnées (x, y) dans M, R_ij e a pour coordonnées (y, x)*. Les programmes vérifient l'égalité exacte pour B et A (corps 3 au milieu : R_12) et pour K (corps 2 au milieu : R_13).
Dans les trois cas, les tailles de x et de y peuvent être prises égales : (r1, r2) en B, par construction ; (t1, t2) de A et de K, grâce à (T) :
dans le lemme 1, x' doit rester dans les tailles étirées t1', t2' et y' doit pouvoir dépasser t3', t4', ce qui permet de laisser varier x' et y' dans le même pavé |.|<= (t1', t2').

Un maillon peut donc servir dans les deux sens :

* **à l'endroit**, entre un état e de N et l'état suivant e' de M : F(coordonnées de e) = coordonnées de e'. Il use les x de e et les y de e' ;
* **à l'envers**, entre un état e' et l'état suivant e, avec R e' dans M et R e dans N : F(coordonnées de R e) = coordonnées de R e'. Il use les x de R e et les y de R e'.

Dans une suite de maillons à l'endroit, chaque état intermédiaire e a ses y usés par le maillon précédent et ses x par le suivant. Dans une suite de maillons à l'envers, c'est l'inverse, pour les coordonnées de R e : ses x sont usés par le maillon précédent, ses y par le suivant.
En un point où l'on change de sens (B, A ou K), la boîte est symétrique : les coordonnées de R e sont (y, x) si celles de e sont (x, y).
En A et en K, on arrive à l'endroit (les y sont usés) et l'on repart à l'envers (les y de R e, donc les x de e). En B, on arrive à l'envers (les x de R e, donc les y de e) et l'on repart à l'endroit (les x).
**Dans tous les cas, chaque variable est usée exactement une fois.**

## 6. Démonstration du théorème A

Soit n >= 0. On considère la suite de L = 8 n + 61 maillons : n demi-tours de manège, alternativement à l'endroit (B vers A, chaîne P) et à l'envers (A vers B, R_12), le dernier arrivant en B ; puis la sortie (chaîne Q, à l'endroit) de B vers K.
Le premier état e_0 est donc en B si n est pair, en A si n est impair ; le dernier, e_L, est en K.
Les inconnues sont les coordonnées des L + 1 états, chacun dans sa boîte (en B juste avant la sortie, x est dans la porte et y dans la boîte entière), avec deux restrictions :

    e_0 a pour coordonnées (z, z),   e_L a pour coordonnées (z', z').

(Si n = 0, z est dans la porte, ce qui est permis puisque la porte est dans la boîte B, dont les tailles en x et en y sont égales.)
Il y a 2 + 4 (L - 1) + 2 = 4 L inconnues et 4 L équations G = 0. Le premier maillon use z (comme x de e_0 s'il est à l'endroit, comme y de R_12 e_0, c'est la même chose, s'il est à l'envers), le dernier use z' (les y de e_L), et chaque variable intermédiaire est usée une fois.
Quand z' varie, les deux premières équations du dernier maillon gardent les bons signes, puisque z' reste dans les tailles étirées de K. Si n est impair, il en va de même de z en A pour le premier maillon. Le lemme 2 donne un zéro, et le lemme 1 une vraie solution : e_0, e_1, ..., e_L sont des alignements successifs d'une même solution q, sans collision, sans autre alignement entre eux.

**Symétries dans le plan.** Prenons t = 0 en e_0. Les coordonnées (z, z) disent R_12 e_0 = e_0, avec le corps 3 au milieu : r_1 = r_2, et b_1/a_1 = -b_2/a_2, soit A_1 = -A_2, c'est-à-dire
p_1.e_1 = p_2.e_1. Les composantes en travers de p_1 et p_2 sont égales puisque r_1 = r_2. Donc p_1 = p_2 = -p_3/2, q_1 = -q_2, q_3 = 0. Cet état, exactement (et pas seulement à une isométrie près), est inchangé quand on renverse le temps, qu'on change q en -q et qu'on échange 1 et 2. Par unicité,

    q1(-t) = -q2(t),   q2(-t) = -q1(t),   q3(-t) = -q3(t).

De même, en t = t_L (état e_L, corps 2 au milieu, R_13 e_L = e_L) :

    q1(t_L - t) = -q3(t_L + t),   q3(t_L - t) = -q1(t_L + t),   q2(t_L - t) = -q2(t_L + t).

En composant les deux, avec D = 2 t_L : q1(t + D) = -q3(-t) = q3(t), q3(t + D) = -q1(-t) = q2(t), q2(t + D) = -q2(-t) = q1(t).
Donc q(t + 3 D) = q(t) : la solution se prolonge à tous les temps, sans collision, avec la période T = 3 D, et chaque corps parcourt la courbe des deux autres. ∎ (pour l'existence)

**Les alignements.** Le long de P, les lettres sont 12313213, c'est-à-dire la première moitié de w. À l'envers, avec 1 et 2 échangés, on lit la seconde moitié, 21323123. Un tour complet B, A, B donne w. La sortie donne v.
Après K, la symétrie donne les mêmes lettres à l'envers, 1 et 3 échangés. Or un tour lu à l'envers, avec 1 et 2 échangés, redonne w ; avec 1 et 3 échangés, il donne donc s(w), car s est l'échange de 1 et 2 suivi de celui de 1 et 3.
Entre deux milieux de blocs, on lit ainsi n demi-tours, H, puis n demi-tours renumérotés par s. T/3 plus tard, le même bloc revient, renuméroté par s (q1(t + T/3) = q3(t) : si 3 est au milieu à l'instant t, 1 y est à l'instant t + T/3).
Les demi-tours de part et d'autre d'un milieu se rejoignent en n tours complets : bout à bout, les trois blocs forment W(n), à une rotation près. Le programme mots.py refait ces manipulations de lettres pour n = 0 à 59.

**Les mots.** (a) Longueurs : 3 (122 + 16 n), toutes différentes. (b) Pas de lettres voisines égales : c'est un fait local, vérifié sur les mots w w, w H et H s(w), H s(H).
(c) Le motif M = 12312312313 apparaît exactement une fois dans le mot circulaire W(n). En effet, pour n >= 1, une fenêtre de 11 lettres de W(n) est contenue dans une suite de w répétés (renumérotée), où M n'apparaît jamais, ou bien elle touche un H, et la liste de ces dernières fenêtres ne dépend pas de n >= 1. On compte pour n = 0 et n = 1 : une fois.
Si W(n) était la répétition d'un mot plus court, tout motif y apparaîtrait un nombre de fois multiple du nombre de répétitions. Donc W(n) n'est pas une répétition.
Enfin, une courbe fermée dans l'espace des triangles sans collision, à une rotation près, se lit sur sa suite d'alignements : deux courbes librement homotopes ont, une fois les doublons voisins supprimés deux par deux, la même suite circulaire (Montgomery).
C'est le seul sens utilisé ici. (La réciproque demande de ne tourner la suite que d'un nombre pair de lettres : 12 et 21 désignent deux lacets opposés.) Les mots W(n) n'ont aucun doublon à supprimer, et leurs longueurs diffèrent : les classes sont différentes.
La classe d'une courbe parcourue k fois a pour suite réduite k fois celle de la courbe. Comme W(n) n'est pas une répétition, sa classe n'est la puissance d'aucune autre. ∎

## 7. Démonstration du théorème B

**Changement de noms en K.** Une « figure » consiste à sortir (chaîne Q à l'endroit), passer en K, et revenir en B (chaîne Q à l'envers, avec R_13). Si e est l'état d'arrivée, R_13 e est dans la boîte B, donc aussi R_12 R_13 e, puisque B est symétrique.
Or R_12 R_13 est une simple renumérotation circulaire des corps. Après une figure, on repart donc de la boîte B, avec des noms permutés en cercle. Les symétries du système permettent d'enchaîner figure après figure.

**Suites finies.** Donnons-nous n_-N, ..., n_N. On enchaîne : K, retour en B, n_-N tours complets, sortie jusqu'à K, retour, n_-N+1 tours, etc., jusqu'au dernier K. Aux deux bouts, on fixe à 0 les deux coordonnées qui ne sont pas usées. Le compte des variables est encore exact, et le lemme 2 donne une solution qui passe par toutes les boîtes prescrites.

**Suites infinies.** Considérons les suites finies d'états, un dans chaque boîte prescrite par n_-N, ..., n_(N-1), dont deux états successifs sont toujours reliés par le vol prescrit. Les boîtes sont fermées et bornées, et les vols continus : ces suites forment un ensemble compact. Il n'est pas vide, on vient de le voir.
Soit S_N sa projection sur l'état central, celui qui est en K entre les blocs -1 et 0. S_N est donc compact et non vide, et les S_N sont emboîtés : leur intersection contient un état e.
La solution qui en part réalise toute la suite. Elle est définie pour tout temps, car il n'y a que 69 vols possibles, chacun de durée minorée par un nombre > 0.

**Suites périodiques.** Si n_(j+m) = n_j, avec m minimal, on ferme la chaîne après 3 m blocs : les noms des corps sont alors revenus, et l'on impose que l'état final soit l'état initial. Le compte des variables reste exact. La solution obtenue repasse par le même état, à une isométrie près.
Cette isométrie est une rotation : le triangle change d'orientation à chaque alignement, et les alignements d'un tour de chaîne sont en nombre pair. ∎

**Combien de familles ?** H commence par www et finit par s(w) s(w) s(w). Le voisinage d'une figure ne dépend donc pas des nombres n_j qui l'entourent, même s'ils sont nuls, et le compte de la partie 6 (c) vaut pour une suite quelconque :
l'un des motifs M, s(M), s(s(M)) apparaît exactement une fois par bloc, toujours à la même place par rapport à la figure. Deux motifs consécutifs sont donc séparés de 122 + 16 n_j lettres : le mot circulaire des 3 m blocs redonne la suite circulaire des n_j.
Deux suites périodiques qui ne sont pas décalées l'une de l'autre donnent donc deux familles différentes, même si l'on renumérote les corps.
Le nombre de familles réalisées par des mots d'au plus L lettres croît ainsi exponentiellement avec L.

## 8. Contrôles

* Les deux programmes acceptent les 69 recouvrements (preuve1.log, preuve2.log). Les distances mutuelles y restent supérieures à 0,07.
* preuve2.cpp s'arrête si une opération retenue produit un infini ou une valeur indéfinie. Son journal est identique, au caractère près, avec deux compilateurs (g++ et clang++).
* pieges.py : 26 essais de triche (centre déplacé de 0,00001, mauvais corps annoncé, directions échangées, boîte dissymétrique au dernier chiffre binaire, loi de Newton faussée d'un cent-millième...). Tous sont refusés.
* simulation.cpp, simulation directe en 33 chiffres, sans aucune boîte : pour n = 0, après T/3 = 185,4772470991, chaque corps est à la place attendue à 5.10^-12 près, et les 122 alignements sont ceux de X(0).
* recite.py, tir multiple pour la suite 3, 1, 4, 1, 5 (834 vols) : les morceaux se raccordent à 10^-14 près, et le mouvement ne s'écarte pas de plus de 3.10^-6 des centres des boîtes.

* Relecture : une autre instance de Claude, qui n'avait pas vu le travail se faire, a relu en entier ce texte et preuve2.cpp, et survolé preuve1.cpp. Elle a comparé les dérivées des deux programmes à ses propres différences finies sur les 69 vols, refait les inégalités finales en fractions exactes,
  et lancé avec son propre intégrateur 141 174 mouvements pris dans les boîtes, coins compris : tous respectent (V) et (R). Elle a retrouvé les chorégraphies n = 0, 1 et 2 par simulation directe, sur un tiers de période.
  Elle n'a trouvé aucune faille dans les théorèmes A et B. Elle a signalé trois défauts, corrigés depuis : une équivalence fausse dans la partie 6 (seul le sens juste servait), un contrôle incomplet des valeurs indéfinies dans preuve2.cpp (sans effet sur ce calcul), et une identité entre mots annoncée mais non vérifiée par mots.py.
  Elle a ensuite relu les corrections, la remarque sur les masses et le compte des familles. Ce n'est pas la relecture d'un spécialiste.

## 9. Ce qui était connu

* Moeckel et Montgomery (Realizing all reduced syzygy sequences in the planar three-body problem, arXiv 1412.2263) réalisent toutes les classes pour un moment cinétique petit **et non nul**, masses égales ou presque. Ils laissent le cas du moment nul ouvert (le [résultat X](../../10-every-family) y a répondu ensuite, pour trois masses égales).
* Montgomery (Infinitely many syzygies, arXiv math/0110300) demande s'il existe une dynamique symbolique à moment nul.
* À moment nul, on connaît le ballet en huit (Moore ; Chenciner et Montgomery), des centaines de solutions périodiques trouvées par simulation (Suvakov et Dmitrasinovic, Li et Liao), quelques chorégraphies elles aussi simulées,
  et plus de cent satellites du huit, dont le mot est (213)^(2k), une répétition de celui du huit (Hristov et ses coauteurs, arXiv 2510.22802).
  Kapela et Simo (arXiv 1105.3235) ont prouvé que le huit est entouré de tores invariants : il est donc naturel qu'une infinité de solutions périodiques l'accompagnent, mais leurs mots sont encore des répétitions du sien.
  C'est pourquoi le théorème A insiste sur des mots qui n'en répètent aucun autre.
* Guardia, Martin, Paradela et Seara (arXiv 2207.14351) prouvent l'existence de mouvements chaotiques pour toutes les masses, sauf trois masses égales.
* Moeckel (Symbolic dynamics in the planar three-body problem, 2007) cite des travaux antérieurs introduisant une dynamique symbolique à moment nul, près de la collision triple. Je n'ai pas pu les lire.
* La méthode elle-même (boîtes qui se recouvrent, renversement du temps, calcul par intervalles) est classique : Easton, Moeckel, Zgliczynski, Gidea, Wilczak, Kapela, Simo.

Je n'ai trouvé aucune preuve antérieure des théorèmes A et B. Seul un spécialiste peut le confirmer.

## 10. Ce que cela ne dit pas

* Que toutes les familles existent. Cette preuve ne le dit pas : c'est le [résultat X](../../10-every-family), trouvé ensuite, qui le démontre pour trois masses égales.
* Rien d'explicite sur les autres masses : la démonstration utilise l'échange de 1 et 2 et celui de 1 et 3, donc l'égalité des trois masses.
  Remarque. Pour des masses quelconques, on lit un alignement de la même façon, p désignant alors les quantités de mouvement et c² dépendant des masses. Les conditions (V) et (R) des 69 vols sont ouvertes, sur des boîtes compactes : elles restent vraies, avec les mêmes boîtes, pour toutes les masses assez proches de 1, et pour les six façons de les permuter.
  Or R_ij transforme une solution pour les masses (m1, m2, m3) en une solution, parcourue à l'envers, pour les masses où m_i et m_j sont échangées. Le raisonnement de la partie 7 s'applique donc encore, en permutant les masses avec les noms :
  le théorème B reste vrai pour des masses assez proches de l'égalité, sans borne explicite. Le théorème A, lui, demande trois masses égales.
* La preuve dépend de deux programmes de calcul par intervalles et du compilateur. Coq ne l'a pas contrôlée.
