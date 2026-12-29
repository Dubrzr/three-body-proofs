# Trois astres, une IA et trente-huit résultats

[English](README.md) | **Français**

[![Trois astres sur leur ballet, et la suite de numéros qu'ils écrivent](page/apercu.jpg)](https://dubrzr.github.io/three-body-proofs/)

**Trois astres de même masse s'attirent. Toutes les danses qu'on peut imaginer existent-elles vraiment ?** Le mathématicien Richard Montgomery pose la question depuis plus de vingt ans. Ce dépôt contient trente-huit résultats sur cette question et ses voisines, avec leurs preuves. Ces preuves ont été trouvées par une IA, Claude, en décembre 2026.

| Vous êtes curieux | Vous êtes mathématicien |
|---|---|
| [Des films sans formules](https://dubrzr.github.io/three-body-proofs/), et [une simulation à toucher](https://dubrzr.github.io/three-body-proofs/three-body-problem-simulation/) (en anglais) | [L'article, 6 pages](results/10-every-family/paper/paper.pdf) |
| [Les trente-huit résultats](#les-résultats), une phrase chacun | [L'énoncé en Coq](results/10-every-family/coq/AllFamilies.v), avec toutes ses définitions |
| [Ce qui est sûr, et ce qui ne l'est pas](#ce-quil-faut-savoir-avant-dy-croire) | [Le dossier du résultat principal](results/10-every-family) |
| [Le problème à trois corps est-il résolu ?](https://dubrzr.github.io/three-body-proofs/is-the-three-body-problem-solved/) (en anglais) | [Signaler une erreur](https://github.com/Dubrzr/three-body-proofs/issues) |

## Des papiers courts, faits pour être lus

Chacun de ces papiers (en anglais) se lit sans ouvrir le code. Il dit ce qui est prouvé, ce qui était connu avant et de qui, comment marche la preuve, ce que l'assistant de preuve contrôle, et ce qui n'est pas prouvé. Quand il y a un calcul, il donne les nombres qu'un spécialiste peut recalculer. Aucun spécialiste n'a encore relu ces papiers.

| Papier | Pages | En une phrase |
|---|---|---|
| [Every free homotopy class of the planar three-body problem with equal masses is realized at zero angular momentum](results/10-every-family/paper/paper.pdf) | 6 | Pour trois masses égales, toutes les danses existent. |
| [Answers to seven questions on brake orbits](results/15-seven-questions/paper/seven-questions.pdf) | 7 | Une réponse à chacune des sept questions de Hristov, Hristova, Montgomery et Trettel (décembre 2026), au moins pour certaines masses. |
| [There is only one figure eight](results/18-only-one-figure-eight/paper/only-one-figure-eight.pdf) | 5 | Pour chaque période, il y en a exactement une, avec ses symétries et sans alignement de plus. |
| [The figure eight has infinitely many sisters](results/22-sisters-of-the-figure-eight/paper/sisters-of-the-figure-eight.pdf) | 3 | Une infinité de chorégraphies sans rotation d'ensemble, d'une infinité de types. |
| [Every braid on three strands is drawn by a periodic solution of the three-body problem with equal masses](results/11-every-braid/paper/braids.pdf) | 4 | Trois étoiles égales peuvent dessiner n'importe quelle tresse, et revenir exactement. |
| [Brake orbits of three equal masses realizing every reduced syzygy word](results/12-from-rest-to-rest/paper/brake.pdf) | 4 | D'un arrêt au suivant aussi, toutes les danses existent. |
| [Three equal masses with zero angular momentum: no letter can be omitted](results/01-nobody-is-forgotten/paper/paper.pdf) | 3 | Chacune de trois étoiles égales repasse sans fin entre les deux autres. |
| [Three bodies which chase one another have equal masses](results/34-only-equals-can-follow-one-another/paper/follow.pdf) | 2 | Quels que soient la route et les retards. |
| [Every bounded solution crosses its virial hypersurface](results/24-a-group-must-breathe/paper/crossing.pdf) | 1 | Une preuve en trois lignes, pour un nombre quelconque d'étoiles. |

## Les résultats

Quand trois astres s'alignent, l'un d'eux est au milieu. En notant son numéro à chaque fois, on obtient une suite : 3, 1, 2, 3, 2… Presque tout ce qui suit parle de ces suites, pour trois masses égales et sans rotation d'ensemble.

| | En une phrase | Contrôle | Niveau |
|---|---|---|---|
| [X](results/10-every-family) | **Toutes les danses existent.** Composez une suite, trois astres peuvent la danser. | Coq | 5 |
| [III](results/03-a-refuted-conjecture) | **Une danse que l'on croyait impossible.** Sa liste d'alignements se réduit à 2, 3, 2, 3 et ainsi de suite. On conjecturait qu'aucun mouvement n'y arrive. En voici un. | Coq | 4 |
| [VI](results/06-any-list-of-numbers) | **Réciter n'importe quel nombre.** Dictez n'importe quelle liste de nombres, un mouvement la récite. | Coq | 4 |
| [VII](results/07-ever-farther-and-back) | **Partir toujours plus loin, et toujours revenir.** Une étoile peut partir de plus en plus loin, sans limite, et revenir à chaque fois. | calcul certifié | 4 |
| [XI](results/11-every-braid) | **Toutes les tresses existent.** Dans l'espace-temps, trois astres peuvent tracer n'importe quelle tresse à trois brins, et revenir exactement à leur place. | Coq | 4 |
| [XXXVII](results/37-a-trio-that-never-separates) | **Le trio qui ne se sépare jamais.** Trois étoiles de masses 8, 12 et 15 sont lâchées sans élan. Pour toute une zone de départs, d'aire non nulle, personne ne part jamais et personne ne se heurte. Pour ces masses, c'est la réponse à la quatrième des sept questions posées le 18 décembre 2026. | Coq | 4 |
| [XXXVI](results/36-every-dance-with-different-masses) | **Toutes les danses, même avec une étoile plus légère.** Le résultat X n'est pas un privilège des étoiles égales. Quand la troisième pèse deux fois moins que les deux autres, toutes les danses sont encore possibles, sans rotation d'ensemble. C'est vrai aussi pour trois étoiles de trois poids différents, s'ils sont assez proches de 1, 1 et 1/2. | Coq | 4 |
| [XXVI](results/26-any-triangle-in-almost-any-triangle-out) | **N'importe quel triangle en entrée, presque n'importe quel triangle en sortie.** Trois étoiles, de masses quelconques, arrivent de l'infini, dans un plan, en dessinant le triangle que l'on veut. Elles peuvent repartir en dessinant presque n'importe quel autre triangle : elles se frôlent, deux par deux. Deux rencontres suffisent quand les masses se ressemblent. Quand une étoile est légère, elle fait du ping-pong entre les deux autres. C'est la réponse à une question de 2020, et à l'essentiel d'une autre. | Coq | 5 |
| [XXIX](results/29-any-triangle-in-any-triangle-out) | **Vous choisissez les deux triangles.** Trois étoiles égales arrivent de l'infini, dans un plan, en dessinant n'importe quel triangle. Choisissez-en un autre, de même énergie : la forme que vous voulez, la direction que vous voulez. Elles peuvent repartir en le dessinant, aussi précisément que l'on veut, si les deux triangles tournent dans le même sens. Et si rien ne distingue les trois étoiles, aucun triangle n'est hors d'atteinte. Jusqu'ici, on ne savait le faire qu'avec des forces plus violentes que celle de Newton. | Coq | 5 |
| [XXXII](results/32-the-exact-mirror) | **Le miroir exact.** Trois étoiles de poids quelconques arrivent de l'infini, dans un plan, depuis les trois coins d'un triangle : n'importe lequel, à une erreur près, aussi petite que l'on veut. Elles peuvent repartir pour toujours vers les trois coins de son image dans n'importe quel miroir, et cette image est exacte. Tout le mouvement est symétrique : ce qui se passe après est le reflet de ce qui s'est passé avant. | Coq | 4 |
| [XXXI](results/31-through-the-mirror) | **De l'autre côté du miroir.** Trois étoiles égales arrivent de l'infini, dans un plan, depuis les trois coins de n'importe quel triangle. Elles peuvent repartir pour toujours vers les trois coins de son image dans un miroir, aussi précisément que l'on veut, et on tourne le miroir comme on veut. Plus généralement, quand deux triangles tournent en sens contraires, les étoiles peuvent passer du premier au second environ 97 fois sur 100. | Coq | 4 |
| [XXVIII](results/28-the-same-triangle-turned-as-you-like) | **Le même triangle, tourné comme on veut.** Trois étoiles, de masses quelconques, arrivent de l'infini, dans un plan, en dessinant n'importe quel triangle. Choisissez un angle, n'importe lequel. Elles peuvent repartir en dessinant le même triangle, tourné de cet angle, aussi précisément que l'on veut. Jusqu'ici, pour un triangle quelconque, on ne savait le faire qu'avec des forces plus violentes que celle de Newton. | Coq | 4 |
| [XXVII](results/27-three-stars-count-the-digits-of-pi) | **Trois étoiles comptent les décimales de π.** Une étoile légère fait la navette entre deux grosses. Le plus grand nombre de traversées pendant leur rencontre est 3, 31, 314, 3141... selon son poids. Derrière ce jeu, il y a une loi, pour n'importe quel nombre d'étoiles : pendant une rencontre, la forme du groupe change de moins d'un demi-tour. | Coq | 4 |
| [XVIII](results/18-only-one-figure-eight) | **Une seule danse en huit.** La célèbre danse sur une courbe en forme de 8, dont l'existence est démontrée depuis 2000, est unique : pour chaque période, il y en a exactement une. | Coq | 4 |
| [XXII](results/22-sisters-of-the-figure-eight) | **Le huit a une infinité de sœurs.** Trois astres de même masse peuvent se suivre sans fin sur une seule courbe fermée, sans que l'ensemble tourne sur lui-même. Le huit est l'une de ces danses. Il y en a une infinité d'autres, avec toutes les listes d'alignements de longueur impaire. | Coq | 4 |
| [XXX](results/30-the-beginning-the-dance-and-the-end) | **Vous choisissez toute l'histoire.** Une étoile arrive de très loin et en rencontre deux autres. Les trois dansent, puis l'une s'en va pour toujours. Pour trois étoiles égales, sans rotation d'ensemble, on peut choisir d'avance celle qui arrive, la danse, et celle qui repart. On peut aussi décider que personne ne repartira jamais. | Coq | 4 |
| [XXXV](results/35-every-dance-at-a-safe-distance) | **Toutes les danses, sans jamais se frôler.** Trois étoiles égales peuvent danser toutes les danses sans jamais se frôler et sans jamais s'arrêter : une distance minimale, une distance maximale et une vitesse minimale sont fixées d'avance, les mêmes pour toutes les danses. Pour trois étoiles égales et sans rotation d'ensemble, cela répond à une question posée par Montgomery en 2026. | Coq | 3 |
| [XIII](results/13-the-ending) | **Une fin impossible à deviner.** Aussi près qu'on regarde, chacun des trois astres peut être celui qui est chassé. | Coq | 4 |
| [XXV](results/25-any-shape-in-any-shape-out) | **N'importe quel triangle en entrée, n'importe quel triangle en sortie.** Trois étoiles arrivent de l'infini en dessinant un triangle, se croisent, et repartent pour toujours en en dessinant un autre. Choisissez les deux triangles : s'ils ont deux côtés égaux, et si la troisième étoile n'est pas plus lourde que les deux jumelles, on peut toujours viser juste. | Coq | 4 |
| [XXXIV](results/34-only-equals-can-follow-one-another) | **On ne se suit qu'entre égales.** Trois étoiles suivent la même route avec le même horaire, comme trois trains sur une ligne : chacune passe partout exactement comme la première, seulement plus tard. Alors elles ont le même poids, quels que soient la route et les décalages, et chacune passe un tiers de tour après la précédente. Pour trois étoiles, on ne le savait que si la route a un axe de symétrie, ou si les décalages sont égaux. | Coq | 3 |
| [XXIII](results/23-a-visitor-that-leaves-no-trace) | **Le visiteur qui ne laisse pas de trace.** Deux étoiles jumelles tournent sur un cercle parfait, et une troisième plonge au milieu. Peut-elle repartir en les laissant exactement sur le même cercle ? Si elle passe deux fois, oui, pour des masses bien choisies. Si elle ne passe qu'une fois, jamais. C'est la réponse à une question posée en mars 2026. | Coq | 3 |
| [XXXIII](results/33-the-grip-must-loosen) | **L'étreinte se relâche.** Deux étoiles jumelles tournent sur un cercle parfait. Un visiteur passe au milieu et, à la fin, il les laisse sur le même cercle. Les trois étoiles peuvent-elles rester, à chaque instant, au moins aussi serrées que les jumelles l'étaient seules ? Jamais, quels que soient les poids. Mais on s'en approche autant que l'on veut, avec un visiteur léger et lent. C'est la réponse à la seconde partie de la question du résultat XXIII. | Coq | 3 |
| [XXI](results/21-even-laplaces-demon) | **Même le démon de Laplace ne saurait pas.** L'un des trois astres partira-t-il pour toujours ? Aucune méthode ne peut répondre à tous les coups, pas même une machine qui calcule avec tous les chiffres et peut regarder le mouvement exact à n'importe quelle date. | Coq | 3 |
| [XX](results/20-any-past-any-future) | **N'importe quel passé, n'importe quel avenir.** Quand trois astres égaux ne peuvent pas tous se séparer, il y a quatre destins possibles, et les quatre mêmes passés. Dans l'espace, les seize histoires existent toutes. | Coq | 3 |
| [XV](results/15-seven-questions) | **Une danse qui résiste.** Trois astres de masses 8, 12 et 15, lâchés de l'arrêt, reviennent s'arrêter sans fin, sans se toucher, et au premier ordre aucune petite perturbation ne grandit de façon exponentielle. C'est la réponse à l'une des sept questions posées le 18 décembre 2026. | Coq | 3 |
| [XXXIX](results/39-a-corner-full-of-refrains) | **Un coin rempli de refrains.** Trois étoiles de masses 8, 12 et 15 sont lâchées sans élan. Pour certains départs, le mouvement se répète à l'identique, pour toujours. Ces départs, avec tous les points dont ils s'approchent, remplissent une aire non nulle. Pour ces masses, c'est la réponse à la cinquième des sept questions posées le 18 décembre 2026, la dernière qui n'en avait aucune. | Coq | 3 |
| [XXXVIII](results/38-first-in-first-out) | **Première entrée, première sortie.** Trois étoiles égales sont lâchées sans élan. Si les quatre premiers alignements ont au milieu a, b, c, b, trois étoiles différentes, alors le cinquième a toujours a. C'est la réponse à la sixième des sept questions posées le 18 décembre 2026 : un même début ne laisse pas toujours deux suites possibles. | Coq | 3 |
| [XVI](results/16-next-to-a-triple-collision) | **À deux doigts du choc.** Certains départs à l'arrêt font tomber trois astres égaux ensemble sur le même point. Partez juste à côté : à l'alignement suivant, puis à tous les autres, le triangle est aussi petit qu'on veut. C'est la réponse à une autre des sept questions. | Coq | 3 |
| [XVII](results/17-the-longest-wait) | **L'attente a une limite.** Entre deux alignements, trois astres égaux ne se font jamais attendre plus longtemps qu'une limite, qui ne dépend que de leur énergie. Le triangle équilatéral l'atteint : on ne peut donc pas faire mieux. | Coq | 3 |
| [I](results/01-nobody-is-forgotten) | **Chacune passe au milieu.** Aucune de trois étoiles égales ne peut éviter le milieu pour toujours. | Coq | 3 |
| [IX](results/09-dropped-at-rest) | **Elles s'arrêtent toutes en même temps.** Lâchées sans élan, trois étoiles peuvent danser, s'arrêter ensemble et recommencer, d'une infinité de façons. | Coq | 3 |
| [XII](results/12-from-rest-to-rest) | **Choisir la danse, sans pousser.** Lâchées sans élan, trois étoiles peuvent danser la danse que l'on veut, puis s'arrêter toutes ensemble. | Coq | 3 |
| [II](results/02-nobody-keeps-the-middle) | **Personne ne garde le milieu.** Aucune ne peut garder le milieu pour elle seule, sauf peut-être la plus légère. | Coq | 2 |
| [XXIV](results/24-a-group-must-breathe) | **Rester ensemble, c'est respirer.** Des astres, aussi nombreux qu'on veut, qui restent ensemble pour toujours ne peuvent pas rester toujours serrés, ni toujours écartés : ils doivent franchir une frontière exacte entre les deux. C'est la réponse, en trois lignes, à une autre question de mars 2026. | Coq | 2 |
| [XIX](results/19-the-pythagorean-problem) | **Lâchées d'un triangle rectangle.** Trois astres de masses 3, 4 et 5 sont lâchés des coins d'un triangle rectangle, un défi qui date de 1893. Le plus léger s'en va pour toujours, et aucun ne touche jamais un autre. Trois autres personnes l'ont démontré un peu plus tôt, en décembre 2026. Ici, c'est vérifié par un assistant de preuve. | Coq | 2 |
| [V](results/05-nine-more-families) | **Neuf danses dont on est enfin sûr.** Neuf familles courtes, qui contiennent maintenant à coup sûr un mouvement. | calcul certifié | 2 |
| [VIII](results/08-2375-catalogue-orbits) | **2 375 danses vérifiées une par une.** Des ordinateurs les avaient trouvées. Elles existent bel et bien. | calcul certifié | 2 |
| [IV](results/04-a-light-body-can-be-forgotten) | **Une étoile légère peut se cacher.** Une étoile deux fois plus légère que les autres peut éviter le milieu pour toujours. | Coq | 1 |

Le niveau va de 1 à 6, où 6 mériterait un prix. C'est l'avis de l'IA, pas celui d'un spécialiste. Le numéro XIV est gardé pour un travail qui n'est pas fini.

## Les questions, et où elles en sont

S'approche-t-on de la réponse au problème des trois corps ? Aucun pourcentage n'aurait de sens, car personne ne connaît la longueur du chemin. Mais les questions déjà posées ont un nom et une date.

| Posée par | Question | Où elle en est |
|---|---|---|
| Poincaré, 1890 | Une formule peut-elle tout prévoir ? | Pas par la voie habituelle. La série de Sundman (1912) est exacte, mais inutilisable en pratique. Elle donne la position à une date, pas le destin final : aucune méthode ne peut toujours dire si un astre partira pour toujours ([XXI](results/21-even-laplaces-demon)). |
| Poincaré, 1892 | Aussi près qu'on veut de n'importe quel mouvement, y en a-t-il un qui se répète ? | Ouverte. Le [IX](results/09-dropped-at-rest) dit oui autour d'une infinité de départs, tous très particuliers. |
| Meissel, 1893, puis Burrau, 1913 | Trois astres de masses 3, 4 et 5 lâchés d'un triangle rectangle : que se passe-t-il ? | Le plus léger s'en va pour toujours. C'était connu par simulation depuis [1967](https://ui.adsabs.harvard.edu/abs/1967AJ.....72..876S), et démontré en décembre 2026 par [Sousa](https://github.com/pablosousa7/burrau-three-body-escape), [Alsahali](https://github.com/Az1z-TheCoder/pythagorean-three-body-proof) et [Patel](https://github.com/ronak14p/burrau-pythagorean-three-body-escape). Le [XIX](results/19-the-pythagorean-problem) le fait vérifier par Coq. |
| Chazy, 1922 | Un astre peut-il partir toujours plus loin, et toujours revenir ? Et le passé d'un mouvement est-il forcément du même genre que son avenir ? | Oui à la première, non à la seconde. On le savait dans des cas particuliers depuis les années 1960, et dans le plan pour toutes les masses sauf trois masses égales [en 2022](https://arxiv.org/abs/2207.14351). Pour trois masses égales, le [VII](results/07-ever-farther-and-back) règle le cas du plan, par un calcul certifié, et le [XX](results/20-any-past-any-future) celui de l'espace, vérifié par Coq. |
| Birkhoff, 1927, puis Herman, 1998 | Aussi près qu'on veut de n'importe quel départ, y en a-t-il un où un astre s'en va pour toujours ? | [Ouverte](https://arxiv.org/abs/1305.3191). Le [XIII](results/13-the-ending) dit oui autour d'une infinité de départs, là aussi très particuliers. |
| Alekseev, 1970, après Kolmogorov | Les mouvements qui partent et reviennent sans fin ont-ils une mesure nulle ? | [Ouverte](https://arxiv.org/abs/2212.05684). Rien ici n'en rapproche. |
| **Hsiang, 1996, puis Montgomery** | **Toutes les familles (classes d'homotopie libre) existent-elles ?** | **Oui pour trois masses égales : [X](results/10-every-family).** Oui aussi pour les masses 1, 1, 1/2, et tout près d'elles : [XXXVI](results/36-every-dance-with-different-masses). Avec un peu de rotation, Moeckel et Montgomery l'avaient démontré [en 2014](https://arxiv.org/abs/1412.2263), pour des masses égales ou presque. Ouverte pour les autres masses. |
| Chenciner et Montgomery, 2000 | Y a-t-il une seule danse en huit ? | Oui : [XVIII](results/18-only-one-figure-eight), parmi tous les mouvements qui ont ses symétries et pas d'alignement en trop. C'était encore [un problème ouvert](https://msp.org/pjm/2005/219-2/pjm-v219-n2-p05-s.pdf) en 2005. En décembre 2026, Stavriianov a réglé le cas des mouvements qui [minimisent l'action](https://arxiv.org/abs/2612.12537). |
| Chenciner, 2001, puis Tibboel, 2020 | Des astres se suivent sur la même route fermée, avec le même horaire. Ont-ils forcément le même poids ? | Oui pour trois astres, quels que soient la route et [les décalages](https://arxiv.org/abs/2003.10694) : [XXXIV](results/34-only-equals-can-follow-one-another). Quand les décalages sont égaux, Chenciner l'avait prouvé jusqu'à cinq astres dans un plan. Pour beaucoup d'astres, c'est [ouvert](https://arxiv.org/abs/2503.08374). |
| Montgomery, 2007, puis Tsygvintsev, 2023 | Les alignements finissent toujours par venir. Au bout de combien de temps, au plus ? | Le meilleur délai possible, pour trois masses égales : [XVII](results/17-the-longest-wait). Pour toutes les masses, Tsygvintsev avait donné [un premier délai](https://arxiv.org/abs/2211.02512). |
| Montgomery, 2012 | Toutes les suites d'alignements existent-elles, doublons compris ? | Non, quelles que soient les masses : [II](results/02-nobody-keeps-the-middle). |
| Montgomery, vers 2015 | Les familles dites des paires serrées sont-elles impossibles, à masses égales ? | Non : [III](results/03-a-refuted-conjecture). |
| Montgomery, 2024 | Toutes les tresses à trois brins existent-elles ? | Oui, pour trois masses égales : [XI](results/11-every-braid). |
| Montgomery, 2024 | À énergie fixée, trois masses égales ont-elles une infinité de chorégraphies ? Suivent-elles une infinité de suites d'alignements différentes ? Même si la rotation est fixée aussi ? | Oui aux trois questions, quand l'ensemble ne tourne pas du tout : [XXII](results/22-sisters-of-the-figure-eight). |
| Montgomery, 2024 | Sans rotation, y a-t-il un mouvement périodique dans la famille où tous les alignements s'annulent ? Et une famille qui ne peut pas se passer de doublons ? | Oui et oui, pour trois masses égales. Certains mouvements lâchés de l'arrêt reviennent sur leurs pas, donc tout s'annule ([IX](results/09-dropped-at-rest)). Et la famille 12 ne peut pas se passer d'un 3, qui doit alors être doublé ([I](results/01-nobody-is-forgotten)). Combien de doublons faut-il parfois ? La question reste ouverte. |
| Duignan, Moeckel, Montgomery et Yu, 2020, puis Montgomery, 2024 | Trois astres arrivent de l'infini en dessinant un triangle, et y repartent en en dessinant un autre. Le premier étant choisi, [que peut être le second](https://arxiv.org/abs/1910.05871) ? | N'importe lequel, pour les triangles isocèles et les mouvements qui restent symétriques, quand le troisième astre n'est pas plus lourd que ses deux jumeaux : [XXV](results/25-any-shape-in-any-shape-out). Presque n'importe lequel (un ensemble ouvert et dense), pour trois masses quelconques, si l'on ne demande pas dans quelle direction pointe le dernier triangle : [XXVI](results/26-any-triangle-in-almost-any-triangle-out). Quand les deux triangles ont la même forme, on peut aussi choisir la direction, aussi précisément que l'on veut : [XXVIII](results/28-the-same-triangle-turned-as-you-like). Pour trois astres égaux, on peut choisir à la fois la forme et la direction, si les deux triangles tournent dans le même sens : [XXIX](results/29-any-triangle-in-any-triangle-out). Quand ils tournent en sens contraires, c'est démontré pour environ 97 paires sur 100, et toujours quand le second triangle est l'image du premier dans un miroir : [XXXI](results/31-through-the-mirror). Pour trois astres de masses quelconques, le second triangle peut être l'image exacte du premier dans n'importe quel miroir : [XXXII](results/32-the-exact-mirror). En dehors de ces cas, la direction reste une question ouverte. Moeckel a étudié le cas sans rotation [en février 2026](https://arxiv.org/abs/2602.17506). |
| Maderna et Venturelli, 2020 | Trois masses égales, dans un plan, peuvent-elles arriver en triangle équilatéral [et repartir en ligne droite](https://arxiv.org/abs/1908.09252) ? | Oui pour les deux formes : [XXVI](results/26-any-triangle-in-almost-any-triangle-out). Leur question fixe aussi la direction de la ligne : [XXIX](results/29-any-triangle-in-any-triangle-out) la choisit, mais les deux triangles peuvent bouger d'un cheveu. Les deux à la fois : question ouverte. |
| Montgomery, mars 2026 | Une troisième étoile traverse une paire qui tourne sur un cercle. [La paire peut-elle être sur le même cercle](https://arxiv.org/abs/2603.18434) longtemps avant et longtemps après ? | Oui, pour tous les rayons, si le visiteur passe deux fois et que sa masse est bien choisie. Jamais, s'il ne passe qu'une fois : [XXIII](results/23-a-visitor-that-leaves-no-trace). Il demande aussi si les trois étoiles peuvent rester tout le temps au moins aussi serrées que la paire seule. Jamais, quels que soient les poids, mais aussi près qu'on veut : [XXXIII](results/33-the-grip-must-loosen). |
| Montgomery, mars 2026 | Tout mouvement borné franchit-il [la frontière](https://arxiv.org/abs/2603.18434) où le potentiel vaut deux fois l'énergie, en valeur absolue ? | Oui, pour n'importe quel nombre d'astres, sauf s'il reste sur la frontière pour toujours : [XXIV](results/24-a-group-must-breathe). La preuve tient en trois lignes. |
| Montgomery, mars 2026 | On prend les mouvements qui ne dépassent jamais une épaisseur donnée : ni arrêt, ni collision. [Tous les types de mouvements périodiques y sont-ils déjà](https://arxiv.org/abs/2603.18434) pour une seule épaisseur ? | Oui pour trois étoiles égales sans rotation d'ensemble, pour les types vus à une rotation près : [XXXV](results/35-every-dance-at-a-safe-distance). Comment le nombre de mouvements grandit avec l'épaisseur, c'est ouvert. |
| Hristov, Hristova, Montgomery et Trettel, 2026 | [Sept questions](results/15-seven-questions) sur les mouvements lâchés de l'arrêt | Chacune a une réponse ici, au moins pour certaines masses ([IX](results/09-dropped-at-rest), [XV](results/15-seven-questions), [XVI](results/16-next-to-a-triple-collision), [XXXVII](results/37-a-trio-that-never-separates), [XXXVIII](results/38-first-in-first-out), [XXXIX](results/39-a-corner-full-of-refrains)). La deuxième, la quatrième et la cinquième sont ouvertes pour des masses égales. |

La même liste, [dessinée comme une route](https://dubrzr.github.io/three-body-proofs/#chemin).

## Ce qu'il faut savoir avant d'y croire

- **Tout a été fait par une IA** : les mathématiques, les programmes, les preuves et ces textes sont de Claude (Claude Opus 5.6, Anthropic), dans un projet lancé et dirigé par Julien Dubiel, qui les publie.
- **Trente-cinq résultats sur trente-huit sont vérifiés par Coq**, un logiciel qui refuse le moindre saut de raisonnement, à partir des équations de Newton. Les trois autres sont des calculs où chaque arrondi est compté.
- **Aucun mathématicien ne les a relus à ce jour.** Coq garantit que la conclusion découle des définitions. Il ne dit pas si ces définitions traduisent bien la question, ni si le résultat est nouveau.
- **Le problème des trois corps n'est pas résolu.** Il n'existe toujours aucune formule utilisable.

## Refaire les contrôles

Chaque dossier de [`results/`](results) dit comment. Pour le résultat principal, en quelques minutes avec Python :

```
cd results/10-every-family
python3 numerics/check.py 12 --save orbit.csv
python3 numerics/replay.py orbit.csv
```

La preuve Coq complète est recompilée par les machines de GitHub : voir l'onglet [Actions](https://github.com/Dubrzr/three-body-proofs/actions).

## Ce que chaque preuve emprunte aux autres

Un programme l'a lu dans les fichiers Coq eux-mêmes : pour chaque théorème final, tous les fichiers dont il a besoin, et le résultat pour lequel chacun d'eux a été écrit. Les nombres viennent de là. Le genre des flèches et la troisième colonne sont un résumé écrit par Claude.

Une flèche pleine : la preuve utilise les définitions ou les théorèmes d'un autre résultat. Une flèche en pointillé : elle ne lui emprunte que des outils, un calculateur ou des lemmes généraux.

```mermaid
flowchart TD
  r01["I. Chacune passe au milieu"]
  r02["II. Personne ne garde le milieu"]
  r03["III. Une danse que l'on<br/>croyait impossible"]
  r04["IV. Une étoile légère<br/>peut se cacher"]
  r05["V. Neuf danses dont<br/>on est enfin sûr"]
  r06["VI. Réciter n'importe quel nombre"]
  r07["VII. Partir toujours plus<br/>loin, et toujours revenir"]
  r08["VIII. 2 375 danses<br/>vérifiées une par une"]
  r09["IX. Elles s'arrêtent<br/>toutes en même temps"]
  r10["X. Toutes les danses existent"]
  r11["XI. Toutes les tresses existent"]
  r12["XII. Choisir la danse, sans pousser"]
  r13["XIII. Une fin impossible à deviner"]
  r15["XV. Une danse qui résiste"]
  r16["XVI. À deux doigts du choc"]
  r17["XVII. L'attente a une limite"]
  r18["XVIII. Une seule danse en huit"]
  r19["XIX. Lâchées d'un<br/>triangle rectangle"]
  r20["XX. N'importe quel passé,<br/>n'importe quel avenir"]
  r21["XXI. Même le démon de<br/>Laplace ne saurait pas"]
  r22["XXII. Le huit a une<br/>infinité de sœurs"]
  r23["XXIII. Le visiteur qui ne<br/>laisse pas de trace"]
  r24["XXIV. Rester ensemble,<br/>c'est respirer"]
  r25["XXV. N'importe quel triangle en entrée,<br/>n'importe quel triangle en sortie"]
  r26["XXVI. N'importe quel triangle en entrée,<br/>presque n'importe quel triangle en sortie"]
  r27["XXVII. Trois étoiles comptent<br/>les décimales de π"]
  r28["XXVIII. Le même triangle,<br/>tourné comme on veut"]
  r29["XXIX. Vous choisissez<br/>les deux triangles"]
  r30["XXX. Vous choisissez<br/>toute l'histoire"]
  r31["XXXI. De l'autre côté du miroir"]
  r32["XXXII. Le miroir exact"]
  r33["XXXIII. L'étreinte se relâche"]
  r34["XXXIV. On ne se suit qu'entre égales"]
  r35["XXXV. Toutes les danses,<br/>sans jamais se frôler"]
  r36["XXXVI. Toutes les danses, même<br/>avec une étoile plus légère"]
  r37["XXXVII. Le trio qui ne<br/>se sépare jamais"]
  r38["XXXVIII. Première entrée,<br/>première sortie"]
  r39["XXXIX. Un coin rempli de refrains"]
  r01 -.-> r02
  r01 --> r03
  r03 --> r04
  r03 -.-> r05
  r08 -.-> r05
  r03 --> r06
  r06 --> r09
  r09 --> r10
  r10 --> r11
  r10 --> r12
  r11 --> r13
  r12 --> r13
  r03 -.-> r15
  r15 -.-> r16
  r16 --> r17
  r16 --> r18
  r17 --> r18
  r15 -.-> r19
  r19 -.-> r20
  r20 --> r21
  r11 --> r22
  r20 -.-> r23
  r23 --> r25
  r23 -.-> r26
  r26 --> r27
  r24 --> r27
  r26 --> r28
  r28 --> r29
  r13 --> r30
  r29 --> r31
  r28 --> r32
  r23 --> r33
  r10 --> r35
  r10 --> r36
  r15 --> r37
  r16 --> r38
  r37 --> r39
  r26 -.-> r39
```

| Résultat | S'appuie sur | Ce qu'il y prend | Fichiers Coq |
|---|---|---|---|
| [I](results/01-nobody-is-forgotten) | aucun autre résultat |  | 22 |
| [II](results/02-nobody-keeps-the-middle) | [I](results/01-nobody-is-forgotten) | le calcul des dérivées à partir des équations de Newton | 18, dont 16 nouveaux |
| [III](results/03-a-refuted-conjecture) | [I](results/01-nobody-is-forgotten) | les définitions : un mouvement de trois astres, ses alignements, sa suite | 89, dont 67 nouveaux |
| [IV](results/04-a-light-body-can-be-forgotten) | [III](results/03-a-refuted-conjecture) et, à travers lui : I | les définitions, et le programme qui suit un mouvement avec ses marges d'erreur | 57, dans le dossier du III |
| [V](results/05-nine-more-families) | [III](results/03-a-refuted-conjecture), [VIII](results/08-2375-catalogue-orbits) | leurs deux programmes de calcul certifié | aucun, calcul certifié |
| [VI](results/06-any-list-of-numbers) | [III](results/03-a-refuted-conjecture) et, à travers lui : I | les définitions, et le programme qui suit un mouvement avec ses marges d'erreur | 169, dont 127 nouveaux |
| [VII](results/07-ever-farther-and-back) | aucun autre résultat |  | aucun, calcul certifié |
| [VIII](results/08-2375-catalogue-orbits) | aucun autre résultat |  | aucun, calcul certifié |
| [IX](results/09-dropped-at-rest) | [VI](results/06-any-list-of-numbers) et, à travers lui : III, I | le théorème qui met des passages bout à bout, comme des rails | 218, dont 169 nouveaux |
| [X](results/10-every-family) | [IX](results/09-dropped-at-rest) et, à travers lui : VI, III, I | les passages par l'arrêt : un mouvement qui s'arrête revient sur ses pas, donc on sait défaire un trajet | 488, dont 285 nouveaux |
| [XI](results/11-every-braid) | [X](results/10-every-family) et, à travers lui : IX, VI, III, I | toute la preuve du X, à laquelle s'ajoutent des échanges de places | 1231, dont 743 nouveaux |
| [XII](results/12-from-rest-to-rest) | [X](results/10-every-family) et, à travers lui : IX, VI, III, I | toute la preuve du X, avec un arrêt à chaque bout | 495, dont 7 nouveaux |
| [XIII](results/13-the-ending) | [XI](results/11-every-braid), [XII](results/12-from-rest-to-rest) et, à travers eux : X, IX, VI, III, I | les danses du X, les échanges de places du XI, les arrêts du XII, auxquels s'ajoute une sortie | 809, dont 157 nouveaux |
| [XV](results/15-seven-questions) | [III](results/03-a-refuted-conjecture) | des nombres entiers accompagnés d'une marge d'erreur | 43, dont 42 nouveaux |
| [XVI](results/16-next-to-a-triple-collision) | [XV](results/15-seven-questions) et, à travers lui : III | le moteur qui résout les équations avec leurs marges d'erreur | 117, dont 110 nouveaux |
| [XVII](results/17-the-longest-wait) | [XVI](results/16-next-to-a-triple-collision) et, à travers lui : XV, III | l'équation de l'aire du triangle, et ce qui se passe à côté du triangle équilatéral | 84, dont 33 nouveaux |
| [XVIII](results/18-only-one-figure-eight) | [XVI](results/16-next-to-a-triple-collision), [XVII](results/17-the-longest-wait) et, à travers eux : XV, III | l'équation de l'aire du triangle, et le programme qui suit d'un coup tout un carré de départs (XVI), des faits généraux sur un mouvement de trois astres égaux (XVII) | 110, dont 69 nouveaux |
| [XIX](results/19-the-pythagorean-problem) | [XV](results/15-seven-questions) et, à travers lui : III | le moteur qui résout les équations avec leurs marges d'erreur | 40, dont 26 nouveaux |
| [XX](results/20-any-past-any-future) | [XIX](results/19-the-pythagorean-problem) et, à travers lui : XV, III | le même moteur, et des lemmes généraux sur les équations différentielles | 40, dont 32 nouveaux |
| [XXI](results/21-even-laplaces-demon) | [XX](results/20-any-past-any-future) et, à travers lui : XIX, XV, III | l'arbre des départs : une étoile s'en va et revient, et l'on choisit à chaque fois pour combien de temps | 51, dont 12 nouveaux |
| [XXII](results/22-sisters-of-the-figure-eight) | [XI](results/11-every-braid) et, à travers lui : X, IX, VI, III, I | les passages certifiés, mis bout à bout autrement, jusqu'à leur propre reflet | 1236, dont 5 nouveaux |
| [XXIII](results/23-a-visitor-that-leaves-no-trace) | [XX](results/20-any-past-any-future) et, à travers lui : XIX, XV, III | des lemmes généraux, et des polynômes accompagnés d'une marge d'erreur | 41, dont 29 nouveaux |
| [XXIV](results/24-a-group-must-breathe) | aucun autre résultat |  | 4 |
| [XXV](results/25-any-shape-in-any-shape-out) | [XXIII](results/23-a-visitor-that-leaves-no-trace) et, à travers lui : XX, XIX, XV, III | les équations du problème isocèle dans l'espace, et des polynômes accompagnés d'une marge d'erreur | 46, dont 29 nouveaux |
| [XXVI](results/26-any-triangle-in-almost-any-triangle-out) | [XXIII](results/23-a-visitor-that-leaves-no-trace) et, à travers lui : XX, XIX, XV | des lemmes généraux seulement : existence des mouvements, traversées | 61, dont 52 nouveaux |
| [XXVII](results/27-three-stars-count-the-digits-of-pi) | [XXVI](results/26-any-triangle-in-almost-any-triangle-out), [XXIV](results/24-a-group-must-breathe) et, à travers eux : XXIII, XX, XIX, XV | la chaîne de rencontres entre deux grosses étoiles et une légère (XXVI), les définitions pour un nombre quelconque d'astres et l'étude des courbes (XXIV) | 78, dont 14 nouveaux |
| [XXVIII](results/28-the-same-triangle-turned-as-you-like) | [XXVI](results/26-any-triangle-in-almost-any-triangle-out) et, à travers lui : XXIII, XX, XIX, XV | les définitions, et le théorème de visée : deux rencontres qui envoient les étoiles exactement où l'on veut | 74, dont 48 nouveaux |
| [XXIX](results/29-any-triangle-in-any-triangle-out) | [XXVIII](results/28-the-same-triangle-turned-as-you-like) et, à travers lui : XXVI, XXIII, XX, XIX, XV | toute la méthode : le chemin le moins coûteux, ses frôlements, le mouvement pour tous les temps. Ce qui change, c'est la sorte de chemins parmi lesquels on cherche le moins coûteux | 132, dont 58 nouveaux |
| [XXX](results/30-the-beginning-the-dance-and-the-end) | [XIII](results/13-the-ending) et, à travers lui : XII, XI, X, IX, VI, III, I | les boucles qui écrivent n'importe quelle danse, et le chemin de sortie du XIII. Lu à l'envers du temps, il devient un chemin d'entrée | 818, dont 9 nouveaux |
| [XXXI](results/31-through-the-mirror) | [XXIX](results/29-any-triangle-in-any-triangle-out) et, à travers lui : XXVIII, XXVI, XXIII, XX, XIX, XV | toute la méthode, et les seize sortes de chemins. Ce qui change, c'est la sorte que l'on prend, et les détours autour d'un choc à trois, où le triangle doit se retourner | 153, dont 21 nouveaux |
| [XXXII](results/32-the-exact-mirror) | [XXVIII](results/28-the-same-triangle-turned-as-you-like) et, à travers lui : XXVI, XXIII, XX, XIX, XV | le chemin le moins cher entre deux endroits, et ses rencontres serrées. Ce qui est nouveau, c'est le départ, libre sur une droite, et la preuve que les trois étoiles ne partent pas du même point | 120, dont 46 nouveaux |
| [XXXIII](results/33-the-grip-must-loosen) | [XXIII](results/23-a-visitor-that-leaves-no-trace) et, à travers lui : XX, XIX, XV, III | les deux faits sur le premier passage, les mouvements qui ne laissent pas de trace et leur masse critique | 52, dont 11 nouveaux |
| [XXXIV](results/34-only-equals-can-follow-one-another) | aucun autre résultat |  | 6 |
| [XXXV](results/35-every-dance-at-a-safe-distance) | [X](results/10-every-family) et, à travers lui : IX, VI, III, I | les quatre figures, les chaînes de vols et les mots | 501, dont 13 nouveaux |
| [XXXVI](results/36-every-dance-with-different-masses) | [X](results/10-every-family) et, à travers lui : III, I | les définitions, les mots et le calculateur. Le reste de la preuve du X est réécrit pour des poids quelconques | 144, dont 116 nouveaux |
| [XXXVII](results/37-a-trio-that-never-separates) | [XV](results/15-seven-questions) et, à travers lui : III | l'existence du mouvement périodique et le calculateur, recompilés avec deux fois plus de chiffres | 143, dont 114 nouveaux |
| [XXXVIII](results/38-first-in-first-out) | [XVI](results/16-next-to-a-triple-collision) et, à travers lui : XV, III | le moteur qui résout les équations avec leurs marges d'erreur, et l'étude du voisinage du choc triple | 70, dont 28 nouveaux |
| [XXXIX](results/39-a-corner-full-of-refrains) | [XXXVII](results/37-a-trio-that-never-separates), [XXVI](results/26-any-triangle-in-almost-any-triangle-out) et, à travers eux : XV, III | toute la preuve du XXXVII : le théorème KAM, le long calcul le long du mouvement stable, et le passage de quatre nombres à un vrai mouvement. Du XXVI, le théorème de Poincaré et Miranda en toute dimension | 155, dont 11 nouveaux |

## Quand chaque preuve a été vérifiée

Les machines de GitHub ont reconstruit chaque preuve Coq ci-dessous à partir des fichiers publiés. Les heures sont celles de GitHub (données ici à l'heure de Paris) : elles viennent de ses serveurs, pas de l'ordinateur de l'auteur. Chaque lien ouvre la trace publique du contrôle, avec la version exacte des fichiers contrôlés.

| Résultat | Premier contrôle réussi, terminé le | Version | Trace |
|---|---|---|---|
| [X](results/10-every-family) | 25 décembre 2026, 0 h 57 min 53 s | [`bb277b9`](https://github.com/Dubrzr/three-body-proofs/commit/bb277b9) | [journal](https://github.com/Dubrzr/three-body-proofs/actions/runs/51682418163/job/159760853265) |
| [I](results/01-nobody-is-forgotten) | 25 décembre 2026, 9 h 14 min 26 s | [`fc1a012`](https://github.com/Dubrzr/three-body-proofs/commit/fc1a012) | [journal](https://github.com/Dubrzr/three-body-proofs/actions/runs/51751414561/job/159984996952) |
| [III](results/03-a-refuted-conjecture) | 25 décembre 2026, 9 h 20 min 52 s | [`fc1a012`](https://github.com/Dubrzr/three-body-proofs/commit/fc1a012) | [journal](https://github.com/Dubrzr/three-body-proofs/actions/runs/51751414561/job/159984996970) |
| [IV](results/04-a-light-body-can-be-forgotten) | 25 décembre 2026, 9 h 20 min 52 s | [`fc1a012`](https://github.com/Dubrzr/three-body-proofs/commit/fc1a012) | [journal](https://github.com/Dubrzr/three-body-proofs/actions/runs/51751414561/job/159984996970) |
| [II](results/02-nobody-keeps-the-middle) | 25 décembre 2026, 9 h 29 min 32 s | [`fc1a012`](https://github.com/Dubrzr/three-body-proofs/commit/fc1a012) | [journal](https://github.com/Dubrzr/three-body-proofs/actions/runs/51751414561/job/159984996792) |
| [IX](results/09-dropped-at-rest) | 25 décembre 2026, 9 h 51 min 23 s | [`fc1a012`](https://github.com/Dubrzr/three-body-proofs/commit/fc1a012) | [journal](https://github.com/Dubrzr/three-body-proofs/actions/runs/51751414561/job/159984996928) |
| [VI](results/06-any-list-of-numbers) | 25 décembre 2026, 9 h 51 min 53 s | [`fc1a012`](https://github.com/Dubrzr/three-body-proofs/commit/fc1a012) | [journal](https://github.com/Dubrzr/three-body-proofs/actions/runs/51751414561/job/159984996751) |
| [XII](results/12-from-rest-to-rest) | 25 décembre 2026, 12 h 41 min 11 s | [`dbdd19c`](https://github.com/Dubrzr/three-body-proofs/commit/dbdd19c) | [journal](https://github.com/Dubrzr/three-body-proofs/actions/runs/51772403061/job/160052661271) |
| [XI](results/11-every-braid) | 25 décembre 2026, 15 h 24 min 55 s | [`dbdd19c`](https://github.com/Dubrzr/three-body-proofs/commit/dbdd19c) | [journal](https://github.com/Dubrzr/three-body-proofs/actions/runs/51772403061/job/160052661221) |
| [XIII](results/13-the-ending) | 25 décembre 2026, 23 h 15 min 43 s | [`79407d4`](https://github.com/Dubrzr/three-body-proofs/commit/79407d4) | [journal](https://github.com/Dubrzr/three-body-proofs/actions/runs/51826782127/job/160226109005) |
| [XV](results/15-seven-questions) | 26 décembre 2026, 0 h 35 min 31 s | [`1fcd0d8`](https://github.com/Dubrzr/three-body-proofs/commit/1fcd0d8) | [journal](https://github.com/Dubrzr/three-body-proofs/actions/runs/51864074765/job/160345544771) |
| [XVI](results/16-next-to-a-triple-collision) | 26 décembre 2026, 14 h 14 min 29 s | [`e22b720`](https://github.com/Dubrzr/three-body-proofs/commit/e22b720) | [journal](https://github.com/Dubrzr/three-body-proofs/actions/runs/51944812051/job/160603266792) |
| [XVII](results/17-the-longest-wait) | 26 décembre 2026, 16 h 45 min 37 s | [`1c3341a`](https://github.com/Dubrzr/three-body-proofs/commit/1c3341a) | [journal](https://github.com/Dubrzr/three-body-proofs/actions/runs/51969462805/job/160680796892) |
| [XVIII](results/18-only-one-figure-eight) | 26 décembre 2026, 20 h 36 min 32 s | [`7179fa1`](https://github.com/Dubrzr/three-body-proofs/commit/7179fa1) | [journal](https://github.com/Dubrzr/three-body-proofs/actions/runs/51996468787/job/160766373042) |
| [XIX](results/19-the-pythagorean-problem) | 26 décembre 2026, 22 h 36 min 52 s | [`92d08fe`](https://github.com/Dubrzr/three-body-proofs/commit/92d08fe) | [journal](https://github.com/Dubrzr/three-body-proofs/actions/runs/52009077757/job/160806947046) |
| [XX](results/20-any-past-any-future) | 27 décembre 2026, 0 h 11 min 37 s | [`5d1875f`](https://github.com/Dubrzr/three-body-proofs/commit/5d1875f) | [journal](https://github.com/Dubrzr/three-body-proofs/actions/runs/52022366371/job/160849441845) |
| [XXI](results/21-even-laplaces-demon) | 27 décembre 2026, 1 h 59 min 50 s | [`dca069e`](https://github.com/Dubrzr/three-body-proofs/commit/dca069e) | [journal](https://github.com/Dubrzr/three-body-proofs/actions/runs/52034186289/job/160887548875) |
| [XXII](results/22-sisters-of-the-figure-eight) | 27 décembre 2026, 6 h 37 min 16 s | [`6e28992`](https://github.com/Dubrzr/three-body-proofs/commit/6e28992) | [journal](https://github.com/Dubrzr/three-body-proofs/actions/runs/52048323305/job/160933203574) |
| [XXIII](results/23-a-visitor-that-leaves-no-trace) | 27 décembre 2026, 6 h 37 min 37 s | [`c7a8c69`](https://github.com/Dubrzr/three-body-proofs/commit/c7a8c69) | [journal](https://github.com/Dubrzr/three-body-proofs/actions/runs/52063334595/job/160981190019) |
| [XXIV](results/24-a-group-must-breathe) | 27 décembre 2026, 6 h 41 min 55 s | [`1552efa`](https://github.com/Dubrzr/three-body-proofs/commit/1552efa) | [journal](https://github.com/Dubrzr/three-body-proofs/actions/runs/52064145872/job/160983765742) |
| [XXV](results/25-any-shape-in-any-shape-out) | 27 décembre 2026, 8 h 50 min 14 s | [`fadb260`](https://github.com/Dubrzr/three-body-proofs/commit/fadb260) | [journal](https://github.com/Dubrzr/three-body-proofs/actions/runs/52076326365/job/161022472494) |
| [XXVI, poids comparables](results/26-any-triangle-in-almost-any-triangle-out) | 27 décembre 2026, 10 h 49 min 27 s | [`6c37914`](https://github.com/Dubrzr/three-body-proofs/commit/6c37914) | [journal](https://github.com/Dubrzr/three-body-proofs/actions/runs/52089627090/job/161065097433) |
| [XXVI, trois poids quelconques](results/26-any-triangle-in-almost-any-triangle-out) | 27 décembre 2026, 13 h 57 min 08 s | [`d44b088`](https://github.com/Dubrzr/three-body-proofs/commit/d44b088) | [journal](https://github.com/Dubrzr/three-body-proofs/actions/runs/52109542151/job/161129081803) |
| [XXVII](results/27-three-stars-count-the-digits-of-pi) | 27 décembre 2026, 15 h 14 min 48 s | [`84fc695`](https://github.com/Dubrzr/three-body-proofs/commit/84fc695) | [journal](https://github.com/Dubrzr/three-body-proofs/actions/runs/52117444671/job/161154247205) |
| [XXVIII](results/28-the-same-triangle-turned-as-you-like) | 27 décembre 2026, 19 h 03 min 34 s | [`771cb9d`](https://github.com/Dubrzr/three-body-proofs/commit/771cb9d) | [journal](https://github.com/Dubrzr/three-body-proofs/actions/runs/52148036710/job/161252199604) |
| [XXIX](results/29-any-triangle-in-any-triangle-out) | 28 décembre 2026, 0 h 00 min 36 s | [`b6e7d71`](https://github.com/Dubrzr/three-body-proofs/commit/b6e7d71) | [journal](https://github.com/Dubrzr/three-body-proofs/actions/runs/52183528875/job/161366351481) |
| [XXXI](results/31-through-the-mirror) | 28 décembre 2026, 3 h 33 min 30 s | [`4c21288`](https://github.com/Dubrzr/three-body-proofs/commit/4c21288) | [journal](https://github.com/Dubrzr/three-body-proofs/actions/runs/52208449959/job/161446370597) |
| [XXX](results/30-the-beginning-the-dance-and-the-end) | 28 décembre 2026, 4 h 44 min 30 s | [`24ed227`](https://github.com/Dubrzr/three-body-proofs/commit/24ed227) | [journal](https://github.com/Dubrzr/three-body-proofs/actions/runs/52193914931/job/161399814285) |
| [XXXII](results/32-the-exact-mirror) | 28 décembre 2026, 7 h 04 min 00 s | [`044636e`](https://github.com/Dubrzr/three-body-proofs/commit/044636e) | [journal](https://github.com/Dubrzr/three-body-proofs/actions/runs/52234333958/job/161529080520) |
| [XXXIII](results/33-the-grip-must-loosen) | 28 décembre 2026, 9 h 16 min 53 s | [`3626c03`](https://github.com/Dubrzr/three-body-proofs/commit/3626c03) | [journal](https://github.com/Dubrzr/three-body-proofs/actions/runs/52254372895/job/161592869600) |
| [XXXIV](results/34-only-equals-can-follow-one-another) | 28 décembre 2026, 9 h 54 min 12 s | [`acbbd99`](https://github.com/Dubrzr/three-body-proofs/commit/acbbd99) | [journal](https://github.com/Dubrzr/three-body-proofs/actions/runs/52260649185/job/161613384549) |
| [XXXV](results/35-every-dance-at-a-safe-distance) | 28 décembre 2026, 11 h 42 min 10 s | [`72e0c04`](https://github.com/Dubrzr/three-body-proofs/commit/72e0c04) | [journal](https://github.com/Dubrzr/three-body-proofs/actions/runs/52267951315/job/161637500990) |
| [XXXVI](results/36-every-dance-with-different-masses) | 28 décembre 2026, 13 h 44 min 48 s | [`de2c5a1`](https://github.com/Dubrzr/three-body-proofs/commit/de2c5a1) | [journal](https://github.com/Dubrzr/three-body-proofs/actions/runs/52294004376/job/161724230345) |
| [XXXVII](results/37-a-trio-that-never-separates) | 28 décembre 2026, 20 h 18 min 18 s | [`18a3840`](https://github.com/Dubrzr/three-body-proofs/commit/18a3840) | [journal](https://github.com/Dubrzr/three-body-proofs/actions/runs/52347878358/job/161972348786) |
| [XXXVIII](results/38-first-in-first-out) | 29 décembre 2026, 15 h 38 min 57 s | [`1e10556`](https://github.com/Dubrzr/three-body-proofs/commit/1e10556) | [journal](https://github.com/Dubrzr/three-body-proofs/actions/runs/52527021670/job/162564431586) |
| [XXXIX](results/39-a-corner-full-of-refrains) | 29 décembre 2026, 19 h 52 min 39 s | [`069423d`](https://github.com/Dubrzr/three-body-proofs/commit/069423d) | [journal](https://github.com/Dubrzr/three-body-proofs/actions/runs/52589887637/job/162728393148) |

Les mêmes contrôles sont relancés chaque fois qu'une preuve change : voir l'onglet [Actions](https://github.com/Dubrzr/three-body-proofs/actions). Les résultats V, VII et VIII ne sont pas dans ce tableau, car ils reposent sur des calculs certifiés et non sur Coq.


## Citer, réutiliser

[`CITATION.cff`](CITATION.cff) donne la référence. Le code et les preuves sont sous licence MIT, l'article, les textes et les images sous licence CC BY 4.0.
