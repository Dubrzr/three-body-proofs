# Trois astres, une IA et quarante résultats

[English](README.md) | **Français**

[![Trois astres sur leur ballet, et la suite de numéros qu'ils écrivent](page/apercu.jpg)](https://dubrzr.github.io/three-body-proofs/)

**Trois astres de même masse s'attirent. Toutes les danses qu'on peut imaginer existent-elles vraiment ?** Le mathématicien Richard Montgomery pose la question depuis plus de vingt ans. Ce dépôt contient quarante résultats sur cette question et ses voisines, avec leurs preuves. Ces preuves ont été trouvées par une IA, Claude, en décembre 2026.

- **Curieux ?** [Des films sans formules](https://dubrzr.github.io/three-body-proofs/), [une simulation à toucher](https://dubrzr.github.io/three-body-proofs/three-body-problem-simulation/), et une réponse courte : [le problème à trois corps est-il résolu ?](https://dubrzr.github.io/three-body-proofs/is-the-three-body-problem-solved/) (en anglais)
- **Mathématicien ?** [L'article principal, 6 pages](results/10-every-family/paper/paper.pdf), [son énoncé en Coq](results/10-every-family/coq/AllFamilies.v), et [treize papiers courts, faits pour être lus sans ouvrir le code](https://dubrzr.github.io/three-body-proofs/papers/) (en anglais). [Signaler une erreur](https://github.com/Dubrzr/three-body-proofs/issues).

## Les résultats

Quand trois astres s'alignent, l'un d'eux est au milieu. En notant son numéro à chaque fois, on obtient une suite : 3, 1, 2, 3, 2… Presque tout ce qui suit parle de ces suites, pour trois masses égales et sans rotation d'ensemble.

La dernière colonne donne la date du premier contrôle par Coq, sur les machines de GitHub, à l'heure de Paris. Le lien ouvre le journal.

| | Ce qui est prouvé | Niveau | Vérifié |
|---|---|---|---|
| [X](results/10-every-family) | **Toutes les danses existent.** Composez n'importe quelle suite d'alignements : trois étoiles égales savent la danser. *Question : Hsiang, 1996, puis Montgomery.* [Papier, 6 pages](results/10-every-family/paper/paper.pdf) | 5 | [25 déc., 0 h 57](https://github.com/Dubrzr/three-body-proofs/actions/runs/51682418163/job/159760853265) |
| [XXVI](results/26-any-triangle-in-almost-any-triangle-out) | **N'importe quel triangle en entrée, presque n'importe quel triangle en sortie.** Masses quelconques. Les étoiles arrivent de l'infini en dessinant un triangle, et repartent en dessinant presque n'importe quel autre. *Question : Duignan, Moeckel, Montgomery et Yu, 2020, pour les formes.* [Papier, 4 pages](results/26-any-triangle-in-almost-any-triangle-out/paper/triangles.pdf) | 5 | [27 déc., 13 h 57](https://github.com/Dubrzr/three-body-proofs/actions/runs/52109542151/job/161129081803) |
| [XXIX](results/29-any-triangle-in-any-triangle-out) | **Vous choisissez les deux triangles.** Masses égales : de n'importe quel triangle à n'importe quel autre, forme et direction, s'ils tournent dans le même sens. *Question : la même, pour des masses égales.* [Papier, 3 pages](results/29-any-triangle-in-any-triangle-out/paper/anypair.pdf) | 5 | [28 déc., 0 h 00](https://github.com/Dubrzr/three-body-proofs/actions/runs/52183528875/job/161366351481) |
| [III](results/03-a-refuted-conjecture) | **Une danse que l'on croyait impossible.** Ses alignements se réduisent à 2, 3, 2, 3 et ainsi de suite. On conjecturait qu'aucun mouvement n'y arrive. *Question : Montgomery, vers 2015.* | 4 | [25 déc., 9 h 20](https://github.com/Dubrzr/three-body-proofs/actions/runs/51751414561/job/159984996970) |
| [VI](results/06-any-list-of-numbers) | **Réciter n'importe quel nombre.** Dictez n'importe quelle liste de nombres, un mouvement la récite. | 4 | [25 déc., 9 h 51](https://github.com/Dubrzr/three-body-proofs/actions/runs/51751414561/job/159984996751) |
| [VII](results/07-ever-farther-and-back) | **Partir toujours plus loin, et toujours revenir.** Une étoile peut partir de plus en plus loin, sans limite, et revenir à chaque fois. *Question : Chazy, 1922.* | 4 | calcul certifié |
| [XI](results/11-every-braid) | **Toutes les tresses existent.** Au fil du temps, trois étoiles égales peuvent tracer n'importe quelle tresse à trois brins. *Question : Montgomery, 2024.* [Papier, 4 pages](results/11-every-braid/paper/braids.pdf) | 4 | [25 déc., 15 h 24](https://github.com/Dubrzr/three-body-proofs/actions/runs/51772403061/job/160052661221) |
| [XL](results/40-from-big-bang-to-big-crunch) | **Du Big Bang au Big Crunch.** Trois étoiles égales jaillissent d'un même point, dansent la danse de votre choix, puis retombent ensemble sur un même point. *Question : Montgomery, 2012, pour des masses égales, une fois les doublons effacés.* [Papier, 3 pages](results/40-from-big-bang-to-big-crunch/paper/bigbang.pdf) | 4 | [30 déc., 13 h 29](https://github.com/Dubrzr/three-body-proofs/actions/runs/52738821114/job/163226590186) |
| [XXXVII](results/37-a-trio-that-never-separates) | **Le trio qui ne se sépare jamais.** Masses 8, 12, 15, lâchées sans élan : toute une zone de départs où personne ne part jamais. *Question : Hristov, Hristova, Montgomery et Trettel, 2026, n° 4.* | 4 | [28 déc., 20 h 18](https://github.com/Dubrzr/three-body-proofs/actions/runs/52347878358/job/161972348786) |
| [XXXVI](results/36-every-dance-with-different-masses) | **Toutes les danses, même avec une étoile plus légère.** Comme dans le X, pour les masses 1, 1 et 1/2, et pour toutes celles qui en sont proches. | 4 | [28 déc., 13 h 44](https://github.com/Dubrzr/three-body-proofs/actions/runs/52294004376/job/161724230345) |
| [XXXII](results/32-the-exact-mirror) | **Le miroir exact.** Masses quelconques : les étoiles repartent vers l'image de leur triangle dans un miroir, exactement. | 4 | [28 déc., 7 h 04](https://github.com/Dubrzr/three-body-proofs/actions/runs/52234333958/job/161529080520) |
| [XXXI](results/31-through-the-mirror) | **De l'autre côté du miroir.** Masses égales, triangles qui tournent en sens contraires : 97 paires sur 100 sont possibles. | 4 | [28 déc., 3 h 33](https://github.com/Dubrzr/three-body-proofs/actions/runs/52208449959/job/161446370597) |
| [XXVIII](results/28-the-same-triangle-turned-as-you-like) | **Le même triangle, tourné comme on veut.** Masses quelconques : les étoiles repartent en dessinant le même triangle, tourné de l'angle de votre choix. | 4 | [27 déc., 19 h 03](https://github.com/Dubrzr/three-body-proofs/actions/runs/52148036710/job/161252199604) |
| [XXVII](results/27-three-stars-count-the-digits-of-pi) | **Trois étoiles comptent les décimales de π.** Une étoile légère fait la navette entre deux grosses 3, 31, 314, 3141 fois, selon son poids. | 4 | [27 déc., 15 h 14](https://github.com/Dubrzr/three-body-proofs/actions/runs/52117444671/job/161154247205) |
| [XVIII](results/18-only-one-figure-eight) | **Une seule danse en huit.** La célèbre danse sur une courbe en forme de 8, connue depuis 2000, est seule de son espèce. *Question : Chenciner et Montgomery, 2000.* [Papier, 5 pages](results/18-only-one-figure-eight/paper/only-one-figure-eight.pdf) | 4 | [26 déc., 20 h 36](https://github.com/Dubrzr/three-body-proofs/actions/runs/51996468787/job/160766373042) |
| [XXII](results/22-sisters-of-the-figure-eight) | **Le huit a une infinité de sœurs.** Une infinité de danses où trois étoiles égales se suivent sur une même courbe, sans rotation d'ensemble. *Question : Montgomery, 2024.* [Papier, 3 pages](results/22-sisters-of-the-figure-eight/paper/sisters-of-the-figure-eight.pdf) | 4 | [27 déc., 6 h 37](https://github.com/Dubrzr/three-body-proofs/actions/runs/52048323305/job/160933203574) |
| [XXX](results/30-the-beginning-the-dance-and-the-end) | **Vous choisissez toute l'histoire.** Choisissez l'étoile qui arrive, la danse, et l'étoile qui repart pour toujours. | 4 | [28 déc., 4 h 44](https://github.com/Dubrzr/three-body-proofs/actions/runs/52193914931/job/161399814285) |
| [XIII](results/13-the-ending) | **Une fin impossible à deviner.** Aussi près qu'on regarde, chacune des trois étoiles peut être celle qui est chassée. *Question : Birkhoff, 1927, en partie.* | 4 | [25 déc., 23 h 15](https://github.com/Dubrzr/three-body-proofs/actions/runs/51826782127/job/160226109005) |
| [XXV](results/25-any-shape-in-any-shape-out) | **N'importe quel triangle en entrée, n'importe quel triangle en sortie.** Dans l'espace, avec deux jumelles : de n'importe quel triangle isocèle à n'importe quel autre. | 4 | [27 déc., 8 h 50](https://github.com/Dubrzr/three-body-proofs/actions/runs/52076326365/job/161022472494) |
| [XXXV](results/35-every-dance-at-a-safe-distance) | **Toutes les danses, sans jamais se frôler.** Toutes les danses du X, avec une distance minimale et une vitesse minimale fixées d'avance. *Question : Montgomery, 2026.* | 3 | [28 déc., 11 h 42](https://github.com/Dubrzr/three-body-proofs/actions/runs/52267951315/job/161637500990) |
| [XXXIV](results/34-only-equals-can-follow-one-another) | **On ne se suit qu'entre égales.** Si trois étoiles suivent la même route avec le même horaire, elles ont le même poids. *Question : Chenciner, 2001, puis Tibboel, 2020.* [Papier, 2 pages](results/34-only-equals-can-follow-one-another/paper/follow.pdf) | 3 | [28 déc., 9 h 54](https://github.com/Dubrzr/three-body-proofs/actions/runs/52260649185/job/161613384549) |
| [XXIII](results/23-a-visitor-that-leaves-no-trace) | **Le visiteur qui ne laisse pas de trace.** Une étoile traverse deux jumelles qui tournent sur un cercle, et les laisse sur le même cercle. *Question : Montgomery, 2026.* | 3 | [27 déc., 6 h 37](https://github.com/Dubrzr/three-body-proofs/actions/runs/52063334595/job/160981190019) |
| [XXXIII](results/33-the-grip-must-loosen) | **L'étreinte se relâche.** Pendant une telle visite, les trois étoiles doivent se desserrer, au moins un instant. *Question : Montgomery, 2026.* | 3 | [28 déc., 9 h 16](https://github.com/Dubrzr/three-body-proofs/actions/runs/52254372895/job/161592869600) |
| [XXI](results/21-even-laplaces-demon) | **Même le démon de Laplace ne saurait pas.** L'une des étoiles partira-t-elle ? Aucune méthode ne peut répondre à tous les coups, même avec des nombres exacts. | 3 | [27 déc., 1 h 59](https://github.com/Dubrzr/three-body-proofs/actions/runs/52034186289/job/160887548875) |
| [XX](results/20-any-past-any-future) | **N'importe quel passé, n'importe quel avenir.** Dans l'espace, les quatre passés possibles et les quatre avenirs possibles se combinent de toutes les façons. *Question : Chazy, 1922.* | 3 | [27 déc., 0 h 11](https://github.com/Dubrzr/three-body-proofs/actions/runs/52022366371/job/160849441845) |
| [XV](results/15-seven-questions) | **Une danse qui résiste.** Masses 8, 12, 15 : lâchées sans élan, elles s'arrêtent et recommencent sans fin, et le mouvement est stable au premier ordre. *Question : Hristov, Hristova, Montgomery et Trettel, 2026, n° 2.* [Papier, 7 pages](results/15-seven-questions/paper/seven-questions.pdf) | 3 | [26 déc., 0 h 35](https://github.com/Dubrzr/three-body-proofs/actions/runs/51864074765/job/160345544771) |
| [XXXIX](results/39-a-corner-full-of-refrains) | **Un coin rempli de refrains.** Mêmes masses : les départs dont le mouvement se répète, avec leurs limites, remplissent une surface. *Question : les mêmes, n° 5.* | 3 | [29 déc., 19 h 52](https://github.com/Dubrzr/three-body-proofs/actions/runs/52589887637/job/162728393148) |
| [XXXVIII](results/38-first-in-first-out) | **Première entrée, première sortie.** Étoiles égales lâchées sans élan : après les alignements a, b, c, b vient toujours a. *Question : les mêmes, n° 6.* | 3 | [29 déc., 15 h 38](https://github.com/Dubrzr/three-body-proofs/actions/runs/52527021670/job/162564431586) |
| [XVI](results/16-next-to-a-triple-collision) | **À deux doigts du choc.** Juste à côté d'un choc à trois, il reste de l'ordre, à tous les alignements. *Question : les mêmes, n° 7.* | 3 | [26 déc., 14 h 14](https://github.com/Dubrzr/three-body-proofs/actions/runs/51944812051/job/160603266792) |
| [XVII](results/17-the-longest-wait) | **L'attente a une limite.** Entre deux alignements, trois étoiles égales n'attendent jamais plus longtemps qu'une limite connue. *Question : Montgomery, 2007, puis Tsygvintsev, 2023.* | 3 | [26 déc., 16 h 45](https://github.com/Dubrzr/three-body-proofs/actions/runs/51969462805/job/160680796892) |
| [I](results/01-nobody-is-forgotten) | **Chacune passe au milieu.** Aucune de trois étoiles égales ne peut éviter le milieu pour toujours. [Papier, 3 pages](results/01-nobody-is-forgotten/paper/paper.pdf) | 3 | [25 déc., 9 h 14](https://github.com/Dubrzr/three-body-proofs/actions/runs/51751414561/job/159984996952) |
| [IX](results/09-dropped-at-rest) | **Elles s'arrêtent toutes en même temps.** Lâchées sans élan, trois étoiles égales peuvent danser, s'arrêter ensemble et recommencer, d'une infinité de façons. *Question : Hristov, Hristova, Montgomery et Trettel, 2026, n° 1 et 3.* | 3 | [25 déc., 9 h 51](https://github.com/Dubrzr/three-body-proofs/actions/runs/51751414561/job/159984996928) |
| [XII](results/12-from-rest-to-rest) | **Choisir la danse, sans pousser.** Lâchées sans élan, trois étoiles égales peuvent danser la danse de votre choix, puis s'arrêter ensemble. [Papier, 4 pages](results/12-from-rest-to-rest/paper/brake.pdf) | 3 | [25 déc., 12 h 41](https://github.com/Dubrzr/three-body-proofs/actions/runs/51772403061/job/160052661271) |
| [XLI](results/41-a-perfect-ring-or-none) | **Un anneau parfait, ou rien.** Des masses sur un cercle ne tournent d'un bloc que si elles sont égales et bien réparties. Chih-Yao Wu l'a démontré le premier, en octobre 2026. Une preuve plus courte, vérifiée par Coq. *Question : Chenciner, 2004.* [Papier, 3 pages](results/41-a-perfect-ring-or-none/paper/ring.pdf) | 3 | [30 déc., 12 h 32](https://github.com/Dubrzr/three-body-proofs/actions/runs/52740999837/job/163233909163) |
| [II](results/02-nobody-keeps-the-middle) | **Personne ne garde le milieu.** Aucune ne peut garder le milieu pour elle seule, sauf peut-être la plus légère. *Question : Montgomery, 2012.* | 2 | [25 déc., 9 h 29](https://github.com/Dubrzr/three-body-proofs/actions/runs/51751414561/job/159984996792) |
| [XXIV](results/24-a-group-must-breathe) | **Rester ensemble, c'est respirer.** Des étoiles, aussi nombreuses qu'on veut, qui restent ensemble ne sont ni toujours serrées, ni toujours écartées. *Question : Montgomery, 2026.* [Papier, 1 page](results/24-a-group-must-breathe/paper/crossing.pdf) | 2 | [27 déc., 6 h 41](https://github.com/Dubrzr/three-body-proofs/actions/runs/52064145872/job/160983765742) |
| [XIX](results/19-the-pythagorean-problem) | **Lâchées d'un triangle rectangle.** Masses 3, 4, 5 : la plus légère s'en va pour toujours. D'autres l'ont prouvé en décembre 2026, Coq le contrôle ici. *Question : Meissel, 1893, puis Burrau, 1913.* | 2 | [26 déc., 22 h 36](https://github.com/Dubrzr/three-body-proofs/actions/runs/52009077757/job/160806947046) |
| [V](results/05-nine-more-families) | **Neuf danses dont on est enfin sûr.** Neuf familles courtes, qui contiennent maintenant à coup sûr un mouvement. | 2 | calcul certifié |
| [VIII](results/08-2375-catalogue-orbits) | **2 375 danses vérifiées une par une.** Des ordinateurs les avaient trouvées. Elles existent bel et bien. | 2 | calcul certifié |
| [IV](results/04-a-light-body-can-be-forgotten) | **Une étoile légère peut se cacher.** Une étoile deux fois plus légère que les autres peut éviter le milieu pour toujours. | 1 | [25 déc., 9 h 20](https://github.com/Dubrzr/three-body-proofs/actions/runs/51751414561/job/159984996970) |

Le niveau va de 1 à 6, où 6 mériterait un prix. C'est l'avis de l'IA, pas celui d'un spécialiste. Le numéro XIV est gardé pour un travail qui n'est pas fini.

**Pour aller plus loin.** [Les questions, et où elles en sont](QUESTIONS.fr.md), de Poincaré à 2026. [Ce que chaque preuve emprunte aux autres, et quand chacune a été vérifiée, à la seconde près](CHECKS.fr.md).

## Ce qu'il faut savoir avant d'y croire

- **Tout a été fait par une IA** : les mathématiques, les programmes, les preuves et ces textes sont de Claude (Claude Opus 5.6, Anthropic), dans un projet lancé et dirigé par Julien Dubiel, qui les publie.
- **Trente-sept résultats sur quarante sont vérifiés par Coq**, un logiciel qui refuse le moindre saut de raisonnement, à partir des équations de Newton. Les trois autres sont des calculs où chaque arrondi est compté.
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

## Citer, réutiliser

[`CITATION.cff`](CITATION.cff) donne la référence. Le code et les preuves sont sous licence MIT, l'article, les textes et les images sous licence CC BY 4.0.
