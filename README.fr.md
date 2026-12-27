# Trois astres, une IA et vingt-sept résultats

[English](README.md) | **Français**

[![Trois astres sur leur ballet, et la suite de numéros qu'ils écrivent](page/apercu.jpg)](https://dubrzr.github.io/three-body-proofs/)

**Trois astres de même masse s'attirent. Toutes les danses qu'on peut imaginer existent-elles vraiment ?** Le mathématicien Richard Montgomery pose la question depuis plus de vingt ans. Ce dépôt contient vingt-sept résultats sur cette question et ses voisines, avec leurs preuves. Ces preuves ont été trouvées par une IA, Claude, en décembre 2026.

| Vous êtes curieux | Vous êtes mathématicien |
|---|---|
| [Jouez avec les trois astres](https://dubrzr.github.io/three-body-proofs/) | [L'article, 6 pages](results/10-every-family/paper/paper.pdf) |
| [Les vingt-sept résultats](#les-résultats), une phrase chacun | [L'énoncé en Coq](results/10-every-family/coq/AllFamilies.v), avec toutes ses définitions |
| [Ce qui est sûr, et ce qui ne l'est pas](#ce-quil-faut-savoir-avant-dy-croire) | [Le dossier du résultat principal](results/10-every-family) |
| | [Signaler une erreur](https://github.com/Dubrzr/three-body-proofs/issues) |

## Les résultats

Quand trois astres s'alignent, l'un d'eux est au milieu. En notant son numéro à chaque fois, on obtient une suite : 3, 1, 2, 3, 2… Presque tout ce qui suit parle de ces suites, pour trois masses égales et sans rotation d'ensemble.

| | En une phrase | Contrôle | Niveau |
|---|---|---|---|
| [X](results/10-every-family) | **Toutes les familles existent.** Composez une suite, trois astres peuvent la danser. | Coq | 5 |
| [III](results/03-a-refuted-conjecture) | Une danse que l'on croyait impossible existe. | Coq | 4 |
| [VI](results/06-any-list-of-numbers) | Dictez n'importe quelle liste de nombres, un mouvement la récite. | Coq | 4 |
| [VII](results/07-ever-farther-and-back) | Un astre peut partir de plus en plus loin, et toujours revenir. | calcul certifié | 4 |
| [XI](results/11-every-braid) | **Toutes les tresses existent.** Dans l'espace-temps, trois astres peuvent tracer n'importe quelle tresse à trois brins, et revenir exactement à leur place. | Coq | 4 |
| [XXVI](results/26-any-triangle-in-almost-any-triangle-out) | **N'importe quel triangle en entrée, presque n'importe quel triangle en sortie.** Trois étoiles, de masses quelconques, arrivent de l'infini, dans un plan, en dessinant le triangle que l'on veut. Elles peuvent repartir en dessinant presque n'importe quel autre triangle : elles se frôlent, deux par deux. Deux rencontres suffisent quand les masses se ressemblent. Quand une étoile est légère, elle fait du ping-pong entre les deux autres. C'est la réponse à une question de 2020, et à l'essentiel d'une autre. | Coq | 5 |
| [XXVIII](results/28-the-same-triangle-turned-as-you-like) | **Le même triangle, tourné comme on veut.** Trois étoiles, de masses quelconques, arrivent de l'infini, dans un plan, en dessinant n'importe quel triangle. Choisissez un angle, n'importe lequel. Elles peuvent repartir en dessinant le même triangle, tourné de cet angle, aussi précisément que l'on veut. Jusqu'ici, pour un triangle quelconque, on ne savait le faire qu'avec des forces plus violentes que celle de Newton. | Coq | 4 |
| [XXVII](results/27-three-stars-count-the-digits-of-pi) | **Trois étoiles comptent les décimales de π.** Une étoile légère fait la navette entre deux grosses. Le plus grand nombre de traversées pendant leur rencontre est 3, 31, 314, 3141... selon son poids. Derrière ce jeu, il y a une loi, pour n'importe quel nombre d'étoiles : pendant une rencontre, la forme du groupe change de moins d'un demi-tour. | Coq | 4 |
| [XVIII](results/18-only-one-figure-eight) | **Une seule danse en huit.** La célèbre danse sur une courbe en forme de 8, dont l'existence est démontrée depuis 2000, est unique : pour chaque période, il y en a exactement une. | Coq | 4 |
| [XXII](results/22-sisters-of-the-figure-eight) | **Le huit a une infinité de sœurs.** Trois astres de même masse peuvent se suivre sans fin sur une seule courbe fermée, sans que l'ensemble tourne sur lui-même. Le huit est l'une de ces danses. Il y en a une infinité d'autres, avec toutes les listes d'alignements de longueur impaire. | Coq | 4 |
| [XIII](results/13-the-ending) | **Pour certains départs, la fin est imprévisible.** Aussi près qu'on regarde, chacun des trois astres peut être celui qui est chassé. | Coq | 4 |
| [XXV](results/25-any-shape-in-any-shape-out) | **N'importe quel triangle en entrée, n'importe quel triangle en sortie.** Trois étoiles arrivent de l'infini en dessinant un triangle, se croisent, et repartent pour toujours en en dessinant un autre. Choisissez les deux triangles : s'ils ont deux côtés égaux, et si la troisième étoile n'est pas plus lourde que les deux jumelles, on peut toujours viser juste. | Coq | 4 |
| [XXIII](results/23-a-visitor-that-leaves-no-trace) | **Le visiteur qui ne laisse pas de trace.** Deux étoiles jumelles tournent sur un cercle parfait, et une troisième plonge au milieu. Peut-elle repartir en les laissant exactement sur le même cercle ? Si elle passe deux fois, oui, pour des masses bien choisies. Si elle ne passe qu'une fois, jamais. C'est la réponse à une question posée en mars 2026. | Coq | 3 |
| [XXI](results/21-even-laplaces-demon) | **Même le démon de Laplace ne saurait pas.** L'un des trois astres partira-t-il pour toujours ? Aucune méthode ne peut répondre à tous les coups, pas même une machine qui calcule avec tous les chiffres et peut regarder le mouvement exact à n'importe quelle date. | Coq | 3 |
| [XX](results/20-any-past-any-future) | **N'importe quel passé, n'importe quel avenir.** Quand trois astres égaux ne peuvent pas tous se séparer, il y a quatre destins possibles, et les quatre mêmes passés. Dans l'espace, les seize histoires existent toutes. | Coq | 3 |
| [XV](results/15-seven-questions) | **Lâchés sans élan, et stables.** Trois astres de masses 8, 12 et 15, lâchés de l'arrêt, reviennent s'arrêter sans fin, sans se toucher, et au premier ordre aucune petite perturbation ne grandit de façon exponentielle. C'est la réponse à l'une des sept questions posées le 18 décembre 2026. | Coq | 3 |
| [XVI](results/16-next-to-a-triple-collision) | **À côté d'une collision à trois.** Certains départs à l'arrêt font tomber trois astres égaux ensemble sur le même point. Partez juste à côté : à l'alignement suivant, puis à tous les autres, le triangle est aussi petit qu'on veut. C'est la réponse à une autre des sept questions. | Coq | 3 |
| [XVII](results/17-the-longest-wait) | **La plus longue attente.** Entre deux alignements, trois astres égaux ne se font jamais attendre plus longtemps qu'une limite, qui ne dépend que de leur énergie. Le triangle équilatéral l'atteint : on ne peut donc pas faire mieux. | Coq | 3 |
| [I](results/01-nobody-is-forgotten) | Aucun des trois ne peut éviter le milieu pour toujours. | Coq | 3 |
| [IX](results/09-dropped-at-rest) | Lâchés sans élan, ils peuvent danser, s'arrêter ensemble et recommencer, d'une infinité de façons. | Coq | 3 |
| [XII](results/12-from-rest-to-rest) | Lâchés sans élan, ils peuvent danser la famille que l'on veut, puis s'arrêter tous ensemble. | Coq | 3 |
| [II](results/02-nobody-keeps-the-middle) | Aucun ne peut garder le milieu pour lui seul, sauf peut-être le plus léger. | Coq | 2 |
| [XXIV](results/24-a-group-must-breathe) | **Rester ensemble, c'est respirer.** Des astres, aussi nombreux qu'on veut, qui restent ensemble pour toujours ne peuvent pas rester toujours serrés, ni toujours écartés : ils doivent franchir une frontière exacte entre les deux. C'est la réponse, en trois lignes, à une autre question de mars 2026. | Coq | 2 |
| [XIX](results/19-the-pythagorean-problem) | **Le problème pythagoricien.** Trois astres de masses 3, 4 et 5 sont lâchés des coins d'un triangle rectangle, un défi qui date de 1893. Le plus léger s'en va pour toujours, et aucun ne touche jamais un autre. Trois autres personnes l'ont démontré un peu plus tôt, en décembre 2026. Ici, c'est vérifié par un assistant de preuve. | Coq | 2 |
| [V](results/05-nine-more-families) | Neuf danses courtes, dont l'existence est maintenant sûre. | calcul certifié | 2 |
| [VIII](results/08-2375-catalogue-orbits) | 2 375 danses trouvées par ordinateur existent bel et bien. | calcul certifié | 2 |
| [IV](results/04-a-light-body-can-be-forgotten) | S'il est deux fois plus léger, un astre peut éviter le milieu pour toujours. | Coq | 1 |

Le niveau va de 1 à 6, où 6 mériterait un prix. C'est l'avis de l'IA, pas celui d'un spécialiste. Le numéro XIV est en préparation.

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
| **Hsiang, 1996, puis Montgomery** | **Toutes les familles (classes d'homotopie libre) existent-elles ?** | **Oui pour trois masses égales : [X](results/10-every-family).** Avec un peu de rotation, Moeckel et Montgomery l'avaient démontré [en 2014](https://arxiv.org/abs/1412.2263). Ouverte pour des masses très différentes. |
| Chenciner et Montgomery, 2000 | Y a-t-il une seule danse en huit ? | Oui : [XVIII](results/18-only-one-figure-eight), parmi tous les mouvements qui ont ses symétries et pas d'alignement en trop. C'était encore [un problème ouvert](https://msp.org/pjm/2005/219-2/pjm-v219-n2-p05-s.pdf) en 2005. En décembre 2026, Stavriianov a réglé le cas des mouvements qui [minimisent l'action](https://arxiv.org/abs/2612.12537). |
| Montgomery, 2007, puis Tsygvintsev, 2023 | Les alignements finissent toujours par venir. Au bout de combien de temps, au plus ? | Le meilleur délai possible, pour trois masses égales : [XVII](results/17-the-longest-wait). Pour toutes les masses, Tsygvintsev avait donné [un premier délai](https://arxiv.org/abs/2211.02512). |
| Montgomery, 2012 | Toutes les suites d'alignements existent-elles, doublons compris ? | Non, quelles que soient les masses : [II](results/02-nobody-keeps-the-middle). |
| Montgomery, vers 2015 | Les familles dites des paires serrées sont-elles impossibles, à masses égales ? | Non : [III](results/03-a-refuted-conjecture). |
| Montgomery, 2024 | Toutes les tresses à trois brins existent-elles ? | Oui, pour trois masses égales : [XI](results/11-every-braid). |
| Montgomery, 2024 | À énergie fixée, trois masses égales ont-elles une infinité de chorégraphies ? Suivent-elles une infinité de suites d'alignements différentes ? Même si la rotation est fixée aussi ? | Oui aux trois questions, quand l'ensemble ne tourne pas du tout : [XXII](results/22-sisters-of-the-figure-eight). |
| Montgomery, 2024 | Sans rotation, y a-t-il un mouvement périodique dans la famille où tous les alignements s'annulent ? Et une famille qui ne peut pas se passer de doublons ? | Oui et oui, pour trois masses égales. Certains mouvements lâchés de l'arrêt reviennent sur leurs pas, donc tout s'annule ([IX](results/09-dropped-at-rest)). Et la famille 12 ne peut pas se passer d'un 3, qui doit alors être doublé ([I](results/01-nobody-is-forgotten)). Combien de doublons faut-il parfois ? La question reste ouverte. |
| Duignan, Moeckel, Montgomery et Yu, 2020, puis Montgomery, 2024 | Trois astres arrivent de l'infini en dessinant un triangle, et y repartent en en dessinant un autre. Le premier étant choisi, [que peut être le second](https://arxiv.org/abs/1910.05871) ? | N'importe lequel, pour les triangles isocèles et les mouvements qui restent symétriques, quand le troisième astre n'est pas plus lourd que ses deux jumeaux : [XXV](results/25-any-shape-in-any-shape-out). Presque n'importe lequel (un ensemble ouvert et dense), pour trois masses quelconques, si l'on ne demande pas dans quelle direction pointe le dernier triangle : [XXVI](results/26-any-triangle-in-almost-any-triangle-out). Quand les deux triangles ont la même forme, on peut aussi choisir la direction, aussi précisément que l'on veut : [XXVIII](results/28-the-same-triangle-turned-as-you-like). Pour deux formes différentes, la direction reste une question ouverte. Moeckel a étudié le cas sans rotation [en février 2026](https://arxiv.org/abs/2602.17506). |
| Maderna et Venturelli, 2020 | Trois masses égales, dans un plan, peuvent-elles arriver en triangle équilatéral [et repartir en ligne droite](https://arxiv.org/abs/1908.09252) ? | Oui : [XXVI](results/26-any-triangle-in-almost-any-triangle-out). Dans l'espace aussi : [XXV](results/25-any-shape-in-any-shape-out). |
| Montgomery, mars 2026 | Une troisième étoile traverse une paire qui tourne sur un cercle. [La paire peut-elle être sur le même cercle](https://arxiv.org/abs/2603.18434) longtemps avant et longtemps après ? | Oui, pour tous les rayons, si le visiteur passe deux fois et que sa masse est bien choisie. Jamais, s'il ne passe qu'une fois : [XXIII](results/23-a-visitor-that-leaves-no-trace). Il demande aussi si le potentiel peut rester tout le temps au-dessus d'une borne donnée : cette partie est ouverte. |
| Montgomery, mars 2026 | Tout mouvement borné franchit-il [la frontière](https://arxiv.org/abs/2603.18434) où le potentiel vaut deux fois l'énergie, en valeur absolue ? | Oui, pour n'importe quel nombre d'astres, sauf s'il reste sur la frontière pour toujours : [XXIV](results/24-a-group-must-breathe). La preuve tient en trois lignes. |
| Hristov, Hristova, Montgomery et Trettel, 2026 | [Sept questions](results/15-seven-questions) sur les mouvements lâchés de l'arrêt | Quatre ont leur réponse ici, pour les masses indiquées ([IX](results/09-dropped-at-rest), [XV](results/15-seven-questions), [XVI](results/16-next-to-a-triple-collision)). Les trois autres sont ouvertes. |

La même liste, [dessinée comme une route](https://dubrzr.github.io/three-body-proofs/#chemin).

## Ce qu'il faut savoir avant d'y croire

- **Tout a été fait par une IA** : les mathématiques, les programmes, les preuves et ces textes sont de Claude (Claude Opus 5.6, Anthropic), à la demande de Julien Dubiel, qui les publie.
- **Vingt-quatre résultats sur vingt-sept sont vérifiés par Coq**, un logiciel qui refuse le moindre saut de raisonnement, à partir des équations de Newton. Les trois autres sont des calculs où chaque arrondi est compté.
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

Les mêmes contrôles sont relancés chaque fois qu'une preuve change : voir l'onglet [Actions](https://github.com/Dubrzr/three-body-proofs/actions). Les résultats V, VII et VIII ne sont pas dans ce tableau, car ils reposent sur des calculs certifiés et non sur Coq.


## Citer, réutiliser

[`CITATION.cff`](CITATION.cff) donne la référence. Le code et les preuves sont sous licence MIT, l'article, les textes et les images sous licence CC BY 4.0.
