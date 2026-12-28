(* Constantes du calcul : precision, ordres des developpements, et constantes des poids 1, 1, 1/2 en boules (l'indice l dit lequel des trois noms locaux porte le corps leger). Aucune preuve ici. *)
From Coq Require Import ZArith List Bool. From Bignums Require Import BigZ. Require Import Num SuiteM CodeM Code6M.
Local Open Scope bigZ_scope.
Definition P_ : BigZ.t := 124. Definition Sc_ : BigZ.t := 100.
(* les coefficients du mouvement *)
Definition cz_ (l:nat) (p q:pa) : BigZ.t := match l with
 | 1%nat => match p,q with A3,A3 => -3 | A3,A2 => 2 | A3,A1 => -2 | A2,A3 => 2 | A2,A2 => -3 | A2,A1 => -2 | A1,A3 => -1 | A1,A2 => -1 | A1,A1 => -4 end
 | 2%nat => match p,q with A3,A3 => -4 | A3,A2 => 1 | A3,A1 => -1 | A2,A3 => 2 | A2,A2 => -3 | A2,A1 => -2 | A1,A3 => -2 | A1,A2 => -2 | A1,A1 => -3 end
 | _ => match p,q with A3,A3 => -3 | A3,A2 => 2 | A3,A1 => -2 | A2,A3 => 1 | A2,A2 => -4 | A2,A1 => -1 | A1,A3 => -2 | A1,A2 => -2 | A1,A1 => -3 end end.
(* les constantes m1m2, m1m3, m2m3, m1m2+m2m3, m1m2+m1m3, 1/(2M), 2/(m1m2m3) *)
Definition bc (c:BigZ.t) : bo := mk Sc_ c 549755813888.
Definition un_ : BigZ.t := 21267647932558653966460912964485513216. Definition de_ : BigZ.t := 10633823966279326983230456482242756608. Definition td_ : BigZ.t := 31901471898837980949691369446728269824.
Definition ci_ : BigZ.t := 4253529586511730793292182592897102643. Definition qu_ : BigZ.t := 85070591730234615865843651857942052864.
Definition Ko_ (l:nat) : kon := match l with
 | 1%nat => Kon (bc de_) (bc de_) (bc un_) (bc td_) (bc un_) (bc ci_) (bc qu_)
 | 2%nat => Kon (bc de_) (bc un_) (bc de_) (bc un_) (bc td_) (bc ci_) (bc qu_)
 | _ => Kon (bc un_) (bc de_) (bc de_) (bc td_) (bc td_) (bc ci_) (bc qu_) end.
Definition N0_ : nat := 24%nat. Definition n10_ : BigZ.t := 75. Definition m90_ : BigZ.t := 717897987691852588770249. Definition d60_ : BigZ.t := 150.
Definition NC_ : nat := 34%nat. Definition nC10_ : BigZ.t := 105. Definition mC90_ : BigZ.t := 2503155504993241601315571986085849. Definition dC60_ : BigZ.t := 210.
Definition ND_ : nat := 42%nat. Definition nD10_ : BigZ.t := 129. Definition mD90_ : BigZ.t := 107752636643058178097424660240453423951129. Definition dD60_ : BigZ.t := 258.
Definition N_ : nat := 10%nat. Definition n1_ : BigZ.t := 33. Definition m9_ : BigZ.t := 31381059609. Definition d6_ : BigZ.t := 66.
Definition NG_ : nat := 16%nat. Definition nG1_ : BigZ.t := 51. Definition mG9_ : BigZ.t := 16677181699666569. Definition dG6_ : BigZ.t := 102.
Definition iM_ : nat := 14%nat. Definition iD_ : nat := 26%nat. Definition kc_ : BigZ.t := 10. Definition kb_ : BigZ.t := 90.
