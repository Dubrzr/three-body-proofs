(* Resultat XXXV. Les marges communes, avec les boites de vols des resultats VI, IX et X. *)
From Coq Require Import Reals ZArith Lra Lia List Bool Arith. From Coquelicot Require Import Coquelicot.
Require Import Mouvement2 Perm2 Final2 Suites2 Enum.
Require Import Suite Arc Sym Ballet Code6 Depart6 Vol6 Appli6 Norm6 Forme6 Vols6 Point6 Real9 Chemin9 Atlas9 Miroir10 Boucle10 Reseau10 Tour10 Reduit10 Infini10 Figures10 Atlas10 Familles10 Lien6 Blocs38 Palin38 Voisin38 Local38 Continu38 Eventail38 Sur38.
Import ListNotations. Open Scope R_scope.
Notation VS := (V kP9 kF9 kY kZ nP nF nY nZ bs).
Lemma VS_W a : VS a = W_ a. Proof. reflexivity. Qed.
Lemma VS_0 a : lettre a -> VS a<>[]. Proof. intros [->|[->| ->]]; rewrite VS_W; vm_compute; discriminate. Qed.
Theorem marges_communes : exists k C, 0<k /\ 0<C /\ (forall u, u<>[] -> Nat.even (length u) = true -> (forall a, In a u -> lettre a) -> periodique kP9 kF9 kY kZ nP nF nY nZ bs k C u) /\ forall U, mots U -> infinie kP9 kF9 kY kZ nP nF nY nZ tm9 bs k C U.
Proof. destruct atlas9 as [NP [NF [NB [TP [TF [TB [HP [HF [HB _]]]]]]]]]. destruct atlasY as [NY [TY HY]]. destruct atlasZ as [NZ [TZ HZ]].
 exact (tout kP9 kF9 kY kZ nP nF nY nZ cP9 cF9 cY cZ NP NF NY NZ NB TP TF TY TZ TB tm9 tm9_0 HP HF HB HY HZ eq_refl eq_refl eq_refl S0 S1 SY SZ (fun i => contc_carte _ _) (fun i => contc_carte _ _) (fun i => contc_carte _ _) (fun i => contc_carte _ _)
  bs VS_0 (fun a Ha => proj1 (fin38 a Ha)) (fun a Ha => proj2 (fin38 a Ha)) pas_de_centre). Qed.
Lemma mots_red u : u<>[] -> (forall a, In a u -> lettre a) -> se_reduit (concat (map VS u)) u.
Proof. intros u0 Lu. exact (se_reduit_concat VS f_ lettre mots38 u u0 Lu). Qed.
Print Assumptions marges_communes.
