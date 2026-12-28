(* L'application P : du depart (quatre nombres) aux quatre nombres de l'arrivee ; elle est analytique. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool FunctionalExtensionality. From Bignums Require Import BigN BigZ. From Coquelicot Require Import Coquelicot.
Require Import Num Gen1 Gen2 Gen3 Gen4 Gen5 Prog2 Pas2 Boule2 Champ2 Flot2 Flot3 Mat2 Chaine2 Pasok2 Long2 Orb2 Geo2 Nomb2 Exist2 Dep2 Etats2 Inv2 Rel2 Prog3 Jets Jets2 Champ3 Isq Struc Pas3 Pas3a Pas3b Pas3ok Chaine3 Fin3 Serie Alg Subst Subst2 An Germ FlotA FlotB Racine Arr Arr2 Arr3 Depart3 Vol Temps. Import ListNotations. Open Scope R_scope.
Lemma wi_lt Y i : (i<11)%nat -> wi Y i = Y i. Proof. intro H. unfold wi. now replace (Nat.ltb i 11) with true by (symmetry; now apply Nat.ltb_lt). Qed.
Lemma a1f_ext Y Y' : (forall i, (i<11)%nat -> Y i = Y' i) -> a1f Y = a1f Y'.
Proof. intro H. unfold a1f. rewrite !(F_ext Y Y') by (auto; lia). now rewrite !H by lia. Qed.
Lemma wi_ext Y Y' i : (forall i, (i<11)%nat -> Y i = Y' i) -> (i<13)%nat -> wi Y i = wi Y' i.
Proof. intros H Hi. unfold wi. destruct (Nat.ltb_spec i 11). now apply H. rewrite (a1f_ext Y Y' H). unfold sgf. now rewrite !H by lia. Qed.
Lemma out_ext y y' j : (forall i, (i<11)%nat -> y i = y' i) -> out y j = out y' j. Proof. intro H. unfold out. destruct j as [|[|[|j]]]; now rewrite !H by lia. Qed.
Ltac anp H := repeat first [apply An_cst|apply H; lia|apply An_mult|apply An_minus|apply An_plus].
Lemma An_F (y:vec->vec) i : (forall i, (i<11)%nat -> An (fun X => y X i)) -> (i<8)%nat -> An (fun X => F (y X) i).
Proof. intros H Hi. cas i 8%nat; try lia; cbn [F]; unfold Fa_,Fb_,facR,X1,Y1,G3,G2,G1,q3,q2,q1; anp H. Qed.
Section C.
Variables (Q:R->vec)(T:R)(p pT:vec). Hypothesis O : orbite etat_0 Q T p pT. Hypothesis Ap : 0<a1f (full pT).
Definition bas : vec := wi (full pT).
Lemma bas12 : bas 12%nat = 0. Proof. unfold bas,wi. cbn [Nat.ltb Nat.leb Nat.eqb]. pose proof (oRT _ _ _ _ _ O) as H. unfold sgf. rewrite !full_lt by lia. rewrite (H 6%nat),(H 7%nat) by lia. field. Qed.
Theorem arrivee : exists r (z:vec->R->vec) (y:vec->vec) (w:vec->R->vec) (b:vec->vec) eta e', 0<r /\ 0<eta /\ 0<e' /\
 (forall i, (i<11)%nat -> An (fun X => y X i)) /\ (forall i, (i<11)%nat -> y z0 i = full pT i) /\ (forall i, (i<13)%nat -> An (fun X => b X i)) /\ (forall i, (i<13)%nat -> b z0 i = bas i) /\
 forall X, bv X r -> (solB (z X) (-eta) (T+eta) /\ (forall i, (i<11)%nat -> z X 0 i = full (st p X) i) /\ (forall i, (i<11)%nat -> z X T i = y X i) /\ forall u i, 0<=u<=T -> (i<11)%nat -> Rabs (z X u i-Q u i)<=1) /\
  (forall t, -e'<t<31/32+e' -> forall i, (i<13)%nat -> is_derive (fun t => w X t i) t (cfin (w X t) i)) /\ (forall i, (i<13)%nat -> w X 0 i = wi (y X) i) /\ (forall i, (i<13)%nat -> w X (31/32) i = b X i) /\ (forall u i, 0<=u<=31/32 -> (i<13)%nat -> Rabs (w X u i-bas i)<=1).
Proof. destruct (vol Q T p pT O 1 Rlt_0_1) as [r1 [z [y [eta [r1p [e0 [Hy [Hy0 H]]]]]]]].
 assert (HF: forall i, (i<8)%nat -> An (fun X => F (y X) i)) by (intros i Hi; now apply An_F).
 assert (Ha: An (fun X => a1f (y X))). { unfold a1f. apply An_plus; [apply An_plus; apply An_mult; apply Hy; lia|apply An_plus; apply An_mult; try (apply Hy; lia); apply HF; lia]. }
 assert (P0: 0<a1f (y z0)) by (rewrite (a1f_ext (y z0) (full pT)); auto).
 assert (Hw: forall i, (i<13)%nat -> An (fun X => wi (y X) i)). { intros i Hi. unfold wi. destruct (Nat.ltb_spec i 11). now apply Hy. destruct (Nat.eqb i 11). apply An_mult; now apply An_isq. destruct (Nat.eqb i 12); [|apply An_cst]. unfold sgf,Rdiv. apply An_mult; [|apply An_cst]. apply An_mult. apply An_cst. apply An_plus; apply An_mult; apply Hy; lia. }
 destruct (flot_an 13 p_fin (oo o_fin) op_fin oo_fin (fun t i _ => bas i) (31/32) 1 (fun X i _ => wi (y X) i) 1) as [r2 [w [b [e' [r2p [e1 [Hb [Hb0 H2]]]]]]]]; auto; try lra.
 - intros t Ht i s Hi. rewrite ch_fin by auto. replace (cfin (fun k => bas k) i) with 0. apply (is_derive_const (V:=R_NormedModule)). unfold cfin. pose proof bas12 as B. change ((fun k => bas k) 12%nat) with (bas 12%nat). rewrite B. destruct (Nat.ltb i 11). ring. destruct (Nat.eqb i 11); ring.
 - intros i s Hi. now apply Hw.
 - intros i s Hi. unfold bas. now apply wi_ext.
 - exists (Rmin r1 r2),z,y,(fun X t i => w X t i false),(fun X i => b X i false),eta,e'. split. now apply Rmin_glb_lt. split; auto. split; auto. split; auto. split; auto. split. intros i Hi. now apply Hb. split. intros i Hi. exact (Hb0 i false Hi).
   intros X B. assert (B1: bv X r1) by (apply (bv_le X (Rmin r1 r2)); auto; apply Rmin_l). assert (B2: bv X r2) by (apply (bv_le X (Rmin r1 r2)); auto; apply Rmin_r). split. now apply H. destruct (H2 X B2) as [a1 [a2 [a3 a4]]].
   split; [|split; [|split]]. + intros t Ht i Hi. pose proof (a1 t Ht i false Hi) as D. rewrite ch_fin in D by auto. exact D. + intros i Hi. exact (a2 i false Hi). + intros i Hi. exact (a3 i false Hi). + intros u i Hu Hi. exact (a4 u i false Hu Hi). Qed.
End C.
