(* L'orbite periodique en coordonnees relatives, et la matrice du passage d'un arret a l'autre pour l'equation linearisee. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool. From Bignums Require Import BigZ. From Coquelicot Require Import Coquelicot.
Require Import Num Gen1 Gen2 Gen3 Gen4 Gen5 Prog2 Pas2 Boule2 Champ2 Flot2 Flot3 Flot4 Mat2 Chaine2 Pasok2 Long2 Geo2. Import ListNotations. Open Scope R_scope.
Lemma arcB_sol x T y : arcB x T y -> exists f e, 0<e /\ 0<=T /\ solB f (-e) (T+e) /\ (forall i, (i<11)%nat -> f 0 i = x i) /\ (forall i, (i<11)%nat -> f T i = y i).
Proof. intros [T0 [z [e [e0 [S [H0 HT]]]]]]. exists (fun t i => z t i false),e. split; auto. split; auto. split. now apply sol_comp. split; intros i Hi. apply (H0 i false Hi). apply (HT i false Hi). Qed.
Lemma sol_arcB f e T x y : 0<e -> 0<=T -> solB f (-e) (T+e) -> (forall i, (i<11)%nat -> f 0 i = x i) -> (forall i, (i<11)%nat -> f T i = y i) -> arcB x T y.
Proof. intros e0 T0 S H0 HT. split; auto. exists (fun t => pe (f t) (f t)),e. split; auto. split. now apply pair_sol. split; intros i s Hi; unfold pe; destruct s; auto. Qed.
Lemma solB_inc f A B A' B' : A<=A' -> B'<=B -> solB f A B -> solB f A' B'. Proof. intros ? ? H t Ht. apply H. lra. Qed.
Lemma solV_inc f g u A B A' B' : A<=A' -> B'<=B -> solV f g u A B -> solV f g u A' B'. Proof. intros ? ? H t Ht. apply H. lra. Qed.
Lemma arcU_sol x d T y d' : arcU x d T y d' -> exists f u e, 0<e /\ 0<=T /\ solB f (-e) (T+e) /\ solV f f u (-e) (T+e) /\ (forall i, (i<11)%nat -> f 0 i = x i /\ u 0 i = d i) /\ (forall i, (i<11)%nat -> u T i = d' i).
Proof. intros [T0 [z [e [e0 [S [H0 HT]]]]]]. set (f := fun t i => z t i false). set (g := fun t i => z t i true). set (u := fun t i => z t (11+i)%nat false).
 assert (Sf: solB f (-e) (T+e)). { intros t Ht i Hi. pose proof (S t Ht i false ltac:(lia)) as Q. rewrite champ_un0 in Q by auto. exact Q. } assert (Sg: solB g (-e) (T+e)). { intros t Ht i Hi. pose proof (S t Ht i true ltac:(lia)) as Q. rewrite champ_un0 in Q by auto. exact Q. }
 assert (Su: solV f g u (-e) (T+e)). { intros t Ht i Hi. pose proof (S t Ht (11+i)%nat false ltac:(lia)) as Q. rewrite champ_un1 in Q by auto. exact Q. }
 assert (F0: forall i, (i<11)%nat -> f 0 i = x i). { intros i Hi. pose proof (H0 i false ltac:(lia)) as Q. rewrite pu_lt in Q by auto. exact Q. } assert (G0: forall i, (i<11)%nat -> g 0 i = x i). { intros i Hi. pose proof (H0 i true ltac:(lia)) as Q. rewrite pu_lt in Q by auto. exact Q. }
 assert (E: forall t, -e<t<T+e -> forall i, (i<11)%nat -> f t i = g t i) by (apply (uniB f g _ _ 0 Sf Sg); [lra|intros; now rewrite F0,G0]).
 exists f,u,e. split; auto. split; auto. split; auto. split. { intros t Ht i Hi. rewrite (L_ext2 (f t) (f t) (f t) (g t)); auto. } split.
 - intros i Hi. split; auto. pose proof (H0 (11+i)%nat false ltac:(lia)) as Q. rewrite pu_ge in Q. exact Q. - intros i Hi. pose proof (HT (11+i)%nat false ltac:(lia)) as Q. rewrite pu_ge in Q. exact Q. Qed.
Definition repos (x:vec) := forall i, (4<=i<8)%nat -> x i = 0.
Lemma trv_repos x i : repos x -> (i<11)%nat -> trv (full x) i = full x i. Proof. intros H Hi. cas i 11%nat; try lia; cbn [trv full]; rewrite ?H by lia; ring. Qed.
Section Orb.
Variables (p pT:vec)(T:R). Hypotheses (T0:0<T)(A0:arcB (full p) T (full pT))(Rp:repos p)(RT:repos pT).
Lemma retour : arcB (full pT) T (full p).
Proof. destruct (arcB_sol _ _ _ A0) as [f [e [e0 [_ [S [F0 FT]]]]]]. apply (sol_arcB (fun t => trv (f (-(t+-T)))) e); auto; try lra.
 - eapply solB_inc; [| |apply (solB_dec (fun t => trv (f (-t))) (-T) _ _ (solB_trv f _ _ S))]; lra.
 - intros i Hi. replace (-(0+-T)) with T by ring. rewrite <- (trv_repos pT i RT Hi). cas i 11%nat; try lia; cbn [trv]; rewrite ?FT by lia; reflexivity.
 - intros i Hi. replace (-(T+-T)) with 0 by ring. rewrite <- (trv_repos p i Rp Hi). cas i 11%nat; try lia; cbn [trv]; rewrite ?F0 by lia; reflexivity. Qed.
Lemma orbe : exists Q, (forall A B, solB Q A B) /\ (forall t i, (i<11)%nat -> Q (t+(T+T)) i = Q t i) /\ (forall i, (i<11)%nat -> Q 0 i = full p i) /\ (forall i, (i<11)%nat -> Q T i = full pT i) /\ (forall t i, (i<11)%nat -> Q (-t) i = trv (Q t) i).
Proof. pose proof (arc_app 11 p_base (oo o_base) opB ooB _ _ _ _ _ A0 retour) as A. destruct A as [T2 [z [e [e0 [S [Z0 ZT]]]]]]. assert (TT0: 0<T+T) by lra.
 assert (Hc: eqn 11 (z (T+T)) (z 0)) by (intros i s Hi; rewrite (Z0 i s Hi),(ZT i s Hi); reflexivity).
 set (W := Qg (T+T) z). assert (SW: forall A B, sol 11 p_base (oo o_base) W A B) by (intros A B; exact (sol_Qg 11 p_base (oo o_base) opB ooB (T+T) e z TT0 e0 S Hc A B)).
 set (Q := fun t i => W t i false). assert (SQ: forall A B, solB Q A B) by (intros; apply sol_comp; apply SW).
 assert (Q0: forall i, (i<11)%nat -> Q 0 i = full p i). { intros i Hi. unfold Q,W. rewrite (Qg_f 11 (T+T) z TT0 Hc 0 ltac:(lra) i false Hi). apply (Z0 i false Hi). }
 exists Q. split; auto. split. { intros t i Hi. exact (Qg_per 11 (T+T) z TT0 Hc t i false Hi). } split; auto. split.
 - destruct (arcB_sol _ _ _ A0) as [f [e' [e0' [_ [Sf [F0 FT]]]]]]. intros i Hi. rewrite <- FT by auto. apply (uniB Q f (-e') (T+e') 0 (SQ _ _) Sf); auto; try lra. intros j Hj. now rewrite Q0,F0.
 - intros t i Hi. assert (SR: forall A B, solB (fun t => trv (Q (-t))) A B). { intros A B. eapply solB_inc; [| |apply (solB_trv Q (-B) (-A) (SQ _ _))]; lra. }
   assert (E: forall t i, (i<11)%nat -> Q t i = trv (Q (-t)) i). { intros s j Hj. apply (uniB Q (fun t => trv (Q (-t))) (-Rabs s-1) (Rabs s+1) 0 (SQ _ _) (SR _ _)); auto. pose proof (Rabs_pos s). lra. intros k Hk. cbv beta. rewrite Ropp_0. rewrite Q0 by auto. rewrite <- (trv_repos p k Rp Hk). cas k 11%nat; try lia; cbn [trv]; rewrite ?Q0 by lia; reflexivity. pose proof (Rle_abs s). pose proof (Rle_abs (-s)). rewrite Rabs_Ropp in *. lra. }
   rewrite (E (-t) i Hi). rewrite Ropp_involutive. reflexivity. Qed.
End Orb.
Lemma choix (P:nat->vec->Prop) n : (forall j, (j<n)%nat -> exists d, P j d) -> exists D:nat->vec, forall j, (j<n)%nat -> P j (D j).
Proof. induction n as [|n IH]; intro H. exists (fun _ _ => 0). intros; lia. destruct IH as [D HD]. intros; apply H; lia. destruct (H n ltac:(lia)) as [d Hd]. exists (fun j => if Nat.eqb j n then d else D j). intros j Hj. destruct (Nat.eqb_spec j n) as [->|]; auto. apply HD. lia. Qed.
Section Mat.
Variables (p pT:vec)(T:R)(Q:R->vec)(Dc:nat->vec). Hypotheses (T0:0<T)(N0:net p)(SQ:forall A B, solB Q A B)(Q0:forall i, (i<11)%nat -> Q 0 i = full p i).
Hypothesis HD : forall j, (j<8)%nat -> arcU (full p) (ext p p (ei j)) T (full pT) (ext pT pT (Dc j)).
Definition Dm : mat := fun i j => Dc j i.
Lemma col_sol j : (j<8)%nat -> exists u e, 0<e /\ solV Q Q u (-e) (T+e) /\ (forall i, (i<11)%nat -> u 0 i = ext p p (ei j) i) /\ (forall i, (i<8)%nat -> u T i = Dc j i).
Proof. intro Hj. destruct (arcU_sol _ _ _ _ _ (HD j Hj)) as [f [u [e [e0 [_ [Sf [Su [F0 FT]]]]]]]]. exists u,e. split; auto. split; [|split].
 - apply (solV_base f Q); auto. intros t Ht i Hi. apply (uniB f Q _ _ 0 Sf (SQ _ _)); auto; try lra. intros k Hk. rewrite Q0 by auto. now apply F0. - intros i Hi. now apply F0. - intros i Hi. rewrite FT by lia. now rewrite ext_lt. Qed.
Lemma comb (a:nat->R) n : (n<=8)%nat -> exists w e, 0<e /\ solV Q Q w (-e) (T+e) /\ (forall i, (i<11)%nat -> w 0 i = som n (fun j => a j*ext p p (ei j) i)) /\ (forall i, (i<8)%nat -> w T i = som n (fun j => a j*Dc j i)).
Proof. induction n as [|n IH]; intro Hn.
 - exists (fun _ _ => 0),1. split. lra. split; [|split; reflexivity]. intros t Ht i Hi. replace (L (Q t) (Q t) (fun _ => 0) i) with 0. apply dcst. transitivity (0*L (Q t) (Q t) (fun _ => 0) i). ring. rewrite <- L_scal. apply L_ext. intros; ring.
 - destruct (IH ltac:(lia)) as [w [e1 [e1p [S1 [W0 WT]]]]]. destruct (col_sol n ltac:(lia)) as [u [e2 [e2p [S2 [U0 UT]]]]]. pose proof (Rmin_l e1 e2). pose proof (Rmin_r e1 e2). exists (fun t k => 1*w t k+a n*u t k),(Rmin e1 e2). split. now apply Rmin_pos. split; [|split].
   apply solV_lin; eapply solV_inc; [| |exact S1| | |exact S2]; lra. intros i Hi. cbn [som]. rewrite W0,U0 by auto. ring. intros i Hi. cbn [som]. rewrite WT,UT by auto. ring. Qed.
(* toute solution de l'equation linearisee passe d'un arret a l'autre par la matrice D *)
Lemma passage u : (forall A B, solV Q Q u A B) -> (forall i, (i<11)%nat -> u 0 i = ext p p (u 0) i) -> forall i, (i<8)%nat -> u T i = ap Dm (u 0) i.
Proof. intros Su U0 i Hi. destruct (comb (u 0) 8 (le_n _)) as [w [e [e0 [Sw [W0 WT]]]]]. unfold ap,Dm. transitivity (som 8 (fun j => u 0 j*Dc j i)). rewrite <- WT by auto. apply (uniV Q Q u w (-e) (T+e) 0); auto; try lra; try lia. intros k Hk. rewrite W0 by auto. rewrite <- ext_base by auto. now apply U0. cbn [som]. ring. Qed.
End Mat.
