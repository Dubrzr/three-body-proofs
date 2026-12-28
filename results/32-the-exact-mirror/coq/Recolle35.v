(* Recoller tous les mouvements de Newton issus du meme etat en un seul, jusqu'a l'heure limite. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool Classical. From Coquelicot Require Import Coquelicot.
Require Import Gen1 Gen2 Gen5 Local Flot FlotH Prog26 Outil26 Flot26 Base30 Chaine30 Flot30 Conv30 Etat30 Taille30 Limite30 Voisin30 Donnee30 Vol30 Infini30 Toujours30 Monde35 Refl35. Import ListNotations. Open Scope R_scope.
Section C.
Variables m1 m2 m3 : R. Hypotheses (M1 : 0<m1) (M2 : 0<m2) (M3 : 0<m3).
Notation nw := (nw m1 m2 m3). Notation ac := (acc m1 m2 m3 0). Notation Kq := (Kq m1 m2 m3). Notation Uu := (Uu m1 m2 m3).
Lemma ac_e4 x y : ext4 x y -> ext4 (ac x) (ac y).
Proof. intro H. destruct (s_ext 0 x y H) as [_ [_ e0]]. destruct (s_ext 1 x y H) as [_ [_ e1]]. destruct (s_ext 2 x y H) as [_ [_ e2]]. intros i Hi. unfold acc. rewrite e0,e1,e2,!H by lia. reflexivity. Qed.
Lemma nw_ext X V X' V' A B : nw X V A B -> (forall t, A<t<B -> ext4 (X' t) (X t) /\ ext4 (V' t) (V t)) -> nw X' V' A B.
Proof. intros H E t Ht. destruct (H t Ht) as [Dx [Dv Ps]]. assert (L: locally t (fun u => A<u<B)). { apply (open_and (fun u => A<u) (fun u => u<B)). apply open_gt. apply open_lt. exact Ht. }
 split; [|split].
 - intros i Hi. rewrite (proj2 (E t Ht) i Hi). apply (is_derive_ext_loc (fun t => X t i)). apply (filter_imp (fun u => A<u<B)); auto. intros u Hu. symmetry. now apply (proj1 (E u Hu)). now apply Dx.
 - intros i Hi. rewrite (ac_e4 _ _ (proj1 (E t Ht)) i Hi). apply (is_derive_ext_loc (fun t => V t i)). apply (filter_imp (fun u => A<u<B)); auto. intros u Hu. symmetry. now apply (proj2 (E u Hu)). now apply Dv.
 - intros e He. destruct (s_ext e _ _ (proj1 (E t Ht))) as [_ [_ ->]]. now apply Ps. Qed.
Definition init (X V:R->vec) (x v:vec) := forall i, (i<4)%nat -> X 0 i = x i /\ V 0 i = v i.
Lemma nw_deux X V X' V' x v A B A' B' : nw X V A B -> nw X' V' A' B' -> A<0<B -> A'<0<B' -> init X V x v -> init X' V' x v -> forall t, 0<=t<B -> t<B' -> ext4 (X t) (X' t) /\ ext4 (V t) (V' t).
Proof. intros H H' HA HA' I I' t Ht Ht'. pose proof (Rmax_l A A') as a1. pose proof (Rmax_r A A') as a2. pose proof (Rmin_l B B') as b1. pose proof (Rmin_r B B') as b2. assert (L: Rmax A A'<0) by (apply Rmax_lub_lt; lra). assert (U: t<Rmin B B') by (apply Rmin_glb_lt; lra). apply (nw_u m1 m2 m3 X V X' V' (Rmax A A') (Rmin B B') 0); try lra.
 apply (nw_inc m1 m2 m3 X V A B); auto. apply (nw_inc m1 m2 m3 X' V' A' B'); auto. intros i Hi. destruct (I i Hi) as [-> _]. now destruct (I' i Hi) as [-> _]. intros i Hi. destruct (I i Hi) as [_ ->]. now destruct (I' i Hi) as [_ ->]. Qed.
Theorem recolle x v Te : 0<Te -> (forall B, 0<B<Te -> exists X V a, 0<a /\ nw X V (-a) B /\ init X V x v) ->
 exists X V, nw X V 0 Te /\ forall X' V' A B, nw X' V' A B -> A<0<B -> init X' V' x v -> forall t, 0<=t<B -> t<Te -> ext4 (X t) (X' t) /\ ext4 (V t) (V' t).
Proof. intros T0 Ex. set (phi := fun t i y => exists X V a B, 0<a /\ t<B /\ nw X V (-a) B /\ init X V x v /\ y = X t i). set (psi := fun t i y => exists X V a B, 0<a /\ t<B /\ nw X V (-a) B /\ init X V x v /\ y = V t i). set (F := fun t i => iota (phi t i)). set (G := fun t i => iota (psi t i)).
 assert (U1: forall t i, 0<=t -> (i<4)%nat -> forall y y', phi t i y -> phi t i y' -> y = y'). { intros t i Ht Hi y y' [X [V [a [B [a0 [tB [H [I ->]]]]]]]] [X' [V' [a' [B' [a0' [tB' [H' [I' ->]]]]]]]]. destruct (nw_deux X V X' V' x v (-a) B (-a') B' H H' ltac:(lra) ltac:(lra) I I' t ltac:(lra) ltac:(lra)) as [q1 q2]. now apply q1. }
 assert (U2: forall t i, 0<=t -> (i<4)%nat -> forall y y', psi t i y -> psi t i y' -> y = y'). { intros t i Ht Hi y y' [X [V [a [B [a0 [tB [H [I ->]]]]]]]] [X' [V' [a' [B' [a0' [tB' [H' [I' ->]]]]]]]]. destruct (nw_deux X V X' V' x v (-a) B (-a') B' H H' ltac:(lra) ltac:(lra) I I' t ltac:(lra) ltac:(lra)) as [q1 q2]. now apply q2. }
 assert (Q: forall X' V' A B, nw X' V' A B -> A<0<B -> init X' V' x v -> forall t, 0<=t<B -> t<Te -> ext4 (F t) (X' t) /\ ext4 (G t) (V' t)).
 { intros X' V' A B H AB I t Ht Hte. assert (H': nw X' V' (- -A) B) by (now rewrite Ropp_involutive). assert (P1: forall i, phi t i (X' t i)) by (intro i; exists X',V',(-A),B; split; [lra|]; split; [lra|]; split; [exact H'|]; split; [exact I|reflexivity]). assert (P2: forall i, psi t i (V' t i)) by (intro i; exists X',V',(-A),B; split; [lra|]; split; [lra|]; split; [exact H'|]; split; [exact I|reflexivity]).
   split; intros i Hi.
   - apply (U1 t i ltac:(lra) Hi); auto. change (phi t i (iota (phi t i))). apply (iota_correct (V:=R_CompleteNormedModule) (phi t i)). exists (X' t i). split; auto. intros y Hy. now apply (U1 t i ltac:(lra) Hi).
   - apply (U2 t i ltac:(lra) Hi); auto. change (psi t i (iota (psi t i))). apply (iota_correct (V:=R_CompleteNormedModule) (psi t i)). exists (V' t i). split; auto. intros y Hy. now apply (U2 t i ltac:(lra) Hi). }
 exists F,G. split; auto. intros t Ht. set (B := (t+Te)/2). destruct (Ex B ltac:(unfold B; lra)) as [X [V [a [a0 [H I]]]]]. apply (nw_ext X V F G 0 B); [| |unfold B; lra]. apply (nw_inc m1 m2 m3 X V (-a) B); auto; lra. intros u Hu. apply (Q X V (-a) B); auto; unfold B in *; lra. Qed.
Lemma nw_energie X V A B : nw X V A B -> forall s t, A<s<B -> A<t<B -> Kq (V s)-Uu (X s) = Kq (V t)-Uu (X t).
Proof. intros H. assert (D: forall t, A<t<B -> is_derive (fun t => Kq (V t)-Uu (X t)) t 0). { intros t Ht. destruct (H t Ht) as [Dx [Dv Ps]]. apply (is_derive_ext (fun t => Kq (V t)-W m1 m2 m3 0 (X t))). intro u. now rewrite W0U. evar_last. apply dmo. apply (dK_ m1 m2 m3 M1 M2 M3 V (ac (X t)) t). exact Dv. apply (dW_ m1 m2 m3 0 X (V t) t); auto. rewrite (Dq_sy m1 m2 m3 M1 M2 M3 (V t)). rewrite Dacc by auto. ring. }
 assert (Q: forall s t, A<s<=t -> t<B -> Kq (V s)-Uu (X s) = Kq (V t)-Uu (X t)). { intros s t Hs Ht. pose proof (accb (fun t => Kq (V t)-Uu (X t)) (fun _ => 0) s t 0 ltac:(lra) ltac:(intros; apply D; lra) ltac:(intros; lra)) as a. pose proof (Outil26.acc (fun t => Kq (V t)-Uu (X t)) (fun _ => 0) s t 0 ltac:(lra) ltac:(intros; apply D; lra) ltac:(intros; lra)) as b. cbv beta in a,b. lra. }
 intros s t Hs Ht. destruct (Rle_dec s t) as [L|L]. apply Q; lra. symmetry. apply Q; lra. Qed.
End C.
