(* Petits outils : fonctions continues sur un ensemble d'etats ; familles finies de fonctions lipschitziennes ; substitution. *)
From Coq Require Import Reals Lra Lia Psatz. From Coquelicot Require Import Coquelicot. Require Import Outil26 Kep Leg27 Lip27 Reg27 Fut27. Open Scope R_scope.
Section Cs.
Variable S : vec->Prop.
Lemma cs_c c : cs S (fun _ => c). Proof. intros x _ h Hh. exists 1. split. lra. intros. rewrite Rminus_diag_eq,Rabs_R0; auto. lra. Qed.
Lemma cs_two f g x a b : 0<a -> 0<b -> S x -> cs S f -> cs S g -> exists r, 0<r /\ forall y, S y -> (forall i, (i<8)%nat -> Rabs (y i-x i)<=r) -> Rabs (f y-f x)<=a /\ Rabs (g y-g x)<=b.
Proof. intros Ha Hb Sx F G. destruct (F x Sx a Ha) as [r1 [R1 H1]]. destruct (G x Sx b Hb) as [r2 [R2 H2]]. exists (Rmin r1 r2). split. now apply Rmin_glb_lt. intros y Sy Hy. pose proof (Rmin_l r1 r2). pose proof (Rmin_r r1 r2). split; [apply H1|apply H2]; auto; intros i Hi; specialize (Hy i Hi); lra. Qed.
Lemma cs_plus f g : cs S f -> cs S g -> cs S (fun x => f x+g x).
Proof. intros F G x Sx h Hh. destruct (cs_two f g x (h/2) (h/2) ltac:(lra) ltac:(lra) Sx F G) as [r [r0 H]]. exists r. split; auto. intros y Sy Hy. destruct (H y Sy Hy). replace (f y+g y-(f x+g x)) with ((f y-f x)+(g y-g x)) by ring. replace h with (h/2+h/2) by field. now apply ab2. Qed.
Lemma cs_mult f g : cs S f -> cs S g -> cs S (fun x => f x*g x).
Proof. intros F G x Sx h Hh. pose proof (Rabs_pos (f x)) as Fp. pose proof (Rabs_pos (g x)) as Gp. set (a := Rmin 1 (h/2/(Rabs (g x)+1))). assert (A1: 0<h/2/(Rabs (g x)+1)) by (apply Rdiv_lt_0_compat; lra). assert (a0: 0<a) by (apply Rmin_glb_lt; lra). assert (b0: 0<h/2/(Rabs (f x)+1)) by (apply Rdiv_lt_0_compat; lra).
 destruct (cs_two f g x a (h/2/(Rabs (f x)+1)) a0 b0 Sx F G) as [r [r0 H]]. exists r. split; auto. intros y Sy Hy. destruct (H y Sy Hy) as [H1 H2]. pose proof (Rmin_l 1 (h/2/(Rabs (g x)+1))) as q1. pose proof (Rmin_r 1 (h/2/(Rabs (g x)+1))) as q2. fold a in q1,q2.
 replace (f y*g y-f x*g x) with ((f y-f x)*g x+f y*(g y-g x)) by ring. assert (Fz: Rabs (f y)<=Rabs (f x)+1). { replace (f y) with (f x+(f y-f x)) by ring. eapply Rle_trans. apply Rabs_triang. lra. }
 replace h with (h/2+h/2) by field. apply ab2. apply Rle_trans with (h/2/(Rabs (g x)+1)*(Rabs (g x)+1)). apply abm; lra. right. field. lra. apply Rle_trans with ((Rabs (f x)+1)*(h/2/(Rabs (f x)+1))). now apply abm. right. field. lra. Qed.
Lemma cs_ext f g : (forall x, S x -> f x = g x) -> cs S f -> cs S g. Proof. intros E F x Sx h Hh. destruct (F x Sx h Hh) as [r [r0 H]]. exists r. split; auto. intros y Sy Hy. rewrite <- !E by auto. auto. Qed.
Lemma cs_opp f : cs S f -> cs S (fun x => -f x). Proof. intro F. apply (cs_ext (fun x => -1*f x)). intros; ring. apply cs_mult; auto. apply cs_c. Qed.
Lemma cs_minus f g : cs S f -> cs S g -> cs S (fun x => f x-g x). Proof. intros F G. apply (cs_ext (fun x => f x+-g x)). intros; ring. apply cs_plus; auto. now apply cs_opp. Qed.
Lemma cs_L f L : 0<=L -> (forall x y D, S x -> S y -> 0<=D -> (forall i, (i<8)%nat -> Rabs (x i-y i)<=D) -> Rabs (f x-f y)<=L*D) -> cs S f.
Proof. intros L0 H x Sx h Hh. exists (h/(L+1)). split. apply Rdiv_lt_0_compat; lra. intros y Sy Hy. eapply Rle_trans. apply (H y x (h/(L+1))); auto. apply Rlt_le,Rdiv_lt_0_compat; lra. apply Rle_trans with ((L+1)*(h/(L+1))). apply Rmult_le_compat_r. apply Rlt_le,Rdiv_lt_0_compat; lra. lra. right. field. lra. Qed.
End Cs.
Lemma LB_fam n (B:vec->Prop) (g:nat->vec->R) N : (forall i, (i<N)%nat -> LB n B (g i)) -> forall h, 0<h -> exists r, 0<r /\ forall z z', B z -> B z' -> (forall i, (i<n)%nat -> Rabs (z i-z' i)<=r) -> forall i, (i<N)%nat -> Rabs (g i z-g i z')<=h.
Proof. intros H h Hh. induction N as [|N IH]. exists 1. split. lra. intros; lia. destruct IH as [r1 [R1 H1]]. intros; apply H; lia. destruct (LB_petit n B (g N) (H N ltac:(lia)) h Hh) as [r2 [R2 H2]]. exists (Rmin r1 r2). split. now apply Rmin_glb_lt. pose proof (Rmin_l r1 r2). pose proof (Rmin_r r1 r2).
 intros z z' Hz Hz' Hd i Hi. destruct (Nat.eq_dec i N) as [->|G]. apply H2; auto. intros j Hj. specialize (Hd j Hj). lra. apply H1; auto; [|lia]. intros j Hj. specialize (Hd j Hj). lra. Qed.
Lemma LB_fam_b n (B:vec->Prop) (g:nat->vec->R) N : (forall i, (i<N)%nat -> LB n B (g i)) -> exists M, 0<M /\ forall z, B z -> forall i, (i<N)%nat -> Rabs (g i z)<=M.
Proof. intro H. induction N as [|N IH]. exists 1. split. lra. intros; lia. destruct IH as [m1 [R1 H1]]. intros; apply H; lia. destruct (LB_borne n B (g N) (H N ltac:(lia))) as [m2 [R2 H2]]. exists (m1+m2). split. lra. intros z Hz i Hi. destruct (Nat.eq_dec i N) as [->|G]. specialize (H2 z Hz). lra. specialize (H1 z Hz i ltac:(lia)). lra. Qed.
(* remplacer l par une fonction de x *)
Lemma LB_subst Y1 Y2 Q1 Q2 L r F g : LB 9 (Rg Y1 Y2 Q1 Q2 L r) F -> LB 9 (Rg Y1 Y2 Q1 Q2 L r) g -> (forall z, Rg Y1 Y2 Q1 Q2 L r z -> Rabs (g z)<=L) -> LB 9 (Rg Y1 Y2 Q1 Q2 L r) (fun z => F (mk z (g z))).
Proof. intros [C [M [C0 [M0 [H1 H2]]]]] [C' [M' [C0' [M0' [H1' H2']]]]] Hg. assert (R: forall z, Rg Y1 Y2 Q1 Q2 L r z -> Rg Y1 Y2 Q1 Q2 L r (mk z (g z))) by (intros z Hz; apply mk_Rg; [apply Hz|now apply Hg]).
 exists (C*(1+C')),M. split. apply Rmult_le_pos; lra. split; auto. split. intros z Hz. apply H1. now apply R. intros z z' D Hz Hz' Hd. assert (D0: 0<=D) by (eapply Rle_trans; [|apply (Hd 0%nat); lia]; apply Rabs_pos). rewrite Rmult_assoc. apply H2; auto. intros i Hi. assert (P: 0<=C'*D) by now apply Rmult_le_pos.
 destruct (Nat.eq_dec i 8) as [->|N]. cbn [mk]. specialize (H2' z z' D Hz Hz' Hd). lra. rewrite !mk_x by lia. specialize (Hd i Hi). lra. Qed.
