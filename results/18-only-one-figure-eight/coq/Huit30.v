(* Changer d'echelle : il y a un huit de chaque periode. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool. From Coquelicot Require Import Coquelicot.
Require Import Flot. Require Import Statement9. Open Scope R_scope.
Section S.
Variable c:R. Hypothesis c0 : 0<c.
Definition ech (m:motion) : motion := Motion (fun i t => c^2*x m i (t/c^3)) (fun i t => c^2*y m i (t/c^3)) (fun i t => /c*vx m i (t/c^3)) (fun i t => /c*vy m i (t/c^3)).
Lemma c3p : 0<c^3. Proof. now apply pow_lt. Qed.
Lemma dist_ec m i j t : dist (ech m) i j t = c^2*dist m i j (t/c^3).
Proof. unfold dist. cbn [x y ech]. assert (Q: forall w, c^2*sqrt w = sqrt (c^2*c^2*w)) by (intro w; rewrite sqrt_mult_alt by (apply Rle_0_sqr); rewrite sqrt_square by (apply pow2_ge_0); reflexivity). rewrite Q. f_equal. ring. Qed.
Lemma d_ec (f:R->R) t l : is_derive f (t/c^3) l -> is_derive (fun t => f (t/c^3)) t (l/c^3).
Proof. intro D. pose proof c3p as P. eapply dval. apply (is_derive_comp f (fun t => t/c^3) t l (/c^3)). exact D. auto_derive; auto. field. lra. change (scal (/c^3) l) with (/c^3*l). unfold Rdiv. ring. Qed.
Lemma newton_ec m : (forall A B, newton m A B) -> forall A B, newton (ech m) A B.
Proof. intros N A B t Ht. pose proof c3p as P. destruct (N (t/c^3-1) (t/c^3+1) (t/c^3) ltac:(lra)) as [N1 N2]. split.
 - intros i j Hi Hj Hij. rewrite dist_ec. apply Rmult_integral_contrapositive_currified. apply pow_nonzero. lra. now apply N1.
 - intros i Hi. destruct (N2 i Hi) as [d1 [d2 [d3 d4]]]. cbn [x y vx vy ech]. split; [|split; [|split]].
   + eapply dval. apply dsca,d_ec. exact d1. field. lra. + eapply dval. apply dsca,d_ec. exact d2. field. lra.
   + eapply dval. apply dsca,d_ec. exact d3. assert (n12: dist m 1 2 (t/c^3)<>0) by (apply N1; unfold body; auto). assert (n13: dist m 1 3 (t/c^3)<>0) by (apply N1; unfold body; auto). assert (n23: dist m 2 3 (t/c^3)<>0) by (apply N1; unfold body; auto). assert (n21: dist m 2 1 (t/c^3)<>0) by (apply N1; unfold body; auto). assert (n31: dist m 3 1 (t/c^3)<>0) by (apply N1; unfold body; auto). assert (n32: dist m 3 2 (t/c^3)<>0) by (apply N1; unfold body; auto).
     destruct Hi as [->|[->| ->]]; cbn [force]; unfold pull; rewrite !dist_ec; cbn [x ech]; field; repeat split; auto; lra.
   + eapply dval. apply dsca,d_ec. exact d4. assert (n12: dist m 1 2 (t/c^3)<>0) by (apply N1; unfold body; auto). assert (n13: dist m 1 3 (t/c^3)<>0) by (apply N1; unfold body; auto). assert (n23: dist m 2 3 (t/c^3)<>0) by (apply N1; unfold body; auto). assert (n21: dist m 2 1 (t/c^3)<>0) by (apply N1; unfold body; auto). assert (n31: dist m 3 1 (t/c^3)<>0) by (apply N1; unfold body; auto). assert (n32: dist m 3 2 (t/c^3)<>0) by (apply N1; unfold body; auto).
     destruct Hi as [->|[->| ->]]; cbn [force]; unfold pull; rewrite !dist_ec; cbn [y ech]; field; repeat split; auto; lra. Qed.
Theorem huit_ec m X Y P : figure_eight m X Y P -> figure_eight (ech m) (fun t => c^2*X (t/c^3)) (fun t => c^2*Y (t/c^3)) (c^3*P).
Proof. intros [P0 [N [S1 [S2 [S3 [S4 S5]]]]]]. pose proof c3p as Pc. split; [now apply Rmult_lt_0_compat|split; [now apply newton_ec|split; [|split; [|split; [|split]]]]].
 - intro t. replace ((t+c^3*P/2)/c^3) with (t/c^3+P/2) by (field; lra). destruct (S1 (t/c^3)) as [-> ->]. split; ring.
 - intro t. replace ((-t+c^3*P/2)/c^3) with (-(t/c^3)+P/2) by (field; lra). destruct (S2 (t/c^3)) as [-> ->]. split; ring.
 - intro t. replace ((t+c^3*P/3)/c^3) with (t/c^3+P/3) by (field; lra). replace ((t+2*(c^3*P)/3)/c^3) with (t/c^3+2*P/3) by (field; lra). destruct (S3 (t/c^3)) as [a b]. rewrite <- !Rmult_plus_distr_l,a,b. split; ring.
 - intro t. replace ((t+c^3*P/3)/c^3) with (t/c^3+P/3) by (field; lra). replace ((t+2*(c^3*P)/3)/c^3) with (t/c^3+2*P/3) by (field; lra). cbn [x y ech]. destruct (S4 (t/c^3)) as [-> [-> [-> [-> [-> ->]]]]]. repeat split.
 - intros t Ht Al. apply (S5 (t/c^3)). split. now apply Rdiv_lt_0_compat. apply (Rmult_lt_reg_r (c^3)); auto. unfold Rdiv. rewrite Rmult_assoc,Rinv_l by lra. lra. unfold aligned in *. cbn [x y ech] in Al. assert (c2: c^2*c^2<>0) by (apply Rmult_integral_contrapositive_currified; apply pow_nonzero; lra). apply (Rmult_eq_reg_l (c^2*c^2)); [|exact c2]. rewrite Rmult_0_r. rewrite <- Al. ring. Qed.
End S.
Theorem chaque_periode : (exists m X Y P, figure_eight m X Y P) -> forall P, 0<P -> exists m X Y, figure_eight m X Y P.
Proof. intros [m [X [Y [P0 H]]]] P HP. assert (p0: 0<P0) by apply H. set (c := Rpower (P/P0) (/3)). assert (r0: 0<P/P0) by (now apply Rdiv_lt_0_compat). assert (c0: 0<c) by (unfold c,Rpower; apply exp_pos).
 assert (c3: c^3 = P/P0). { unfold c. rewrite <- Rpower_pow by (unfold Rpower; apply exp_pos). rewrite Rpower_mult. replace (/3*INR 3) with 1 by (cbn [INR]; field). now apply Rpower_1. }
 pose proof (huit_ec c c0 m X Y P0 H) as Q. rewrite c3 in Q. replace (P/P0*P0) with P in Q by (field; lra). eauto. Qed.
