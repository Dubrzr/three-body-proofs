(* Des variables regularisees aux positions : les coefficients (X,Y) de w*(X + i S Y), et leurs derivees. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List. From Coquelicot Require Import Coquelicot.
Require Import Gen1 Gen2 Gen5 Prog Champ Flot Bloc4. Require Ham. Import ListNotations. Open Scope R_scope.
Section D.
Variable x : vec.
Notation a1 := (x 0%nat). Notation b1 := (x 1%nat). Notation a2 := (x 2%nat). Notation b2 := (x 3%nat). Notation a3 := (x 4%nat). Notation b3 := (x 5%nat).
Definition R1 := a2*a2+a3*a3. Definition R2 := a1*a1+a3*a3. Definition R3 := a1*a1+a2*a2. Definition Ss := a1*a1+a2*a2+a3*a3.
Definition M1 := a3*b2-a2*b3. Definition M2 := a1*b3-a3*b1. Definition M3 := a2*b1-a1*b2.
Definition om := 4*(R3*(a3*M3+a1*a2*b3)-R2*(a1*a3*b2-a2*M2))/R1.
Definition sig := 2*(R1*a1*b1+R2*a2*b2+R3*a3*b3).
Definition Xq2 := (a1*a1*a2*a2-Ss*a3*a3)/R1. Definition Yq2 := (-2*a1*a2*a3)/R1.
Definition Xv2 := (-(a1*a3*M2)-Ss*a2*b2)/(2*R1*R3). Definition Yv2 := (a1*a3*b2-a2*M2)/(2*R1*R3).
Definition Xv3 := (Ss*a3*b3-a1*a2*M3)/(2*R1*R2). Definition Yv3 := (a3*M3+a1*a2*b3)/(2*R1*R2).
Definition lam := 8*R1*R2*R3.
End D.
Ltac dl := unfold Xq2,Yq2,Xv2,Yv2,Xv3,Yv3,lam,om,sig,R1,R2,R3,Ss,M1,M2,M3.
Lemma dquo (f g:R->R) (t a b:R) : is_derive f t a -> is_derive g t b -> g t<>0 -> is_derive (fun t => f t/g t) t ((a*g t-f t*b)/(g t)^2).
Proof. intros H K N. unfold Rdiv at 1. eapply dval. apply (dmul f (fun t => /g t)). exact H. apply dinv. exact K. exact N. field. exact N. Qed.
Section S.
Variables (f:R->vec)(A B t:R). Hypotheses (S:solB f A B)(Ht:A<t<B)(E6:f t 6%nat = 1)(E7:f t 7%nat = 1).
Notation x := (f t).
Lemma dc i : (i<9)%nat -> is_derive (fun t => f t i) t (Ham.Fh x i). Proof. intro Hi. rewrite <- Ham.F_h by auto. now apply (S t Ht). Qed.
Ltac comp := pose proof (dc 0%nat ltac:(lia)) as D0; pose proof (dc 1%nat ltac:(lia)) as D1; pose proof (dc 2%nat ltac:(lia)) as D2; pose proof (dc 3%nat ltac:(lia)) as D3; pose proof (dc 4%nat ltac:(lia)) as D4; pose proof (dc 5%nat ltac:(lia)) as D5; cbn [Ham.Fh] in *.
Ltac gen := clear; generalize (f t 0%nat) (f t 1%nat) (f t 2%nat) (f t 3%nat) (f t 4%nat) (f t 5%nat) (f t 8%nat); intros.
Lemma dSs : is_derive (fun t => Ss (f t)) t (2*Ss x*sig x).
Proof. comp. unfold Ss at 1. eapply dval. der. dl. gen. Ham.hd. ring. Qed.
Hypotheses (P1:R1 x<>0)(P2:R2 x<>0)(P3:R3 x<>0).
Lemma dR1 : is_derive (fun t => R1 (f t)) t (lam x*(Xv3 x-Xv2 x)).
Proof. comp. unfold R1 at 1. eapply dval. der. revert P1 P2 P3. dl. gen. Ham.hd. field. auto. Qed.
Lemma eR1 : 0 = lam x*(Yv3 x-Yv2 x)-om x*R1 x.
Proof. revert P1 P2 P3. dl. gen. field. auto. Qed.
Lemma nz2 a b : a<>0 -> b<>0 -> 2*a*b<>0. Proof. intros H K Z. apply Rmult_integral in Z as [Z|Z]; [|tauto]. apply Rmult_integral in Z as [Z|Z]; [lra|tauto]. Qed.
Lemma dXq2 : is_derive (fun t => Xq2 (f t)) t (-lam x*(Xv2 x+2*Xv3 x)+Ss x*om x*Yq2 x).
Proof. comp. unfold Xq2 at 1. eapply dval. apply dquo; [unfold Ss; der|unfold R1; der|exact P1]. revert P1 P2 P3. dl. gen. Ham.hd. field. auto. Qed.
Lemma dYq2 : is_derive (fun t => Yq2 (f t)) t (-lam x*(Yv2 x+2*Yv3 x)-sig x*Yq2 x-om x*Xq2 x).
Proof. comp. unfold Yq2 at 1. eapply dval. apply dquo; [der|unfold R1; der|exact P1]. revert P1 P2 P3. dl. gen. Ham.hd. field. auto. Qed.
Hypothesis K0 : Ham.Kh (x 0%nat) (x 1%nat) (x 2%nat) (x 3%nat) (x 4%nat) (x 5%nat) (x 8%nat) = 0.
Lemma eP : x 8%nat = (8*(R1 x*R2 x+R2 x*R3 x+R3 x*R1 x)-(R1 x*(Ss x*x 1%nat*x 1%nat+M1 x*M1 x)+R2 x*(Ss x*x 3%nat*x 3%nat+M2 x*M2 x)+R3 x*(Ss x*x 5%nat*x 5%nat+M3 x*M3 x)))/(8*R1 x*R2 x*R3 x).
Proof. assert (E: 8*x 8%nat*R1 x*R2 x*R3 x = 8*(R1 x*R2 x+R2 x*R3 x+R3 x*R1 x)-(R1 x*(Ss x*x 1%nat*x 1%nat+M1 x*M1 x)+R2 x*(Ss x*x 3%nat*x 3%nat+M2 x*M2 x)+R3 x*(Ss x*x 5%nat*x 5%nat+M3 x*M3 x))). { revert K0. dl. Ham.hd. lra. } rewrite <- E. field. auto. Qed.
Lemma dXv2 : is_derive (fun t => Xv2 (f t)) t (lam x*(R1 x/R1 x^3+(R1 x+Xq2 x)/R3 x^3)+Ss x*om x*Yv2 x).
Proof. pose proof eP as EP. comp. unfold Xv2 at 1. eapply dval. apply dquo; [unfold Ss,M2; der|unfold R1,R3; der|now apply nz2]. rewrite EP. clear EP. revert P1 P2 P3. dl. gen. Ham.hd. field. auto. Qed.
Lemma dYv2 : is_derive (fun t => Yv2 (f t)) t (lam x*(Yq2 x/R3 x^3)-sig x*Yv2 x-om x*Xv2 x).
Proof. pose proof eP as EP. comp. unfold Yv2 at 1. eapply dval. apply dquo; [unfold M2; der|unfold R1,R3; der|now apply nz2]. rewrite EP. clear EP. revert P1 P2 P3. dl. gen. Ham.hd. field. auto. Qed.
Lemma dXv3 : is_derive (fun t => Xv3 (f t)) t (lam x*(Xq2 x/R2 x^3-R1 x/R1 x^3)+Ss x*om x*Yv3 x).
Proof. pose proof eP as EP. comp. unfold Xv3 at 1. eapply dval. apply dquo; [unfold Ss,M3; der|unfold R1,R2; der|now apply nz2]. rewrite EP. clear EP. revert P1 P2 P3. dl. gen. Ham.hd. field. auto. Qed.
Lemma dYv3 : is_derive (fun t => Yv3 (f t)) t (lam x*(Yq2 x/R2 x^3)-sig x*Yv3 x-om x*Xv3 x).
Proof. pose proof eP as EP. comp. unfold Yv3 at 1. eapply dval. apply dquo; [unfold M3; der|unfold R1,R2; der|now apply nz2]. rewrite EP. clear EP. revert P1 P2 P3. dl. gen. Ham.hd. field. auto. Qed.
End S.
(* faits algebriques : longueurs et alignement *)
Lemma nq2 x : R1 x<>0 -> Xq2 x*Xq2 x+Ss x*(Yq2 x*Yq2 x) = R2 x*R2 x. Proof. dl. intro P. field. exact P. Qed.
Lemma nq3 x : R1 x<>0 -> (R1 x+Xq2 x)*(R1 x+Xq2 x)+Ss x*(Yq2 x*Yq2 x) = R3 x*R3 x. Proof. dl. intro P. field. exact P. Qed.
Lemma yq2 x : R1 x<>0 -> R1 x*Yq2 x = -2*x 0%nat*x 2%nat*x 4%nat. Proof. dl. intro P. field. exact P. Qed.
