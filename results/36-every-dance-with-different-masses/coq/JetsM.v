(* Justesse des series en boules : chaque coefficient exact est dans sa boule. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool. From Bignums Require Import BigZ. From Coquelicot Require Import Coquelicot.
Require Import Num SuiteM FlotM CodeM.
Import ListNotations. Open Scope R_scope.
Lemma tab3_ok {T} (f:pa->T) p : tab3 f p = f p. Proof. now destruct p. Qed.
Lemma tab_ok {T} (f:pa->co->T) p c : tab f p c = f p c. Proof. now destruct p,c. Qed.
Lemma renv_ok {T} (l:list T) : renv l = rev l. Proof. unfold renv. now rewrite <- rev_alt. Qed.
(* f(n-1) , ... , f 0 *)
Fixpoint Rv (f:nat->R) n := match n with O => [] | S n => f n::Rv f n end.
Lemma Rv_rev f n : rev (Rv f n) = map f (seq 0 n).
Proof. induction n. reflexivity. rewrite seq_S. simpl. rewrite map_app,IHn. reflexivity. Qed.
Lemma sp_gen a b : forall n i m, (S n<=m)%nat -> sp (Rv b (S n)) (map a (seq i m)) = sum_f_R0 (fun k => a (i+k)%nat*b (n-k)%nat) n.
Proof. induction n as [|n IH]; intros i m H; destruct m as [|m]; try lia.
 - simpl. rewrite Nat.add_0_r. ring.
 - rewrite decomp_sum by lia. simpl pred. change (seq i (S m)) with (i::seq (S i) m). cbn [Rv map]. change (b n::Rv b n) with (Rv b (S n)). cbn [sp]. rewrite IH by lia. rewrite Nat.add_0_r. f_equal. simpl Nat.sub. ring. apply sum_eq. intros k Hk. simpl. do 2 f_equal. lia. Qed.
Lemma sp_conv a b n m : (n<m)%nat -> sp (Rv b (S n)) (rev (Rv a m)) = PS_mult a b n.
Proof. intro H. rewrite Rv_rev,sp_gen by lia. reflexivity. Qed.
Lemma F2_rev {A B} (Q:A->B->Prop) l L : Forall2 Q l L -> Forall2 Q (rev l) (rev L).
Proof. induction 1; simpl. constructor. apply Forall2_app; auto. Qed.
Lemma F2_len {A B} (Q:A->B->Prop) l L : Forall2 Q l L -> length l = length L. Proof. induction 1; simpl; congruence. Qed.
(* les coefficients entiers approchent les vrais *)
Definition presque (mu:ms) (cz:pa->pa->BigZ.t) := forall p q, Rabs (cr mu p q-IZR (zz (cz p q)))<=/IZR (2^90).
(* introduit une definition locale placee en argument *)
Ltac entre r := lazymatch goal with |- ?Q (let x := ?X in @?B x) => change (let x := X in Q (B x)); intro r; cbv beta end.
Section Ok.
Variables P Sc : BigZ.t. Hypotheses (HS:(zz Sc = zz P-24)%Z)(HP:(40<=zz P)%Z).
Notation inb := (inb P Sc).
Lemma z0_ok : inb 0 z0. Proof. split; cbn. rewrite Rmult_0_l,Rminus_0_r,Rabs_R0. lra. pose proof (us0 P Sc HS HP). change (BigZ.to_Z 1%bigZ) with 1%Z. lra. Qed.
Lemma tete_ok f n L : Forall2 inb (Rv f (S n)) L -> inb (f n) (tete L). Proof. intro H. inversion H; subst. assumption. Qed.
Lemma conv_ok a b n m A B : (n<m)%nat -> Forall2 inb (Rv a m) A -> Forall2 inb (Rv b (S n)) B -> inb (PS_mult a b n) (dot P Sc B (rev A)).
Proof. intros H HA HB. rewrite <- (sp_conv a b n m H). apply dot_ok; auto. now apply F2_rev. Qed.
Lemma conv_ok' a b n A B : Forall2 inb (Rv a (S n)) A -> Forall2 inb (Rv b (S n)) B -> inb (PS_mult a b n) (dot P Sc B (renv A)).
Proof. intros. rewrite renv_ok. apply conv_ok with (S n); auto. Qed.
Variable mu:ms. Variable cz:pa->pa->BigZ.t. Hypothesis Hcz : presque mu cz.
Variables a b b1 : BigZ.t. Hypotheses (a0:(0<=zz a)%Z)(b0:(0<=zz b)%Z)(Eb:zz b1 = (zz b+1)%Z).
Definition hr := IZR (zz a)/IZR (2^zz b).
Lemma hr1 : IZR (zz a)/IZR (2^zz b1) = hr/2.
Proof. unfold hr. rewrite Eb,Z.pow_add_r,mult_IZR by lia. assert (0<IZR (2^zz b)) by (apply IZR_lt,Z.pow_pos_nonneg; lia). change (2^1)%Z with 2%Z. field. lra. Qed.
Lemma cmb_ok p (f:pa->R) w k n : zz k = Z.of_nat (S n) -> (forall q, inb (f q) (w q)) -> inb (hr*(sg (fun q => cr mu p q*f q)/2)/INR (S n)) (cmb Sc cz a b1 p w k).
Proof. intros K H. unfold cmb. set (X := IZR (zz a)/IZR (2^zz b1)*(IZR (zz (cz p A3))*f A3+IZR (zz (cz p A2))*f A2+IZR (zz (cz p A1))*f A1)/IZR (zz k)).
 assert (HX: inb X (comb Sc a b1 (cz p A3) (cz p A2) (cz p A1) (w A3) (w A2) (w A1) k)) by (apply comb_ok; auto; lia).
 assert (k1: 1<=IZR (zz k)) by (apply IZR_le; lia). assert (b1': (0<=zz b1)%Z) by lia. assert (B: 0<IZR (2^zz b1)) by (apply IZR_lt,Z.pow_pos_nonneg; lia). assert (A: 0<=IZR (zz a)) by now apply IZR_le. pose proof (un0 P HP) as U.
 assert (E: hr*(sg (fun q => cr mu p q*f q)/2)/INR (S n) = IZR (zz a)/IZR (2^zz b1)*(cr mu p A3*f A3+cr mu p A2*f A2+cr mu p A1*f A1)/IZR (zz k)). { rewrite hr1,K,<- INR_IZR_INZ. unfold sg. field. apply not_0_INR; lia. }
 rewrite E. apply (elarg_ok P Sc HS HP X _ _ _ HX). rewrite BigZ.spec_succ,BigZ.spec_shiftr,BigZ.spec_mul,!BigZ.spec_add. change (zz ME) with 90%Z.
 eapply Rle_trans; [|apply succ_div; lia]. unfold mh. rewrite !BigZ.spec_add,!BigZ.spec_abs. rewrite Z.pow_add_r,!mult_IZR,!plus_IZR,!abs_IZR by lia.
 assert (F: forall q, Rabs (f q)*un P<=Rabs (IZR (zz (bm (w q))))+IZR (zz (be (w q)))). { intro q. destruct (H q) as [h _]. rewrite <- (Rabs_right (un P)) at 1 by lra. rewrite <- Rabs_mult. replace (f q*un P) with ((f q*un P-IZR (zz (bm (w q))))+IZR (zz (bm (w q)))) by ring. eapply Rle_trans; [apply Rabs_triang|]. lra. }
 set (e := /IZR (2^90)). assert (e0: 0<e) by (apply Rinv_0_lt_compat,IZR_lt; reflexivity).
 assert (D: forall q, Rabs ((cr mu p q-IZR (zz (cz p q)))*f q)*un P<=e*(Rabs (IZR (zz (bm (w q))))+IZR (zz (be (w q))))). { intro q. rewrite Rabs_mult,Rmult_assoc. apply Rmult_le_compat; [apply Rabs_pos| |apply Hcz|apply F]. apply Rmult_le_pos; [apply Rabs_pos|lra]. }
 unfold X. replace (IZR (zz a)/IZR (2^zz b1)*(cr mu p A3*f A3+cr mu p A2*f A2+cr mu p A1*f A1)/IZR (zz k)-IZR (zz a)/IZR (2^zz b1)*(IZR (zz (cz p A3))*f A3+IZR (zz (cz p A2))*f A2+IZR (zz (cz p A1))*f A1)/IZR (zz k)) with (IZR (zz a)/IZR (2^zz b1)*/IZR (zz k)*((cr mu p A3-IZR (zz (cz p A3)))*f A3+(cr mu p A2-IZR (zz (cz p A2)))*f A2+(cr mu p A1-IZR (zz (cz p A1)))*f A1)) by (field; split; lra).
 pose proof (D A3) as d3. pose proof (D A2) as d2. pose proof (D A1) as d1. set (G3 := (cr mu p A3-_)*f A3) in *. set (G2 := (cr mu p A2-_)*f A2) in *. set (G1 := (cr mu p A1-_)*f A1) in *. set (H3 := Rabs (IZR (zz (bm (w A3))))+IZR (zz (be (w A3)))) in *. set (H2 := Rabs (IZR (zz (bm (w A2))))+IZR (zz (be (w A2)))) in *. set (H1 := Rabs (IZR (zz (bm (w A1))))+IZR (zz (be (w A1)))) in *.
 assert (T: Rabs (G3+G2+G1)*un P<=e*(H3+H2+H1)). { apply Rle_trans with ((Rabs G3+Rabs G2+Rabs G1)*un P). apply Rmult_le_compat_r. lra. eapply Rle_trans; [apply Rabs_triang|]. apply Rplus_le_compat_r,Rabs_triang. lra. }
 assert (AB: 0<=IZR (zz a)/IZR (2^zz b1)) by (apply Rmult_le_pos; [lra|apply Rlt_le,Rinv_0_lt_compat; lra]). assert (ik: 0</IZR (zz k)<=1). { split. apply Rinv_0_lt_compat; lra. rewrite <- Rinv_1. apply Rinv_le_contravar; lra. }
 rewrite Rabs_mult,(Rabs_right (IZR (zz a)/IZR (2^zz b1)*/IZR (zz k))) by (apply Rle_ge,Rmult_le_pos; [exact AB|apply Rlt_le; apply ik]). apply Rle_trans with (IZR (zz a)/IZR (2^zz b1)*(e*(H3+H2+H1))).
 - set (AA := IZR (zz a)/IZR (2^zz b1)) in *. set (KK := /IZR (zz k)) in *. set (GG := Rabs (G3+G2+G1)) in *. assert (g0: 0<=GG*un P) by (apply Rmult_le_pos; [apply Rabs_pos|lra]). replace (AA*KK*GG*un P) with (AA*(KK*(GG*un P))) by ring. apply Rmult_le_compat_l; auto. apply Rle_trans with (1*(GG*un P)). apply Rmult_le_compat_r; [exact g0|apply ik]. rewrite Rmult_1_l. exact T.
 - right. unfold e. field. split; [apply Rgt_not_eq,IZR_lt; reflexivity|lra]. Qed.
Lemma lin1_ok x X k n : zz k = Z.of_nat (S n) -> inb x X -> inb (hr*x/INR (S n)) (lin Sc a b 1 X k).
Proof. intros K H. replace (hr*x/INR (S n)) with (IZR (zz a)/IZR (2^zz b)*(IZR (zz 1%bigZ)*x)/IZR (zz k)). apply lin_ok; auto; lia. rewrite K,<- INR_IZR_INZ. change (zz 1%bigZ) with 1%Z. unfold hr. rewrite Rmult_1_l. reflexivity. Qed.
Lemma lin2_ok x X k n : zz k = Z.of_nat (S n) -> inb x X -> inb (-hr*x/INR (S n)) (lin Sc a b (-1) X k).
Proof. intros K H. replace (-hr*x/INR (S n)) with (IZR (zz a)/IZR (2^zz b)*(IZR (zz (-1)%bigZ)*x)/IZR (zz k)). apply lin_ok; auto; lia. rewrite K,<- INR_IZR_INZ. change (zz (-1)%bigZ) with (-1)%Z. unfold hr. field. split. apply Rgt_not_eq,IZR_lt,Z.pow_pos_nonneg; lia. apply not_0_INR; lia. Qed.
Section Val.
Variable y:etat. Notation F := (coef mu hr y).
Definition R1 n (J:jet) := (forall p c, Forall2 inb (Rv (F p c) (S n)) (jc J p c)) /\ (forall p, Forall2 inb (Rv (PS_mult (F p CG) (F p CG)) n) (jg2 J p)) /\ (forall p, Forall2 inb (Rv (cub (F p CG)) n) (jcu J p)) /\ (forall p, Forall2 inb (Rv (pr F p) n) (jpr J p)).
Lemma cons_ok f n x L : inb (f n) x -> Forall2 inb (Rv f n) L -> Forall2 inb (Rv f (S n)) (x::L). Proof. intros. simpl. now constructor. Qed.
Lemma jstep_ok n J k : zz k = Z.of_nat (S n) -> R1 n J -> R1 (S n) (jstep P Sc cz a b b1 J k).
Proof. intros K [HJ [H2 [H3 H4]]]. cbv delta [jstep]; cbv beta.
 entre r. assert (Er: forall p c, c<>CU -> c<>CV -> r p c = renv (jc J p c)) by (intros p c N1 N2; unfold r; rewrite tab_ok; destruct c; congruence).
 entre g2. assert (E2: forall p, Forall2 inb (Rv (PS_mult (F p CG) (F p CG)) (S n)) (g2 p)). { intro p. unfold g2. rewrite tab3_ok. apply cons_ok; auto. rewrite Er by congruence. apply conv_ok'; apply HJ. }
 entre cu. assert (E3: forall p, Forall2 inb (Rv (cub (F p CG)) (S n)) (cu p)). { intro p. unfold cu. rewrite tab3_ok. apply cons_ok; auto. rewrite Er by congruence. unfold cub. apply conv_ok'; [apply HJ|apply E2]. }
 entre prr. assert (E4: forall p, Forall2 inb (Rv (pr F p) (S n)) (prr p)). { intro p. unfold prr. rewrite tab3_ok. apply cons_ok; auto. rewrite !Er by congruence. unfold pr. apply plus_ok; auto; apply conv_ok'; apply HJ. }
 entre ax. assert (E5: forall p, inb (AX F p CX n) (ax p)). { intro p. unfold ax. rewrite tab3_ok,Er by congruence. unfold AX. apply conv_ok'; [apply HJ|apply E3]. }
 entre ay. assert (E6: forall p, inb (AX F p CY n) (ay p)). { intro p. unfold ay. rewrite tab3_ok,Er by congruence. unfold AX. apply conv_ok'; [apply HJ|apply E3]. }
 entre dg. assert (E7: forall p, inb (DG F p n) (dg p)). { intro p. unfold dg. rewrite tab3_ok. unfold DG. apply conv_ok'; [apply E4|apply E3]. }
 clearbody r g2 cu prr ax ay dg. split; [|split; [|split]]; cbn [jc jg2 jcu jpr]; auto.
 intros p c. rewrite tab_ok. apply cons_ok; [|apply HJ]. rewrite coef_S. unfold nxt. destruct c.
 - apply lin1_ok; auto. apply (tete_ok (F p CU)). apply HJ. - apply lin1_ok; auto. apply (tete_ok (F p CV)). apply HJ. - now apply cmb_ok. - now apply cmb_ok. - now apply lin2_ok. Qed.
Lemma jloop_ok m : forall n J k, zz k = Z.of_nat (S n) -> R1 n J -> R1 (n+m) (jloop P Sc cz a b b1 m k J).
Proof. induction m as [|m IH]; intros n J k K H; cbn [jloop]. now rewrite Nat.add_0_r. replace (n+S m)%nat with (S n+m)%nat by lia. apply IH. rewrite BigZ.spec_succ,K. lia. now apply jstep_ok. Qed.
Lemma jets_ok st N : (forall p c, inb (y p c) (st p c)) -> R1 N (jets P Sc cz a b b1 st N).
Proof. intro H. unfold jets. apply (jloop_ok N 0). reflexivity. split; [|repeat split; intros; constructor]. intros p c. cbn [jc]. rewrite tab_ok. constructor; [apply H|constructor]. Qed.
End Val.
End Ok.
