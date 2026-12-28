(* Derivee terme a terme ; derivee d'une somme d'ondes dans une direction ; perte d sur la largeur. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List. From Coquelicot Require Import Coquelicot. Require Import Serie Alg Four Four2. Import ListNotations. Open Scope R_scope.
Lemma ser_trunc a N : ser (fun n => if (n<=?N)%nat then a n else 0) (sum_f_R0 a N).
Proof. rewrite ser_eps. intros e He. exists N. intros n Hn. replace (sum_f_R0 (fun n => if (n<=?N)%nat then a n else 0) n) with (sum_f_R0 a N). rewrite Rminus_eq_0,Rabs_R0; auto. induction Hn as [|m Hm IH]. apply sum_eq. intros i Hi. now rewrite (proj2 (Nat.leb_le i N) Hi). cbn [sum_f_R0]. rewrite <- IH. rewrite (proj2 (Nat.leb_gt (S m) N)) by lia. ring. Qed.
Lemma ser_reste a b s t N : (forall n, Rabs (a n)<=b n) -> ser a s -> ser b t -> Rabs (s-sum_f_R0 a N)<=t-sum_f_R0 b N.
Proof. intros P H K. apply (ser_dom (fun n => a n-(if (n<=?N)%nat then a n else 0)) (fun n => b n-(if (n<=?N)%nat then b n else 0))). intro n. destruct (n<=?N)%nat. rewrite !Rminus_eq_0,Rabs_R0. lra. rewrite !Rminus_0_r. apply P. apply ser_moins; auto using ser_trunc. apply ser_moins; auto using ser_trunc. Qed.
Theorem ser_der (f g:nat->R->R) (w:nat->R) W (Ff:R->R) t0 G0 : (forall n t, is_derive (f n) t (g n t)) -> (forall n t, Rabs (g n t)<=w n) -> ser w W -> (forall t, ser (fun n => f n t) (Ff t)) -> ser (fun n => g n t0) G0 -> is_derive Ff t0 G0.
Proof. intros D B Hw HF HG. apply is_derive_Reals. intros e He. pose proof Hw as Hw'. rewrite ser_eps in Hw'. destruct (Hw' (e/4) ltac:(lra)) as [N HN]. specialize (HN N (le_n _)). apply Rabs_lt_between in HN.
 assert (T: is_derive (fun t => sum_f_R0 (fun n => f n t) N) t0 (sum_f_R0 (fun n => g n t0) N)). { clear HN. induction N as [|N IH]. apply D. cbn [sum_f_R0]. apply (is_derive_plus (V:=R_NormedModule) (fun t => sum_f_R0 (fun n => f n t) N) (f (S N))); auto. }
 apply is_derive_Reals in T. destruct (T (e/4) ltac:(lra)) as [d Hd]. exists d. intros h h0 hd. specialize (Hd h h0 hd).
 assert (V: forall n, Rabs (f n (t0+h)-f n t0)<=w n*Rabs h). { intro n. replace (Rabs h) with (Rabs ((t0+h)-t0)) by (f_equal; ring). apply (bounded_variation (f n) (g n)). intros t _. auto. }
 assert (V': forall n, Rabs (f n (t0+h)-f n t0)<=Rabs h*w n) by (intro n; rewrite Rmult_comm; apply V).
 pose proof (ser_reste (fun n => f n (t0+h)-f n t0) (fun n => Rabs h*w n) _ _ N V' (ser_moins _ _ _ _ (HF (t0+h)) (HF t0)) (ser_scal (Rabs h) _ _ Hw)) as R1.
 pose proof (ser_reste (fun n => g n t0) w _ _ N (fun n => B n t0) HG Hw) as R2.
 rewrite <- (sum_eq (fun n => w n*Rabs h) (fun n => Rabs h*w n) N) in R1 by (intros; ring). rewrite <- scal_sum in R1. rewrite minus_sum in R1.
 set (a := sum_f_R0 (fun n => f n (t0+h)) N) in *. set (b := sum_f_R0 (fun n => f n t0) N) in *. set (c := sum_f_R0 (fun n => g n t0) N) in *. set (sw := sum_f_R0 w N) in *. assert (hp: 0<Rabs h) by now apply Rabs_pos_lt.
 replace ((Ff (t0+h)-Ff t0)/h-G0) with (((Ff (t0+h)-Ff t0-(a-b))/h)+((a-b)/h-c)-(G0-c)) by (field; auto).
 assert (Q: Rabs ((Ff (t0+h)-Ff t0-(a-b))/h)<=W-sw). { unfold Rdiv. rewrite Rabs_mult,Rabs_inv. apply Rmult_le_reg_r with (Rabs h); auto. rewrite Rmult_assoc,Rinv_l,Rmult_1_r by lra. lra. }
 eapply Rle_lt_trans. apply Rabs_triang. rewrite Rabs_Ropp. eapply Rle_lt_trans. apply Rplus_le_compat_r. apply Rabs_triang. lra. Qed.
