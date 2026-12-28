(* cosinus et sinus sont analytiques ; donc aussi la rotation RR du theoreme KAM. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool. From Coquelicot Require Import Coquelicot. Require Import Serie Alg Four Four2 Deriv Div Div2 Subst Subst2 Ordre Appli Etat Echelle Init Init2 Init3 An Germ. Import ListNotations. Open Scope R_scope.
Lemma mon_rep n X : mon (repeat 0%nat n) X = X 0%nat^n. Proof. induction n as [|n IH]; cbn [repeat mon pow]. reflexivity. now rewrite IH. Qed.
Lemma exp_ser x : ser (fun n => /INR (fact n)*x^n) (exp x).
Proof. pose proof (is_exp_Reals x) as H. unfold is_pseries in H. unfold ser. eapply is_series_ext; [|exact H]. intro n. cbv beta. rewrite pow_n_pow. unfold scal; cbn; unfold mult; cbn. ring. Qed.
Lemma fact2 n k : (n<=k)%nat -> /INR (fact k)<=/INR (fact n). Proof. intro H. apply Rinv_le_contravar. apply lt_0_INR, lt_O_fact. apply le_INR. now apply fact_le. Qed.
Lemma an_une (c:nat->R) (e:nat->nat) (F:R->R) : (forall n, (2*n<=e n)%nat) -> (forall n, Rabs (c n)<=/INR (fact n)) -> (forall n, exists b:bool, e n = (2*n+if b then 1 else 0)%nat) -> (forall x, ser (fun n => c n*x^e n) (F x)) -> An (fun X => F (X 0%nat)).
Proof. intros H1 H2 H3 H4. destruct (ser_ex (fun n => wps 1 [(c n,repeat 0%nat (e n))]) (fun n => /INR (fact n)*1^n) (exp 1)) as [W [HW _]]; [|apply exp_ser|].
 - intro n. unfold wps. cbn [fold_right fst snd]. rewrite repeat_length,!pow1,Rplus_0_r,!Rmult_1_r,Rabs_Rabsolu. apply H2.
 - exists 1,W. split. lra. exists (fun n => [(c n,repeat 0%nat (e n))]),W. split; auto. split. lra. intros [X B]. unfold res. cbn [proj1_sig]. destruct (valS _ 1 W X ltac:(lra) HW B) as [S1 _]. apply (ser_uni _ _ _ (H4 (X 0%nat))). eapply ser_ext; [|exact S1]. intro n. unfold pl. cbn [fold_right fst snd]. rewrite mon_rep. ring. Qed.
Lemma inf_ser f l : infinite_sum f l -> ser f l. Proof. intro H. apply is_series_Reals. exact H. Qed.
Lemma sgn1 n : Rabs ((-1)^n) = 1. Proof. apply pow_1_abs. Qed.
Theorem An_cos : An (fun X => cos (X 0%nat)).
Proof. apply (an_une (fun n => cos_n n) (fun n => (2*n)%nat) cos). intro; lia. intro n. unfold cos_n. unfold Rdiv. rewrite Rabs_mult,sgn1,Rmult_1_l,Rabs_right. apply fact2; lia. apply Rle_ge,Rlt_le,Rinv_0_lt_compat,lt_0_INR,lt_O_fact. intro n. exists false. lia.
 intro x. unfold cos. destruct (exist_cos (Rsqr x)) as [l Hl]. unfold cos_in in Hl. apply (ser_ext (fun n => cos_n n*Rsqr x^n)). intro n. rewrite pow_Rsqr. reflexivity. now apply inf_ser. Qed.
Theorem An_sin : An (fun X => sin (X 0%nat)).
Proof. apply (an_une (fun n => sin_n n) (fun n => (2*n+1)%nat) sin). intro; lia. intro n. unfold sin_n. unfold Rdiv. rewrite Rabs_mult,sgn1,Rmult_1_l,Rabs_right. apply fact2; lia. apply Rle_ge,Rlt_le,Rinv_0_lt_compat,lt_0_INR,lt_O_fact. intro n. exists true. lia.
 intro x. unfold sin. destruct (exist_sin (Rsqr x)) as [l Hl]. unfold sin_in in Hl. apply (ser_ext (fun n => x*(sin_n n*Rsqr x^n))). intro n. rewrite pow_add,pow_Rsqr. ring. apply ser_scal. now apply inf_ser. Qed.
Lemma An_c1 (F:R->R) d : An (fun X => F (X 0%nat)) -> An d -> d z0 = 0 -> An (fun X => F (d X)).
Proof. intros H Hd Z. pose proof (An_comp (fun X => F (X 0%nat)) 1 (fun i X => match i with O => d X | _ => 0 end) H) as Q. cbv beta iota in Q. apply Q. intros i Hi. replace i with 0%nat by lia. auto. intros i X Hi. destruct i; [lia|reflexivity]. Qed.
Definition dl_ (b:nat->nat->R) (c:nat) (X:vec) : R := (b c 0%nat*(X 0%nat*X 0%nat+X 2%nat*X 2%nat)+b c 1%nat*(X 1%nat*X 1%nat+X 3%nat*X 3%nat))/2.
Lemma dl_an b c : An (dl_ b c) /\ dl_ b c z0 = 0.
Proof. split. unfold dl_,Rdiv. apply An_mult; [|apply An_cst]. repeat first [apply An_plus|apply An_scal|apply An_mult|apply An_var]. unfold dl_,z0. field. Qed.
Lemma ww_dl al b c X : ww al b c X/2 = co c al/2+dl_ b c X. Proof. unfold ww,dl_. field. Qed.
Lemma An_ws al b c : An (fun X => cos (ww al b c X/2)) /\ An (fun X => sin (ww al b c X/2)).
Proof. destruct (dl_an b c) as [h1 h2]. pose proof (An_c1 cos _ An_cos h1 h2) as hc. pose proof (An_c1 sin _ An_sin h1 h2) as hs. split.
 - apply (An_ext' (fun X => cos (co c al/2)*cos (dl_ b c X)-sin (co c al/2)*sin (dl_ b c X))). intro X. now rewrite ww_dl,cos_plus. apply An_minus; now apply An_scal.
 - apply (An_ext' (fun X => sin (co c al/2)*cos (dl_ b c X)+cos (co c al/2)*sin (dl_ b c X))). intro X. now rewrite ww_dl,sin_plus. apply An_plus; now apply An_scal. Qed.
Theorem An_RR al b j : An (RR al b j).
Proof. destruct (An_ws al b 0) as [c0 s0]. destruct (An_ws al b 1) as [c1 s1]. destruct j as [|[|[|j]]]; unfold RR; [apply An_minus|apply An_minus|apply An_plus|apply An_plus]; apply An_mult; auto; apply An_var. Qed.
