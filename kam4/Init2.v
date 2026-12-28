(* L'etat de depart : cercles, leurs derivees, leurs reperes, l'inverse exact, la torsion exacte. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List. From Coquelicot Require Import Coquelicot. Require Import Serie Alg Four Four2 Deriv Div Div2 Subst Subst2 Ordre Appli Etat Echelle Init. Import ListNotations. Open Scope R_scope.
Section G.
Context {L:Type} {cb:(L->R)->R->Prop}. Hypothesis C : calg cb.
Notation bd := (@bd L cb).
Definition fc (c:nat) : freq := match c with O => (1,0)%Z | _ => (0,1)%Z end.
Lemma ph_fc c x : ph (fc c) x = co c x. Proof. unfold ph,fc,co. destruct c; cbn [fst snd]; ring. Qed.
Lemma nf_fc c : nf (fc c) = 1. Proof. unfold nf,fc. destruct c; reflexivity. Qed.
Definition ev2 (c:nat) (f g:L->R) (p:L*(R*R)) : R := f (fst p)*cos (co c (snd p))+g (fst p)*sin (co c (snd p)).
Lemma bd_on r c f g m n : cb f m -> cb g n -> bd r (ev2 c f g) ((m+n)*exp r).
Proof. intros H K. exists (fun n0 => match n0 with O => [Tm (fc c) f g (m+n)] | _ => [] end). split; [|split].
 - intros [|n0]; [|apply okl_n]. apply okl_c; [|apply okl_n]. exists m,n. cbn [ta tb tm]. split. exact H. split. exact K. lra.
 - intro p. match goal with |- ser ?g0 _ => apply (ser_val g0 (g0 0%nat)); [apply (ser_un g0); reflexivity|] end. unfold evl,ev,ev2. cbn [fold_right tk ta tb]. rewrite ph_fc. ring.
 - exists ((m+n)*exp r). split; [|lra]. match goal with |- ser ?g0 _ => apply (ser_val g0 (g0 0%nat)); [apply (ser_un g0); reflexivity|] end. unfold wl. cbn [fold_right tk tm]. rewrite nf_fc,Rmult_1_r. ring. Qed.
Variables (rd:nat->L->R)(h:nat->L->R)(m1:R).
Hypotheses (Hr:forall c, cb (rd c) 3)(Hi:forall c, cb (fun l => /rd c l) 2)(Hh:forall c, cb (fun l => cos (h c l)) m1 /\ cb (fun l => sin (h c l)) m1)(m1p:1<=m1).
Definition Z : L*(R*R)->R := fun _ => 0.
Definition KK (i:nat) := match i with 0%nat => ev2 0 (fun l => rd 0 l*cos (h 0 l)) (fun l => -(rd 0 l*sin (h 0 l))) | 1%nat => ev2 1 (fun l => rd 1 l*cos (h 1 l)) (fun l => -(rd 1 l*sin (h 1 l)))
 | 2%nat => ev2 0 (fun l => rd 0 l*sin (h 0 l)) (fun l => rd 0 l*cos (h 0 l)) | 3%nat => ev2 1 (fun l => rd 1 l*sin (h 1 l)) (fun l => rd 1 l*cos (h 1 l)) | _ => Z end.
Definition UU (i c:nat) := match i,c with 0%nat,0%nat => ev2 0 (fun l => -(rd 0 l*sin (h 0 l))) (fun l => -(rd 0 l*cos (h 0 l))) | 2%nat,0%nat => ev2 0 (fun l => rd 0 l*cos (h 0 l)) (fun l => -(rd 0 l*sin (h 0 l)))
 | 1%nat,1%nat => ev2 1 (fun l => -(rd 1 l*sin (h 1 l))) (fun l => -(rd 1 l*cos (h 1 l))) | 3%nat,1%nat => ev2 1 (fun l => rd 1 l*cos (h 1 l)) (fun l => -(rd 1 l*sin (h 1 l))) | _,_ => Z end.
Definition NN (i c:nat) := match i,c with 0%nat,0%nat => ev2 0 (fun l => cos (h 0 l)) (fun l => -sin (h 0 l)) | 2%nat,0%nat => ev2 0 (fun l => sin (h 0 l)) (fun l => cos (h 0 l))
 | 1%nat,1%nat => ev2 1 (fun l => cos (h 1 l)) (fun l => -sin (h 1 l)) | 3%nat,1%nat => ev2 1 (fun l => sin (h 1 l)) (fun l => cos (h 1 l)) | _,_ => Z end.
Definition QQ (i j:nat) := match i,j with 0%nat,0%nat => ev2 0 (fun l => -(/rd 0 l*sin (h 0 l))) (fun l => -(/rd 0 l*cos (h 0 l))) | 0%nat,2%nat => ev2 0 (fun l => /rd 0 l*cos (h 0 l)) (fun l => -(/rd 0 l*sin (h 0 l)))
 | 1%nat,1%nat => ev2 1 (fun l => -(/rd 1 l*sin (h 1 l))) (fun l => -(/rd 1 l*cos (h 1 l))) | 1%nat,3%nat => ev2 1 (fun l => /rd 1 l*cos (h 1 l)) (fun l => -(/rd 1 l*sin (h 1 l)))
 | 2%nat,0%nat => ev2 0 (fun l => cos (h 0 l)) (fun l => -sin (h 0 l)) | 2%nat,2%nat => ev2 0 (fun l => sin (h 0 l)) (fun l => cos (h 0 l))
 | 3%nat,1%nat => ev2 1 (fun l => cos (h 1 l)) (fun l => -sin (h 1 l)) | 3%nat,3%nat => ev2 1 (fun l => sin (h 1 l)) (fun l => cos (h 1 l)) | _,_ => Z end.
Lemma c_cs c : cb (fun l => cos (h c l)) m1 /\ cb (fun l => -sin (h c l)) m1 /\ cb (fun l => sin (h c l)) m1.
Proof. destruct (Hh c) as [H K]. split; auto. split; auto. now apply (b_opp C). Qed.
Lemma c_r c : cb (fun l => rd c l*cos (h c l)) (3*m1) /\ cb (fun l => -(rd c l*cos (h c l))) (3*m1) /\ cb (fun l => rd c l*sin (h c l)) (3*m1) /\ cb (fun l => -(rd c l*sin (h c l))) (3*m1).
Proof. destruct (Hh c) as [H K]. repeat split; try apply (b_opp C); apply (ca_mul _ C); auto. Qed.
Lemma c_i c : cb (fun l => /rd c l*cos (h c l)) (3*m1) /\ cb (fun l => -(/rd c l*cos (h c l))) (3*m1) /\ cb (fun l => /rd c l*sin (h c l)) (3*m1) /\ cb (fun l => -(/rd c l*sin (h c l))) (3*m1).
Proof. destruct (Hh c) as [H K]. assert (E: 2*m1<=3*m1) by lra. repeat split; try apply (b_opp C); apply (b_le C _ (2*m1)); auto; apply (ca_mul _ C (fun l => /rd c l)); auto. Qed.
Lemma on3 r c f g : 0<=r<=1 -> cb f (3*m1) -> cb g (3*m1) -> bd r (ev2 c f g) (18*m1).
Proof. intros r1 H K. eapply (b_le_ (cb:=cb)); [|exact (bd_on r c f g _ _ H K)]. assert (E: exp r<=3). { apply Rle_trans with (exp 1). destruct (proj2 r1) as [r2| ->]; [now apply Rlt_le,exp_increasing|lra]. apply exp_le_3. } pose proof (exp_pos r). replace (18*m1) with ((3*m1+3*m1)*3) by ring. apply Rmult_le_compat_l; lra. Qed.
Lemma on1 r c f g : 0<=r<=1 -> cb f m1 -> cb g m1 -> bd r (ev2 c f g) (18*m1). Proof. intros r1 H K. apply on3; auto; apply (b_le C _ m1); auto; lra. Qed.
Lemma on0 r : 0<=r -> bd r Z (18*m1). Proof. intro r0. apply (b_le_ _ _ 0). lra. apply (b_0 (bd_calg C r r0)). Qed.
Lemma KKb r i : 0<=r<=1 -> bd r (KK i) (18*m1). Proof. intro r1. destruct i as [|[|[|[|i]]]]; cbn [KK]; try (apply on0; lra); apply on3; auto; apply c_r. Qed.
Lemma UUb r i c : 0<=r<=1 -> bd r (UU i c) (18*m1). Proof. intro r1. destruct i as [|[|[|[|i]]]]; destruct c as [|[|c]]; cbn [UU]; try (apply on0; lra); apply on3; auto; apply c_r. Qed.
Lemma NNb r i c : 0<=r<=1 -> bd r (NN i c) (18*m1). Proof. intro r1. destruct i as [|[|[|[|i]]]]; destruct c as [|[|c]]; cbn [NN]; try (apply on0; lra); apply on1; auto; apply c_cs. Qed.
Lemma QQb r i j : 0<=r<=1 -> bd r (QQ i j) (18*m1). Proof. intro r1. destruct i as [|[|[|[|i]]]]; destruct j as [|[|[|[|j]]]]; cbn [QQ]; try (apply on0; lra); try (apply on3; auto; apply c_i); apply on1; auto; apply c_cs. Qed.
(* derivee dans la direction c de l'angle *)
Lemma UUd i c : (i<4)%nat -> (c<2)%nat -> isd c (KK i) (UU i c).
Proof. intros Hi' Hc l x t. destruct i as [|[|[|[|i]]]]; try lia; destruct c as [|[|c]]; try lia; cbn [KK UU]; unfold ev2,Z,along,vc,co; cbn [fst snd]; auto_derive; auto; ring. Qed.
(* parite autour de -h *)
Lemma KKp i l x : (i<4)%nat -> KK i (l,(-fst x-2*h 0 l,-snd x-2*h 1 l)) = sig i*KK i (l,x).
Proof. intro Hi'. assert (A: forall a u y, a*cos u*cos (-y-2*u)+-(a*sin u)*sin (-y-2*u) = a*cos u*cos y+-(a*sin u)*sin y). { intros. replace (a*cos u*cos (-y-2*u)+-(a*sin u)*sin (-y-2*u)) with (a*(cos (-y-2*u)*cos u-sin (-y-2*u)*sin u)) by ring. rewrite <- cos_plus. replace (-y-2*u+u) with (-(y+u)) by ring. rewrite cos_neg,cos_plus. ring. }
 assert (B: forall a u y, a*sin u*cos (-y-2*u)+a*cos u*sin (-y-2*u) = -(a*sin u*cos y+a*cos u*sin y)). { intros. replace (a*sin u*cos (-y-2*u)+a*cos u*sin (-y-2*u)) with (a*(sin (-y-2*u)*cos u+cos (-y-2*u)*sin u)) by ring. rewrite <- sin_plus. replace (-y-2*u+u) with (-(y+u)) by ring. rewrite sin_neg,sin_plus. ring. }
 destruct i as [|[|[|[|i]]]]; try lia; cbn [KK]; unfold ev2,co,sig; cbn [fst snd Nat.ltb Nat.leb]; rewrite ?A,?B; ring. Qed.
Lemma NNp i c l x : (i<4)%nat -> (c<2)%nat -> NN i c (l,(-fst x-2*h 0 l,-snd x-2*h 1 l)) = sig i*NN i c (l,x).
Proof. intros Hi' Hc. assert (A: forall u y, cos u*cos (-y-2*u)+-sin u*sin (-y-2*u) = cos u*cos y+-sin u*sin y). { intros. replace (cos u*cos (-y-2*u)+-sin u*sin (-y-2*u)) with (cos (-y-2*u)*cos u-sin (-y-2*u)*sin u) by ring. rewrite <- cos_plus. replace (-y-2*u+u) with (-(y+u)) by ring. rewrite cos_neg,cos_plus. ring. }
 assert (B: forall u y, sin u*cos (-y-2*u)+cos u*sin (-y-2*u) = -(sin u*cos y+cos u*sin y)). { intros. replace (sin u*cos (-y-2*u)+cos u*sin (-y-2*u)) with (sin (-y-2*u)*cos u+cos (-y-2*u)*sin u) by ring. rewrite <- sin_plus. replace (-y-2*u+u) with (-(y+u)) by ring. rewrite sin_neg,sin_plus. ring. }
 destruct i as [|[|[|[|i]]]]; try lia; destruct c as [|[|c]]; try lia; cbn [NN]; unfold ev2,co,sig,Z; cbn [fst snd Nat.ltb Nat.leb]; rewrite ?A,?B; ring. Qed.
(* l'inverse exact *)
Lemma inv4 i j p : (i<4)%nat -> (j<4)%nat -> (forall c l, rd c l<>0) -> UU i 0 p*QQ 0 j p+UU i 1 p*QQ 1 j p+NN i 0 p*QQ 2 j p+NN i 1 p*QQ 3 j p = dl i j.
Proof. intros Hi' Hj H. pose proof (H 0%nat (fst p)) as r0. pose proof (H 1%nat (fst p)) as r1.
 assert (E: forall u y:R, (cos u*cos u+sin u*sin u)*(cos y*cos y+sin y*sin y) = 1). { intros. pose proof (sin2_cos2 u) as Q1. pose proof (sin2_cos2 y) as Q2. unfold Rsqr in *. nra. }
 pose proof (E (h 0%nat (fst p)) (co 0 (snd p))) as E0. pose proof (E (h 1%nat (fst p)) (co 1 (snd p))) as E1.
 destruct i as [|[|[|[|i]]]]; try lia; destruct j as [|[|[|[|j]]]]; try lia; cbn [UU NN QQ]; unfold ev2,Z,dl; cbn [Nat.eqb]; try ring; try (rewrite <- E0; field; exact r0); try (rewrite <- E1; field; exact r1); field; first [exact r0|exact r1]. Qed.
End G.
