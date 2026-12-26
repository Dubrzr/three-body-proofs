(* Du mouvement relatif a l'enonce sur les trois corps. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool FunctionalExtensionality. From Coquelicot Require Import Coquelicot.
Require Import Num Gen1 Gen2 Gen5 Prog2 Pas2 Boule2 Champ2 Flot2 Local Outils Fuite Fuite2 Fuite3 Newton19 Unic19 Total19. Import ListNotations. Open Scope R_scope.
Definition conclusion (m:St.motion) := (forall t, St.newton m t) /\ St.burrau m /\ is_lim (St.apart m) p_infty p_infty /\ (exists B, forall t, St.dist m St.Four St.Five t<=B) /\
 (forall t, 63<=t -> 10+2*(t-63)<=St.apart m t /\ St.dist m St.Four St.Five t<=3/2) /\
 (forall m' T, St.burrau m' -> (forall t, 0<=t<T -> St.newton m' t) -> forall t, 0<=t<T -> St.same_state m' m t).
Lemma apart_S R t : Sx (R t)<=St.apart (mv R) t.
Proof. unfold St.apart. cbn [St.x St.y mv co]. unfold li. set (A := 5/9*R t 0%nat-4/9*R t 2%nat). set (B := 5/9*R t 1%nat-4/9*R t 3%nat).
 match goal with |- _<=sqrt (?a^2+?b^2) => replace a with A by (unfold A; field); replace b with B by (unfold B; field) end.
 assert (E: Sx (R t) = (12*A+35*B)/37) by (unfold Sx,A,B; field). rewrite E. pose proof (pow2_ge_0 ((35*A-12*B)/37)) as K. apply Rle_trans with (sqrt (((12*A+35*B)/37)^2)). rewrite <- Rsqr_pow2,sqrt_Rsqr_abs. apply Rle_abs. apply sqrt_le_1_alt. replace (A^2+B^2) with (((12*A+35*B)/37)^2+((35*A-12*B)/37)^2) by field. lra. Qed.
Theorem fini (R:R->vec) : (forall A, solB R (-A) A) -> eq11 (R 0) (full dep) -> (forall t, bonG (R t)) -> (forall t, eq11 (R (-t)) (trv (R t))) -> (forall t, 63<=t -> 2/3<R t 10%nat /\ 10+2*(t-63)<=Sx (R t)) -> conclusion (mv R).
Proof. intros S R0_ B Sy Es. assert (D45: forall t, St.dist (mv R) St.Four St.Five t = /R t 10%nat) by (intro t; apply (dis R t (B t))).
 assert (F: forall t, 63<=t -> 10+2*(t-63)<=St.apart (mv R) t /\ St.dist (mv R) St.Four St.Five t<=3/2). { intros t Ht. destruct (Es t Ht) as [a b]. split. eapply Rle_trans; [exact b|apply apart_S]. rewrite D45. apply Rlt_le. replace (3/2) with (/(2/3)) by field. apply Rinv_lt_contravar; nra. }
 split; [|split; [|split; [|split; [|split; [exact F|]]]]].
 - intro t. apply newton_mv; auto. intros i Hi. apply (S (Rabs t+1)); auto. pose proof (Rle_abs t). pose proof (Rle_abs (-t)) as K. rewrite Rabs_Ropp in K. lra.
 - split; [|split; [|split]].
   + intros [| |]; cbn [St.vx St.vy mv co]; unfold li; rewrite !R0_ by lia; rewrite !full_dep; split; ring.
   + cbn [St.x St.y mv co]; unfold li; rewrite !R0_ by lia; rewrite !full_dep; split; field.
   + cbn [St.x St.y mv co]; unfold li; rewrite !R0_ by lia; rewrite !full_dep; split; field.
   + cbn [St.x St.y mv co]; unfold li; rewrite !R0_ by lia; rewrite !full_dep; split; field.
 - apply is_lim_spec. intro M. exists (Rmax 63 (M/2+63)). intros t Ht. pose proof (Rmax_l 63 (M/2+63)). pose proof (Rmax_r 63 (M/2+63)). destruct (F t ltac:(lra)) as [a _]. lra.
 - assert (C: forall i, (i<11)%nat -> forall t, -63<=t<=63 -> continuous (fun t => R t i) t) by (intros i Hi t Ht; apply (solB_cont R (-(64)) 64); [exact (S 64)|lra|auto]).
   destruct (majf (fun t => X1 (R t)) (-63) 63 ltac:(lra)) as [M1 [m1 H1]]. { intros t Ht. unfold X1. apply (continuous_plus (V:=R_NormedModule) (fun t => R t 0%nat) (fun t => R t 2%nat)); apply C; auto; lia. }
   destruct (majf (fun t => Y1 (R t)) (-63) 63 ltac:(lra)) as [M2 [m2 H2]]. { intros t Ht. unfold Y1. apply (continuous_plus (V:=R_NormedModule) (fun t => R t 1%nat) (fun t => R t 3%nat)); apply C; auto; lia. }
   exists (M1+M2+3/2). intro t. destruct (Rle_dec (Rabs t) 63) as [L|L].
   + apply Rabs_le_between in L. rewrite D45. destruct (B t) as [_ [_ b1]]. destruct (rr _ _ b1) as [g0 E]. unfold r1 in E. specialize (H1 t L). specialize (H2 t L). cbv beta in H1,H2. set (r := /R t 10%nat) in *. set (a := X1 (R t)) in *. set (b := Y1 (R t)) in *.
     pose proof (Rabs_pos a). pose proof (Rabs_pos b). assert (r<=Rabs a+Rabs b); [|lra]. assert (Q1: a*a = Rabs a*Rabs a) by (rewrite <- Rabs_mult,Rabs_right; [ring|nra]). assert (Q2: b*b = Rabs b*Rabs b) by (rewrite <- Rabs_mult,Rabs_right; [ring|nra]). rewrite Q1,Q2 in E. nra.
   + assert (G: St.dist (mv R) St.Four St.Five t<=3/2). { destruct (Rle_dec 0 t) as [p|p]. rewrite Rabs_right in L by lra. apply F. lra. rewrite Rabs_left in L by lra. rewrite D45. replace (R t 10%nat) with (R (-t) 10%nat). rewrite <- D45. apply F. lra. rewrite (Sy t) by lia. reflexivity. } lra.
 - intros m' T Bu N t Ht. exact (unique_ R m' T S R0_ Bu N t Ht). Qed.
