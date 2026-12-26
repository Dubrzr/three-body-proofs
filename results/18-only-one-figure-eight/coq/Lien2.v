(* Unicite pour les equations de Newton des positions relatives, avec un changement de temps donne la(tau). *)
From Coq Require Import Reals ZArith Lra Lia Psatz List. From Coquelicot Require Import Coquelicot.
Require Import Gen1 Gen2 Gen5 Bloc4 Flot. Import ListNotations. Open Scope R_scope.
Lemma gron_vec n (y z dy dz:R->nat->R) K a b t0 : 0<=K -> a<=t0<=b -> (forall t i, a<=t<=b -> (i<n)%nat -> is_derive (fun t => y t i) t (dy t i)) -> (forall t i, a<=t<=b -> (i<n)%nat -> is_derive (fun t => z t i) t (dz t i)) ->
 (forall t D, a<=t<=b -> 0<=D -> (forall i, (i<n)%nat -> Rabs (y t i-z t i)<=D) -> forall i, (i<n)%nat -> Rabs (dy t i-dz t i)<=K*D) -> (forall i, (i<n)%nat -> y t0 i = z t0 i) -> forall t i, a<=t<=b -> (i<n)%nat -> y t i = z t i.
Proof. intros Kp H0 Dy Dz L E0 t1 i1 H1 Hi1. set (di := fun t i => y t i-z t i). set (dc := fun t i => dy t i-dz t i).
 set (En := fun t => som n (fun i => di t i^2)). set (dE := fun t => som n (fun i => 2*di t i*dc t i)).
 assert (E1: forall t, 0<=En t) by (intro t; apply som_pos; intros; apply pow2_ge_0).
 assert (Un: forall t i, (i<n)%nat -> di t i^2<=En t). { intros t i Hi. apply (som_un n (fun i => di t i^2) i); auto. intros; apply pow2_ge_0. }
 assert (DE: forall t, a<=t<=b -> is_derive En t (dE t)). { intros t Ht. apply (som_der n (fun t i => di t i^2)). intros i Hi. eapply dval. apply (is_derive_pow (fun t => di t i) 2 t (dc t i)). apply dsub; [now apply Dy|now apply Dz]. simpl. ring. }
 assert (BD: forall t, a<=t<=b -> Rabs (dE t)<=(INR n*(2*K))*En t).
 { intros t Ht. set (D := sqrt (En t)). assert (D0: 0<=D) by apply sqrt_pos. assert (DD: D*D = En t) by (apply sqrt_sqrt; auto).
   assert (Pd: forall i, (i<n)%nat -> Rabs (y t i-z t i)<=D). { intros i Hi. change (y t i-z t i) with (di t i). unfold D. rewrite <- sqrt_Rsqr_abs. apply sqrt_le_1_alt. unfold Rsqr. pose proof (Un t i Hi). simpl in *. lra. }
   pose proof (L t D Ht D0 Pd) as Lc. unfold dE. eapply Rle_trans; [apply som_abs|]. eapply Rle_trans; [apply (som_le n _ (fun _ => 2*K*En t))|rewrite som_cst; right; ring]. intros i Hi.
   rewrite !Rabs_mult,(Rabs_right 2) by lra. rewrite <- DD. replace (2*K*(D*D)) with (2*D*(K*D)) by ring. apply Rmult_le_compat; auto using Rabs_pos. apply Rmult_le_pos; [lra|apply Rabs_pos]. apply Rmult_le_compat_l; [lra|]. apply (Pd i Hi). apply (Lc i Hi). }
 assert (Z0: En t0 = 0). { unfold En. rewrite <- (Rmult_0_r (INR n)),<- (som_cst n 0). apply Rle_antisym; apply som_le; intros i Hi; unfold di; rewrite !(E0 i Hi); right; ring. }
 pose proof (gron En dE (INR n*(2*K)) a b t0 t1 ltac:(apply Rmult_le_pos; [apply pos_INR|lra]) H0 H1 DE BD Z0) as Z1.
 pose proof (Un t1 i1 Hi1) as Q. unfold di in Q. pose proof (pow2_ge_0 (y t1 i1-z t1 i1)). assert (W: y t1 i1-z t1 i1 = 0) by nra. lra. Qed.
(* variables : 0,1 : Q1 ; 2,3 : Q2 ; 4,5 : v2 ; 6,7 : v3 ; 8,9,10 : inverses des distances ; 11 : la *)
Definition p_new : list op := [Su 6 4; Su 8 6; Fa (2)%Z 8; Ad 7 0; Fa (-1)%Z 0; Fa (2)%Z 12; Ad 11 0; Fa (-1)%Z 0; Fa (2)%Z 12; Ad 0 15; Fa (2)%Z 15; Ad 0 18; Ad 12 14; Fa (-1)%Z 0; Ad 15 17; Fa (-1)%Z 0; Mu 24 24; Mu 0 25; Mu 27 27; Mu 0 28; Mu 30 30; Mu 0 31; Mu 33 21; Mu 34 21; Mu 35 19; Mu 36 17; Mu 26 8; Mu 13 5; Su 1 0; Mu 40 0; Mu 31 12; Mu 15 9; Su 1 0; Mu 44 0; Mu 36 14; Mu 35 17; Su 1 0; Mu 48 0; Mu 41 18; Mu 40 21; Su 1 0; Mu 52 0; Mu 42 41; Mu 44 41; Ad 1 0; Mu 0 27; Mu 57 0; Fa (-1)%Z 0; Mu 50 43; Mu 52 41; Ad 1 0; Mu 0 31; Mu 63 0; Fa (-1)%Z 0; Mu 40 44; Mu 39 43; Ad 1 0; Mu 0 35; Mu 69 0; Fa (-1)%Z 0].
Definition o_new : list nat := [37; 36; 35; 34; 30; 26; 22; 18; 12; 6; 0; 0]%nat.
Definition Gn (l:R) (y:nat->R) (i:nat) : R := let q1 k := y k in let q2 k := y (2+k)%nat in let v2 k := y (4+k)%nat in let v3 k := y (6+k)%nat in let q3 k := -(q1 k+q2 k) in let e1 := y 8%nat in let e2 := y 9%nat in let e3 := y 10%nat in
 match i with 0 => (l*(v3 0%nat-v2 0%nat))%R | 1 => (l*(v3 1%nat-v2 1%nat))%R | 2 => (-l*(v2 0%nat+2*v3 0%nat))%R | 3 => (-l*(v2 1%nat+2*v3 1%nat))%R
 | 4 => (l*(q1 0%nat*e1^3-q3 0%nat*e3^3))%R | 5 => (l*(q1 1%nat*e1^3-q3 1%nat*e3^3))%R | 6 => (l*(q2 0%nat*e2^3-q1 0%nat*e1^3))%R | 7 => (l*(q2 1%nat*e2^3-q1 1%nat*e1^3))%R
 | 8 => (-l*(q1 0%nat*(v3 0%nat-v2 0%nat)+q1 1%nat*(v3 1%nat-v2 1%nat))*e1^3)%R | 9 => (l*(q2 0%nat*(v2 0%nat+2*v3 0%nat)+q2 1%nat*(v2 1%nat+2*v3 1%nat))*e2^3)%R | 10 => (-l*(q3 0%nat*(2*v2 0%nat+v3 0%nat)+q3 1%nat*(2*v2 1%nat+v3 1%nat))*e3^3)%R | _ => 0%R end%nat.
Definition en12 (l:R) (y:nat->R) : env R := fun i _ => if Nat.ltb i 11 then y i else l.
Lemma okN : okp 12 p_new. Proof. apply okpb_ok. vm_compute. reflexivity. Qed.
Lemma GnE l y i : (i<11)%nat -> evR p_new (en12 l y) (nth i o_new 0%nat) false = Gn l y i.
Proof. intro H. do 11 (destruct i as [|i]; [lazy -[Rplus Rminus Rmult Ropp IZR pow]; ring|]). lia. Qed.
Theorem unic_new (y z:R->nat->R) (la:R->R) a b t0 : a<=t0<=b -> (forall t, a<=t<=b -> continuous la t) -> (forall t i, a<=t<=b -> (i<11)%nat -> is_derive (fun t => y t i) t (Gn (la t) (y t) i)) -> (forall t i, a<=t<=b -> (i<11)%nat -> is_derive (fun t => z t i) t (Gn (la t) (z t) i)) -> (forall i, (i<11)%nat -> y t0 i = z t0 i) -> forall t i, a<=t<=b -> (i<11)%nat -> y t i = z t i.
Proof. intros H0 Cl Dy Dz E0. assert (ab: a<=b) by lra. destruct (majf la a b ab Cl) as [Ml [Ml0 Bl]].
 assert (Cz: forall w, (forall t i, a<=t<=b -> (i<11)%nat -> is_derive (fun t => w t i) t (Gn (la t) (w t) i)) -> exists M, 0<=M /\ forall t i, a<=t<=b -> (i<11)%nat -> Rabs (w t i)<=M).
 { intros w Hw. destruct (majn 11 (fun t i _ => w t i) a b ab) as [M [M0 HM]]. intros t i s Ht Hi. eapply cont_der. now apply Hw. exists M. split; auto. intros t i Ht Hi. exact (HM t Ht i false Hi). }
 destruct (Cz y Dy) as [m1 [m1p B1]]. destruct (Cz z Dz) as [m2 [m2p B2]]. destruct (ev_lip p_new 12 (Ml+m1+m2) okN ltac:(lra)) as [M' [K [_ [Kp L]]]].
 apply (gron_vec 11 y z (fun t i => Gn (la t) (y t) i) (fun t i => Gn (la t) (z t) i) K a b t0); auto. intros t D Ht D0 HD i Hi. rewrite <- !GnE by auto.
 assert (Oi: (nth i o_new 0<length p_new+12)%nat) by (do 11 (destruct i as [|i]; [vm_compute; lia|]); lia).
 apply (L (en12 (la t) (y t)) (en12 (la t) (z t)) D D0); auto.
 - intros j s Hj. unfold en12. destruct (Nat.ltb_spec j 11). pose proof (B1 t j Ht H). lra. pose proof (Bl t Ht). lra.
 - intros j s Hj. unfold en12. destruct (Nat.ltb_spec j 11). pose proof (B2 t j Ht H). lra. pose proof (Bl t Ht). lra.
 - intros j s Hj. unfold en12. destruct (Nat.ltb_spec j 11). now apply HD. unfold Rminus. rewrite Rplus_opp_r,Rabs_R0. exact D0. Qed.
