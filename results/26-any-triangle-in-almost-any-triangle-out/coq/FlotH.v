(* Le mouvement, vers l'avenir seulement : il existe jusqu'au temps T si l'on sait d'avance que les solutions restent bornees jusque-la ; et il depend continument du depart. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool. From Coquelicot Require Import Coquelicot.
Require Import Gen1 Gen2 Gen5 Local Flot. Import ListNotations. Open Scope R_scope.
Section FH.
Variables (d:nat)(p:list op)(out:nat->nat).
Hypothesis Op : okp d p. Hypothesis Oo : forall i, (i<d)%nat -> (out i<length p+d)%nat. Hypothesis Pu : forallb puro p = true.
Notation vec := (nat->R). Notation sv_ := (sv d p out). Notation eqd_ := (eqd d). Notation ch_ := (ch p out).
Theorem existe_H M : 0<=M -> exists h, 0<h /\ forall (x:vec) T, 0<T -> (forall i, (i<d)%nat -> Rabs (x i)<=M) ->
 (forall f A B, A<0<B -> B<=T -> sv_ f A B -> eqd_ (f 0) x -> forall t, 0<=t<B -> forall i, (i<d)%nat -> Rabs (f t i)<=M) -> exists f, sv_ f (-h) T /\ eqd_ (f 0) x.
Proof. intro M0. destruct (sv_loc d p out Op Oo Pu M M0) as [h [h0 Lo]]. exists h. split; auto. intros x T T0 Hx AP.
 assert (G: forall n, exists f, sv_ f (-h) (Rmin T (h+INR n*(h/2))) /\ eqd_ (f 0) x).
 { induction n as [|n IH].
   - destruct (Lo x Hx) as [f [S E]]. exists f. split; auto. eapply sv_inc; [| |exact S]; pose proof (Rmin_r T (h+INR 0*(h/2))); simpl INR in *; lra.
   - destruct IH as [f [S E]]. rewrite S_INR. pose proof (pos_INR n) as Pn. set (a := h+INR n*(h/2)) in *. assert (Ha: h<=a) by (unfold a; assert (0<=INR n*(h/2)) by (apply Rmult_le_pos; lra); lra). replace (h+(INR n+1)*(h/2)) with (a+h/2) by (unfold a; ring).
     destruct (Rle_dec T a) as [L|L]. rewrite Rmin_left in S by lra. rewrite Rmin_left by lra. now exists f. rewrite Rmin_right in S by lra.
     destruct (Lo (f (a-h/2))) as [g [Sg Eg]]. intros i Hi. apply (AP f (-h) a); auto; lra.
     destruct (sv_colle d p out Op Oo Pu f (fun t => g (t-(a-h/2))) (a-h/2) (-h) (a+h/2) (h/2)) as [k [Sk [K1 K2]]]; try lra. eapply sv_inc; [| |exact S]; lra. eapply sv_inc; [| |apply (sv_dec d p out Pu g _ _ (a-h/2) Sg)]; lra.
     { intros i Hi. replace (a-h/2-(a-h/2)) with 0 by ring. symmetry. now apply Eg. }
     exists k. split. eapply sv_inc; [| |exact Sk]; pose proof (Rmin_r T (a+h/2)); lra. intros i Hi. rewrite (K1 0 ltac:(lra)). now apply E. }
 destruct (nfloor_ex (T/(h/2))) as [n [_ Hn]]. apply Rmult_le_pos; [lra|apply Rlt_le,Rinv_0_lt_compat; lra]. destruct (G (S n)) as [f [Sf E]]. assert (Q: T<h+INR (Datatypes.S n)*(h/2)). { rewrite S_INR. apply (Rmult_lt_compat_r (h/2)) in Hn; [|lra]. unfold Rdiv at 1 in Hn. rewrite Rmult_assoc,Rinv_l in Hn by lra. lra. }
 rewrite Rmin_left in Sf by lra. now exists f. Qed.
Theorem lip_H M T : 0<=M -> 0<T -> exists K, 0<=K /\ forall f g A B D, A<0 -> T<B -> sv_ f A B -> sv_ g A B -> (forall t, 0<=t<=T -> forall i, (i<d)%nat -> Rabs (f t i)<=M /\ Rabs (g t i)<=M) -> 0<=D -> (forall i, (i<d)%nat -> Rabs (f 0 i-g 0 i)<=D) ->
 forall t, 0<=t<=T -> forall i, (i<d)%nat -> Rabs (f t i-g t i)<=K*D.
Proof. intros M0 T0. destruct (ev_lip p d M Op M0) as [M' [K [_ [Kp L]]]]. set (K' := INR d*(2*K)). assert (K'0: 0<=K') by (unfold K'; apply Rmult_le_pos; [apply pos_INR|lra]).
 exists (sqrt (INR d*exp (K'*T))). split. apply sqrt_pos. intros f g A B D HA HB Sf Sg Bd D0 Hd.
 set (di := fun t i => f t i-g t i). set (dc := fun t i => ch_ (f t) i-ch_ (g t) i). set (En := fun t => som d (fun i => di t i^2)). set (dE := fun t => som d (fun i => 2*di t i*dc t i)).
 assert (P0: forall t i, 0<=di t i^2) by (intros; apply pow2_ge_0). assert (E1: forall t, 0<=En t) by (intro t; apply som_pos; intros; apply P0). assert (Un: forall t i, (i<d)%nat -> di t i^2<=En t) by (intros t i Hi; apply (som_un d (fun i => di t i^2)); auto).
 assert (DE: forall t, 0<=t<=T -> is_derive En t (dE t)). { intros t Ht. apply (som_der d (fun t i => di t i^2)). intros i Hi. assert (Q: is_derive (fun t => di t i) t (dc t i)) by (apply (is_derive_minus (fun t => f t i) (fun t => g t i)); [apply Sf|apply Sg]; auto; lra). evar_last. apply (is_derive_pow _ 2 t _ Q). simpl. ring. }
 assert (BD: forall t, 0<=t<=T -> Rabs (dE t)<=K'*En t).
 { intros t Ht. set (N := sqrt (En t)). assert (N0: 0<=N) by apply sqrt_pos. assert (DD: N*N = En t) by (apply sqrt_sqrt; auto).
   assert (Pd: forall i, (i<d)%nat -> Rabs (di t i)<=N). { intros i Hi. unfold N. rewrite <- sqrt_Rsqr_abs. apply sqrt_le_1_alt. unfold Rsqr. pose proof (Un t i Hi). simpl in *. lra. }
   assert (Lc: forall i, (i<d)%nat -> Rabs (dc t i)<=K*N). { intros i Hi. apply (L (fun i _ => f t i) (fun i _ => g t i) N N0); auto. intros j r Hj. now apply Bd. intros j r Hj. now apply Bd. intros j r Hj. now apply Pd. }
   unfold dE. eapply Rle_trans; [apply som_abs|]. eapply Rle_trans; [apply (som_le d _ (fun _ => 2*K*En t))|rewrite som_cst; unfold K'; right; ring]. intros i Hi.
   rewrite !Rabs_mult,(Rabs_right 2) by lra. rewrite <- DD. replace (2*K*(N*N)) with (2*N*(K*N)) by ring. apply Rmult_le_compat; auto using Rabs_pos. apply Rmult_le_pos; [lra|apply Rabs_pos]. apply Rmult_le_compat_l; [lra|]. now apply Pd. }
 intros t Ht i Hi. pose proof (gron2 En dE K' 0 T 0 t K'0 ltac:(lra) Ht DE BD) as G. assert (I0: En 0<=INR d*(D*D)). { unfold En. rewrite <- (som_cst d (D*D)). apply som_le. intros j Hj. unfold di. pose proof (Hd j Hj) as H. rewrite <- (Rabs_right D) in H by lra. apply Rsqr_le_abs_1 in H. unfold Rsqr in H. simpl. lra. }
 assert (Ex: exp (K'*Rabs (t-0))<=exp (K'*T)). { destruct (Req_dec (K'*Rabs (t-0)) (K'*T)) as [->|n]. lra. apply Rlt_le,exp_increasing. assert (K'*Rabs (t-0)<=K'*T); [|lra]. apply Rmult_le_compat_l; auto. apply Rabs_le. lra. }
 set (Q := INR d*exp (K'*T)). assert (Q0: 0<=Q) by (unfold Q; apply Rmult_le_pos; [apply pos_INR|apply Rlt_le,exp_pos]). change (Rabs (di t i)<=sqrt Q*D). rewrite <- (sqrt_square D D0) at 1. rewrite <- sqrt_mult by nra. rewrite <- sqrt_Rsqr_abs. apply sqrt_le_1_alt. unfold Rsqr. pose proof (Un t i Hi) as H. simpl in H.
 assert (En 0*exp (K'*Rabs (t-0))<=(INR d*(D*D))*exp (K'*T)) by (apply Rmult_le_compat; auto; apply Rlt_le,exp_pos). unfold Q. lra. Qed.
End FH.
