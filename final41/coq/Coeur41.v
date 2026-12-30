(* Resultat XLI. L'inegalite pour la vraie loi de Newton sur le cercle, avec le cas d'egalite. *)
From Coq Require Import Reals Lra Lia Psatz ZArith. From Coquelicot Require Import Coquelicot. Require Import Expo41 Ecarts41 Images41 Bilan41 Fractions41. Open Scope R_scope.
Section C.
Variables (P m:nat->R)(j:nat)(l:R).
Hypothesis P0 : P O = 0. Hypothesis Hd : forall k, (k<=j)%nat -> P k<P (S k).
Hypothesis Hm : forall k, (k<j)%nat -> P (S k)-P k<=m (S k) /\ P (S (S k))-P (S k)<=m (S k).
Hypothesis l0 : 0<l. Hypothesis Tot : l+P (S j) = 2*PI. Hypothesis al' : P (S j)-P j<=l.
Variable c:R. Hypothesis Hc : P 1%nat-P O<=l /\ c=0 \/ l<P 1%nat-P O /\ c=P 1%nat-P O-l.
Theorem inegalite : (forall k, (k<=j)%nat -> P (S k)-P k = l) \/ 0<som (fun k=>m (S k)*(ff (P (S k)+l)-ff (P (S k))-l*fd (P (S k)))) j+l^2*fd l+c*ff l.
Proof. destruct (marge P m j l P0 Hd Hm l0 Tot al' c Hc) as [R|[de [de0 H]]]; [now left|right].
 pose proof (cpos P l c Hc) as c0. pose proof (l2 P j l P0 Hd Tot) as L2.
 set (C:=som (fun k=>Rabs (m (S k))*(2+l)) j+l^2+c). assert (C0: 0<=C). { unfold C. assert (0<=som (fun k=>Rabs (m (S k))*(2+l)) j). { rewrite <-(som_scal 0 (fun _=>0) j) at 1 || idtac. clear - l0. induction j; simpl. lra. assert (0<=Rabs (m (S n))*(2+l)) by (apply Rmult_le_pos; [apply Rabs_pos|lra]). lra. } assert (0<=l^2) by (apply pow_le; lra). lra. }
 destruct (images (de/(2*(C+1)))) as [i Hi]. apply Rdiv_lt_0_compat; lra. set (e:=de/(2*(C+1))) in *. assert (e0: 0<e) by (unfold e; apply Rdiv_lt_0_compat; lra). pose proof (H i) as Hi'. rewrite HA_0 in Hi'. set (M:=S (2*i)) in *.
 assert (eC: e*C<de). { unfold e. apply Rle_lt_trans with (de/(2*(C+1))*(C+1)). apply Rmult_le_compat_l; [left; exact e0|lra]. replace (de/(2*(C+1))*(C+1)) with (de/2) by (field; lra). lra. }
 assert (A1: som (fun k=>m (S k)*(fM M (P (S k)+l)-fM M (P (S k))-l*gM M (P (S k)))) j<=som (fun k=>m (S k)*(ff (P (S k)+l)-ff (P (S k))-l*fd (P (S k)))+e*(Rabs (m (S k))*(2+l))) j).
 { apply som_le. intros k Hk. pose proof (Pb P j l P0 Hd Tot k Hk) as B. destruct (Hi (P (S k)+l) ltac:(lra)) as [_ a]. destruct (Hi (P (S k)) ltac:(lra)) as [b d]. set (X:=fM M (P (S k)+l)-fM M (P (S k))-l*gM M (P (S k))). set (Y:=ff (P (S k)+l)-ff (P (S k))-l*fd (P (S k))).
   assert (Q: Rabs (X-Y)<=e*(2+l)). { replace (X-Y) with ((fM M (P (S k)+l)-ff (P (S k)+l))+-(fM M (P (S k))-ff (P (S k)))+-(l*(gM M (P (S k))-fd (P (S k))))) by (unfold X, Y; ring). eapply Rle_trans. apply Rabs_triang. eapply Rle_trans. apply Rplus_le_compat_r, Rabs_triang. rewrite !Rabs_Ropp, Rabs_mult, (Rabs_pos_eq l) by lra. assert (l*Rabs (gM M (P (S k))-fd (P (S k)))<=l*e) by (apply Rmult_le_compat_l; lra). lra. }
   assert (m (S k)*(X-Y)<=Rabs (m (S k))*(e*(2+l))). { eapply Rle_trans. apply Rle_abs. rewrite Rabs_mult. apply Rmult_le_compat_l. apply Rabs_pos. exact Q. } lra. }
 rewrite som_plus, som_scal in A1. destruct (Hi l ltac:(lra)) as [g1 g2]. apply Rabs_le_between in g1, g2.
 assert (A2: l^2*gM M l<=l^2*(fd l+e)) by (apply Rmult_le_compat_l; [apply pow_le|]; lra). assert (A3: c*fM M l<=c*(ff l+e)) by (apply Rmult_le_compat_l; lra). unfold C in eC. lra. Qed.
End C.
Lemma ff_pos y : 0<y<2*PI -> 0<ff y.
Proof. intro H. unfold ff. pose proof (sin_gt_0 (y/2) ltac:(lra) ltac:(lra)). apply Rinv_0_lt_compat. lra. Qed.
Lemma ff_sym y : ff (2*PI-y) = ff y. Proof. unfold ff. replace ((2*PI-y)/2) with (PI-y/2) by field. now rewrite sin_PI_x. Qed.
Lemma fd_sym y : fd (2*PI-y) = -fd y.
Proof. unfold fd. replace ((2*PI-y)/2) with (PI-y/2) by field. rewrite sin_PI_x, cos_minus, cos_PI, sin_PI. unfold Rdiv. ring. Qed.
Lemma mvt f f' a b : a<b -> (forall x, a<=x<=b -> is_derive f x (f' x)) -> exists x, a<x<b /\ f b-f a = f' x*(b-a).
Proof. intros L H. destruct (MVT_cor2 f f' a b L) as [x [E Hx]]. intros x Hx. apply is_derive_Reals. auto. now exists x. Qed.
Lemma der_fd y : 0<y<2*PI -> is_derive fd y ((1+cos (y/2)^2)/(8*sin (y/2)^3)).
Proof. intro Hy. pose proof (sin_gt_0 (y/2) ltac:(lra) ltac:(lra)) as s. pose proof (sin2_cos2 (y/2)) as q. unfold Rsqr in q. unfold fd. auto_derive. apply Rgt_not_eq. apply Rmult_lt_0_compat; [lra|]. simpl. rewrite Rmult_1_r. apply Rmult_lt_0_compat; exact s. change (y*/2) with (y/2). set (S0:=sin (y/2)) in *. set (C0:=cos (y/2)) in *.
 replace ((1+C0^2)/(8*S0^3)) with (((S0*S0+C0*C0)+C0^2)/(8*S0^3)) by (rewrite q; reflexivity). field. lra. Qed.
Lemma fd_inc a b : 0<a -> a<b -> b<2*PI -> fd a<fd b.
Proof. intros A L B. destruct (mvt fd (fun y=>(1+cos (y/2)^2)/(8*sin (y/2)^3)) a b L) as [x [Hx E]]. intros x Hx. apply der_fd. lra. pose proof (sin_gt_0 (x/2) ltac:(lra) ltac:(lra)) as s.
 assert (0<(1+cos (x/2)^2)/(8*sin (x/2)^3)*(b-a)). { apply Rmult_lt_0_compat; [|lra]. apply Rdiv_lt_0_compat. pose proof (pow2_ge_0 (cos (x/2))). lra. apply Rmult_lt_0_compat. lra. now apply pow_lt. } lra. Qed.
Definition KK l y := ff (y+l)-ff y-l*fd y.
Lemma KK_pos l y : 0<l -> 0<y -> y+l<2*PI -> 0<KK l y.
Proof. intros L Y T. destruct (mvt ff fd y (y+l) ltac:(lra)) as [x [Hx E]]. intros x Hx. apply der_ff. lra. pose proof (fd_inc y x Y ltac:(lra) ltac:(lra)) as I. unfold KK. rewrite E. replace (fd x*(y+l-y)-l*fd y) with (l*(fd x-fd y)) by ring. apply Rmult_lt_0_compat; lra. Qed.
