(* Les cotes et l'aire en fonction de N, rho, iota. *)
From Coq Require Import Reals Lra Lia Psatz Classical. From Coquelicot Require Import Coquelicot. Require Import Outil26 Gen5 Base30 Chaine30 Conc30 Lisse30 Exis30 Euler30 Etat30 Rot30 Triple30 Spin31 Exis31 Conc31 Rel31 Topo31 Relie31 Coupe31 RotS31 Iso31 Hopf31. Open Scope R_scope.
Lemma ns_l e z : (e<3)%nat -> relS z -> ns e z = l1 e z^2+l2 e z^2. Proof. intros He [Rz _]. rewrite <- (dt_n z e Rz He). unfold dt. ring. Qed.
Lemma ns_nio z : relS z -> ns 0 z = (Nw z^2+rh z^2)/4 /\ ns 1 z = (Nw z^2+io z^2)/4 /\ ns 2 z = (rh z^2+io z^2)/4.
Proof. intro Rz. rewrite !ns_l by (auto; lia). destruct Rz as [_ [e0 [e1 [e2 [e3 [e4 e5]]]]]]. replace (l1 0 z) with ((wa z^2-wb z^2+wc z^2-wd z^2)/2) by lra. replace (l1 1 z) with ((wa z^2-wb z^2-wc z^2+wd z^2)/2) by lra. rewrite e1,e3,e4,e5. unfold Nw,rh,io. repeat split; field. Qed.
Definition crs (z:vec) := z 0%nat*z 3%nat-z 1%nat*z 2%nat.
Lemma crs_nio z : relS z -> crs z = -(Nw z*rh z*io z*xi z z)/8.
Proof. intros [Rz [e0 [e1 [e2 [e3 [e4 e5]]]]]]. destruct (Rz 0%nat ltac:(lia)) as [a0 [b0 _]]. destruct (Rz 1%nat ltac:(lia)) as [a1 [b1 _]]. cbn [s1 s2] in a0,b0,a1,b1. unfold crs. rewrite <- a0,<- b0,<- a1,<- b1. replace (l1 0 z) with ((wa z^2-wb z^2+wc z^2-wd z^2)/2) by lra. replace (l1 1 z) with ((wa z^2-wb z^2-wc z^2+wd z^2)/2) by lra. rewrite e1,e3. unfold Nw,rh,io,xi. field. Qed.
(* le motif faible (-,+,-) *)
Definition mf (z:vec) := Nw z<=0 /\ 0<=rh z /\ io z<=0.
Lemma mf_crs z : relS z -> mf z -> crs z<=0.
Proof. intros Rz [A [B C]]. rewrite crs_nio by auto. destruct (xi_n z Rz) as [X _]. assert (0<=(-Nw z)*rh z*(-io z)*xi z z). { apply Rmult_le_pos; [|lra]. apply Rmult_le_pos; [|lra]. apply Rmult_le_pos; lra. } lra. Qed.
Lemma nio_c (g:R->vec) t : cw4 g t -> continuous (fun t => Nw (g t)) t /\ continuous (fun t => rh (g t)) t /\ continuous (fun t => io (g t)) t.
Proof. intros [a [b [c d]]]. unfold Nw,rh,io. split; [|split].
 - apply (ctn (fun t => wa (g t)^2+wb (g t)^2-wc (g t)^2) (fun t => wd (g t)^2)). apply (ctn (fun t => wa (g t)^2+wb (g t)^2) (fun t => wc (g t)^2)). apply (ctp (fun t => wa (g t)^2) (fun t => wb (g t)^2)). now apply (ctsq (fun t => wa (g t))). now apply (ctsq (fun t => wb (g t))). now apply (ctsq (fun t => wc (g t))). now apply (ctsq (fun t => wd (g t))).
 - apply (ctm (fun _ => 2) (fun t => wa (g t)*wc (g t)+wb (g t)*wd (g t))). apply continuous_const. apply (ctp (fun t => wa (g t)*wc (g t)) (fun t => wb (g t)*wd (g t))). now apply (ctm (fun t => wa (g t)) (fun t => wc (g t))). now apply (ctm (fun t => wb (g t)) (fun t => wd (g t))).
 - apply (ctm (fun _ => 2) (fun t => wa (g t)*wd (g t)-wb (g t)*wc (g t))). apply continuous_const. apply (ctn (fun t => wa (g t)*wd (g t)) (fun t => wb (g t)*wc (g t))). now apply (ctm (fun t => wa (g t)) (fun t => wd (g t))). now apply (ctm (fun t => wb (g t)) (fun t => wc (g t))). Qed.
(* le long d'un chemin dont l'aire garde un signe strict apres le depart, le motif reste (-,+,-) *)
Lemma motif_bout (g:R->vec) b : 0<b -> (forall t, 0<=t<=b -> relS (g t)) -> (forall t, 0<=t<=b -> cw4 g t) -> mf (g 0) -> (forall t, 0<t<=b -> crs (g t)<0) -> Nw (g b)<0 /\ 0<rh (g b) /\ io (g b)<0.
Proof. intros b0 Rg Cg [A [B C]] Hc.
 assert (P: forall t, 0<t<=b -> 0<(-Nw (g t))*rh (g t)*(-io (g t))). { intros t Ht. pose proof (Hc t Ht) as H. rewrite crs_nio in H by (apply Rg; lra). destruct (xi_n (g t) (Rg t ltac:(lra))) as [X _]. apply Rnot_le_lt. intro N. assert (((-Nw (g t))*rh (g t)*(-io (g t)))*xi (g t) (g t)<=0) by (apply Rmult_le_0_r; lra). lra. }
 assert (Nz: forall t, 0<t<=b -> Nw (g t)<>0 /\ rh (g t)<>0 /\ io (g t)<>0). { intros t Ht. pose proof (P t Ht) as H. repeat split; intro Z; rewrite Z in H; lra. }
 assert (Cn: forall t, 0<=t<=b -> continuous (fun t => -Nw (g t)) t /\ continuous (fun t => rh (g t)) t /\ continuous (fun t => -io (g t)) t). { intros t Ht. destruct (nio_c g t (Cg t Ht)) as [c1 [c2 c3]]. split; [|split; auto]; now apply (continuous_opp (V:=R_NormedModule)). }
 assert (H0: 0<=0<=b) by lra. assert (Hb: 0<=b<=b) by lra. destruct (ns_nio (g 0) (Rg 0 H0)) as [n0 [n1 n2]]. destruct (Rg 0 H0) as [R0_ _]. destruct (R0_ 0%nat ltac:(lia)) as [_ [_ p0]]. destruct (R0_ 1%nat ltac:(lia)) as [_ [_ p1]]. destruct (R0_ 2%nat ltac:(lia)) as [_ [_ p2]]. rewrite n0 in p0. rewrite n1 in p1. rewrite n2 in p2.
 assert (S: forall f:R->R, (forall t, 0<=t<=b -> continuous f t) -> (forall t, 0<t<=b -> f t<>0) -> 0<f 0 -> 0<f b). { intros f Cf Nf f0. apply (signe_c f 0 b); auto; try lra. intros t Ht. destruct (Req_dec t 0) as [->|N]. lra. apply Nf. lra. }
 pose proof (P b ltac:(lra)) as Pb.
 assert (S1: 0< -Nw (g 0) -> 0< -Nw (g b)). { intro H. apply (S (fun t => -Nw (g t))); auto. intros t Ht. apply (Cn t Ht). intros t Ht. destruct (Nz t Ht) as [z _]. lra. }
 assert (S2: 0<rh (g 0) -> 0<rh (g b)). { intro H. apply (S (fun t => rh (g t))); auto. intros t Ht. apply (Cn t Ht). intros t Ht. now destruct (Nz t Ht) as [_ [z _]]. }
 assert (S3: 0< -io (g 0) -> 0< -io (g b)). { intro H. apply (S (fun t => -io (g t))); auto. intros t Ht. apply (Cn t Ht). intros t Ht. destruct (Nz t Ht) as [_ [_ z]]. lra. }
 set (n := -Nw (g b)) in *. set (r := rh (g b)) in *. set (i := -io (g b)) in *.
 assert (T: forall x y z, 0<x*y*z -> 0<y -> 0<z -> 0<x). { intros x y z H Hy Hz. apply Rnot_le_lt. intro N. assert (x*y*z<=0). { rewrite Rmult_assoc. apply Rmult_le_0_r. auto. left. now apply Rmult_lt_0_compat. } lra. }
 destruct (Rle_lt_or_eq_dec _ _ A) as [a|a]; destruct (Rle_lt_or_eq_dec _ _ B) as [b'|b']; destruct (Rle_lt_or_eq_dec _ _ C) as [c|c].
 - pose proof (S1 ltac:(lra)). pose proof (S2 b'). pose proof (S3 ltac:(lra)). unfold n,r,i in *. lra.
 - pose proof (S1 ltac:(lra)). pose proof (S2 b'). assert (0<i) by (apply (T i r n); auto; replace (i*r*n) with (n*r*i) by ring; auto). unfold n,r,i in *. lra.
 - pose proof (S1 ltac:(lra)). pose proof (S3 ltac:(lra)). assert (0<r) by (apply (T r n i); auto; replace (r*n*i) with (n*r*i) by ring; auto). unfold n,r,i in *. lra.
 - exfalso. rewrite <- b',c in p2. lra.
 - pose proof (S2 b'). pose proof (S3 ltac:(lra)). assert (0<n) by (apply (T n r i); auto). unfold n,r,i in *. lra.
 - exfalso. rewrite a,c in p1. lra.
 - exfalso. rewrite a,<- b' in p0. lra.
 - exfalso. rewrite a,c in p1. lra. Qed.
