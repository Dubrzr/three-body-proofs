(* Partir de tout pres d'un choc double : si deux etoiles sont tres proches, et si tout le reste est presque reel, un depart permis est tout pres, pour un cout aussi petit que l'on veut. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool Classical. From Coquelicot Require Import Coquelicot.
Require Import Outil26 Gen5 Base30 Chaine30 Conc30 Exis30 Lisse30 Euler30 Flot30 Conv30 Etat30 Limite30 Rot30 Donnee30 Taille30 Triple30 Lcb30 Paire30 Relev35 Cout35 Depart35. Open Scope R_scope.
Definition emb (pat:nat) (t1 t2 n1 n2:R) : vec := fun i => match pat with
 | 0%nat => match i with 0%nat => n1+t1 | 1%nat => n2+t2 | 2%nat => n1 | 3%nat => n2 | _ => 0 end
 | 1%nat => match i with 0%nat => n1 | 1%nat => n2 | 2%nat => t1 | 3%nat => t2 | _ => 0 end
 | _ => match i with 0%nat => t1 | 1%nat => t2 | 2%nat => n1 | 3%nat => n2 | _ => 0 end end.
(* les trois cotes d'un tel triangle *)
Lemma emb_n pat t1 t2 n1 n2 r : r<=nr t1 t2 -> r<=n1 -> r<=n1-Rabs t1 -> forall e, (e<3)%nat -> r<=ns e (emb pat t1 t2 n1 n2).
Proof. intros A B C. pose proof (nr_x n1 n2) as x1. pose proof (nr_x (n1+t1) (n2+t2)) as x2. pose proof (nr_x (n1-t1) (n2-t2)) as x3. pose proof (Rle_abs n1). pose proof (Rle_abs (n1+t1)). pose proof (Rle_abs (n1-t1)). pose proof (Rle_abs t1). pose proof (Rle_abs (-t1)) as y. rewrite Rabs_Ropp in y.
 destruct pat as [|[|pat]]; apply t3; unfold ns; cbn [s1 s2 emb].
 - lra. - lra. - replace (n1+t1-n1) with t1 by ring. replace (n2+t2-n2) with t2 by ring. auto. - lra. - auto. - lra. - auto. - lra. - replace (nr (t1-n1) (t2-n2)) with (nr (n1-t1) (n2-t2)) by (unfold nr; f_equal; ring). lra. Qed.
Section C.
Variables m1 m2 m3 : R. Hypotheses (M1 : 0<m1) (M2 : 0<m2) (M3 : 0<m3).
Notation Kq := (Kq m1 m2 m3). Notation W := (W m1 m2 m3). Notation Ms := (Ms m1 m2 m3). Notation mu := (mu m1 m2 m3). Notation attl := (attl m1 m2 m3).
Notation smu := (mu 0+mu 1+mu 2).
Lemma smu0 : 0<smu. Proof. pose proof (mu0 m1 m2 m3 M1 M2 M3 0). pose proof (mu0 m1 m2 m3 M1 M2 M3 1). pose proof (mu0 m1 m2 m3 M1 M2 M3 2). lra. Qed.
Lemma Kq_maj v B : 0<=B -> (forall i, (i<4)%nat -> Rabs (v i)<=B) -> Kq v<=4*smu/Ms*(B*B).
Proof. intros B0 H. pose proof (Ms0 m1 m2 m3 M1 M2 M3) as sp. pose proof (H 0%nat ltac:(lia)) as a. pose proof (H 1%nat ltac:(lia)) as b. pose proof (H 2%nat ltac:(lia)) as c. pose proof (H 3%nat ltac:(lia)) as d. apply Rabs_le_between in a. apply Rabs_le_between in b. apply Rabs_le_between in c. apply Rabs_le_between in d.
 assert (Q: forall e, (e<3)%nat -> mu e*(s1 e v^2+s2 e v^2)<=mu e*(8*(B*B))). { intros e He. apply Rmult_le_compat_l. apply Rlt_le; now apply mu0. revert e He. apply t3; cbn [s1 s2]; nra. } pose proof (Q 0%nat ltac:(lia)). pose proof (Q 1%nat ltac:(lia)). pose proof (Q 2%nat ltac:(lia)). unfold Base30.Kq,tr. apply (Rmult_le_reg_r (2*Ms)). lra. unfold Rdiv at 1. rewrite Rmult_assoc,Rinv_l,Rmult_1_r by lra. replace (4*smu/Ms*(B*B)*(2*Ms)) with (8*smu*(B*B)) by (field; lra). lra. Qed.
Lemma W_maj x r : 0<r -> (forall e, (e<3)%nat -> r<=ns e x) -> W 0 x<=smu/r.
Proof. intros r0 H. unfold Base30.W,tr. assert (Q: forall e, (e<3)%nat -> mu e*(/ns e x+0*/ns e x^2)<=mu e*/r). { intros e He. rewrite Rmult_0_l,Rplus_0_r. apply Rmult_le_compat_l. apply Rlt_le; now apply mu0. apply Rinv_le_contravar; auto. } pose proof (Q 0%nat ltac:(lia)). pose proof (Q 1%nat ltac:(lia)). pose proof (Q 2%nat ltac:(lia)). unfold Rdiv. lra. Qed.
(* un segment entre deux triangles de ce genre *)
Lemma seg h pat t1 t2 n1 n2 t1' t2' n1' n2' r D tau X : 0<=h -> 0<tau -> 0<r -> 0<=D -> (forall w, 0<=w<=1 -> r<=nr (t1+w*(t1'-t1)) (t2+w*(t2'-t2)) /\ r<=n1+w*(n1'-n1) /\ r<=n1+w*(n1'-n1)-Rabs (t1+w*(t1'-t1))) -> Rabs (t1'-t1)<=D -> Rabs (t2'-t2)<=D -> Rabs (n1'-n1)<=D -> Rabs (n2'-n2)<=D ->
 rel X -> ext4 X (emb pat t1 t2 n1 n2) -> exists Z, rel Z /\ ext4 Z (emb pat t1' t2' n1' n2') /\ attl h X Z (4*smu/Ms*(2*D*(2*D))/tau+tau*(smu/r+h)).
Proof. intros Hh t0 r0 D0 HS a b c d RX EX. set (p := fun w => emb pat (t1+w*(t1'-t1)) (t2+w*(t2'-t2)) (n1+w*(n1'-n1)) (n2+w*(n2'-n2))). set (p' := emb pat (t1'-t1) (t2'-t2) (n1'-n1) (n2'-n2)).
 assert (N: forall w, 0<=w<=1 -> forall e, (e<3)%nat -> r<=ns e (p w)) by (intros w Hw; destruct (HS w Hw) as [h1 [h2 h3]]; now apply emb_n).
 destruct (attl_simple m1 m2 m3 M1 M2 M3 h p (fun _ => p') X (4*smu/Ms*(2*D*(2*D))) (smu/r) tau) as [Z [RZ [EZ AZ]]]; auto.
 - intros i Hi. rewrite EX by auto. revert i Hi. destruct pat as [|[|pat]]; apply q4; cbn [p emb]; ring.
 - intros u Hu. destruct pat as [|[|pat]]; apply q4; unfold p,p'; cbn [emb]; auto_derive; auto; ring.
 - intros; apply continuous_const.
 - intros u Hu e He. pose proof (N u Hu e He). lra.
 - intros u Hu. apply Kq_maj. lra. unfold p'. destruct pat as [|[|pat]]; apply q4; cbn [emb]; try lra; (eapply Rle_trans; [apply Rabs_triang|]; lra).
 - intros u Hu. apply W_maj; auto.
 - exists Z. split; auto. split; auto. intros i Hi. rewrite EZ by auto. revert i Hi. destruct pat as [|[|pat]]; apply q4; unfold p; cbn [emb]; ring. Qed.
Theorem tout_pres h pat c0 Kb : 0<=h -> 0<c0 -> 0<=Kb -> forall ep, 0<ep -> exists r0, 0<r0 /\ forall t1 t2 n1 n2, 0<nr t1 t2<=r0 -> c0<=n1 -> Rabs n2<=Kb*nr t1 t2 -> exists X Z, Dep X /\ rel Z /\ ext4 Z (emb pat t1 t2 n1 n2) /\ attl h X Z ep.
Proof. intros Hh c00 K0 ep e0. pose proof (Ms0 m1 m2 m3 M1 M2 M3) as sp. pose proof smu0 as s0. set (D1 := Kb+3). set (C := 2*(16*smu/Ms*(D1*D1)+4*smu+h)). assert (q0: 0<16*smu/Ms*(D1*D1)). { apply Rmult_lt_0_compat. apply Rdiv_lt_0_compat; lra. unfold D1. apply Rmult_lt_0_compat; lra. } assert (C0: 0<C) by (unfold C; lra).
 set (r1 := Rmin 1 (c0/4)). assert (r10: 0<r1) by (apply Rmin_glb_lt; lra). pose proof (Rmin_l 1 (c0/4)) as r11. pose proof (Rmin_r 1 (c0/4)) as r12. fold r1 in r11,r12. exists (Rmin r1 ((ep/C)*(ep/C))). assert (ec: 0<ep/C) by now apply Rdiv_lt_0_compat. split. apply Rmin_glb_lt; auto. now apply Rmult_lt_0_compat.
 intros t1 t2 n1 n2 [n0 nn] Hn1 Hn2. pose proof (Rle_trans _ _ _ nn (Rmin_l _ _)) as g1. pose proof (Rle_trans _ _ _ nn (Rmin_r _ _)) as g2. set (rho := nr t1 t2) in *. pose proof (nr2 t1 t2) as n22. fold rho in n22. pose proof (nr_x t1 t2) as nx. pose proof (nr_y t1 t2) as ny. fold rho in nx,ny.
 assert (sg: exists s, (s = 1 \/ s = -1) /\ 0<=s*t2). { destruct (Rle_dec 0 t2). exists 1. split; auto. lra. exists (-1). split; auto. lra. } destruct sg as [s [Hs st]]. assert (s2_: s*s = 1) by (destruct Hs as [-> | ->]; ring). assert (sa: Rabs s = 1) by (destruct Hs as [-> | ->]; [apply Rabs_R1|rewrite Rabs_left by lra; ring]).
 set (sr := sqrt rho). assert (sr0: 0<sr) by now apply sqrt_lt_R0. assert (sr2: sr*sr = rho) by (apply sqrt_sqrt; lra). assert (srl: sr<=ep/C) by (apply Rsqr_incr_0; unfold Rsqr; lra). set (tau := rho*sr). assert (ta0: 0<tau) by now apply Rmult_lt_0_compat.
 pose proof (Rabs_le_between t1 rho) as b1. apply b1 in nx. pose proof (Rabs_le_between t2 rho) as b2. apply b2 in ny.
 assert (Low: forall X, rho/2*(rho/2)<=X*X -> 0<=X -> rho/2<=X) by (intros X HX X0; apply Rsqr_incr_0; unfold Rsqr; lra).
 (* le vrai point *)
 assert (Np: forall e, (e<3)%nat -> 0<ns e (emb pat t1 t2 n1 n2)). { intros e He. apply Rlt_le_trans with rho; auto. apply emb_n; auto. fold rho. lra. lra. assert (Rabs t1<=rho) by (apply Rabs_le; lra). lra. }
 destruct (releve_pt _ Np) as [Z [RZ EZ]].
 destruct (seg h pat t1 t2 n1 n2 0 (s*rho) n1 0 (rho/2) (D1*rho) tau Z) as [Z1 [R1 [E1 A1]]]; auto; try lra.
 { apply Rmult_le_pos; unfold D1; lra. }
 { intros w Hw. split; [|split]. - apply Low; [|apply nr0]. rewrite nr2. assert (P: 0<=(1-w)*w*(s*t2)*rho) by (apply Rmult_le_pos; [apply Rmult_le_pos; [apply Rmult_le_pos; lra|exact st]|lra]). replace ((t1+w*(0-t1))^2+(t2+w*(s*rho-t2))^2) with ((1-w)*(1-w)*(t1^2+t2^2)+2*((1-w)*w*(s*t2)*rho)+w*w*(s*s)*(rho*rho)) by ring. rewrite <- n22,s2_. assert (q1: 0<rho*rho) by now apply Rmult_lt_0_compat. assert (q2: 1/4<=(1-w)*(1-w)+w*w) by nra. assert (q3: 1/4*(rho*rho)<=((1-w)*(1-w)+w*w)*(rho*rho)) by (apply Rmult_le_compat_r; lra). lra. - lra. - replace (t1+w*(0-t1)) with ((1-w)*t1) by ring. rewrite Rabs_mult,(Rabs_right (1-w)) by lra. assert (Rabs t1<=rho) by (apply Rabs_le; lra). pose proof (Rabs_pos t1). nra. }
 { unfold D1. apply Rabs_le. nra. } { unfold D1. apply Rabs_le. destruct Hs as [Hs | Hs]; rewrite Hs; nra. } { rewrite Rminus_diag_eq,Rabs_R0 by auto. apply Rmult_le_pos; unfold D1; lra. } { unfold D1. pose proof (proj1 (Rabs_le_between n2 (Kb*rho)) Hn2) as b3. apply Rabs_le. nra. }
 destruct (seg h pat 0 (s*rho) n1 0 rho 0 n1 0 (rho/2) (D1*rho) tau Z1) as [Z2 [R2 [E2 A2]]]; auto; try lra.
 { apply Rmult_le_pos; unfold D1; lra. }
 { intros w Hw. split; [|split]. - apply Low; [|apply nr0]. rewrite nr2. replace ((0+w*(rho-0))^2+(s*rho+w*(0-s*rho))^2) with ((w*w+(1-w)*(1-w)*(s*s))*(rho*rho)) by ring. rewrite s2_. assert (q1: 0<rho*rho) by now apply Rmult_lt_0_compat. assert (q2: 1/4<=w*w+(1-w)*(1-w)*1) by nra. assert (q3: 1/4*(rho*rho)<=(w*w+(1-w)*(1-w)*1)*(rho*rho)) by (apply Rmult_le_compat_r; lra). lra. - lra. - rewrite Rabs_right; nra. }
 { unfold D1. rewrite Rminus_0_r,Rabs_right by lra. nra. } { unfold D1. apply Rabs_le. destruct Hs as [Hs | Hs]; rewrite Hs; nra. } { rewrite Rminus_diag_eq,Rabs_R0 by auto. apply Rmult_le_pos; unfold D1; lra. } { rewrite Rminus_diag_eq,Rabs_R0 by auto. apply Rmult_le_pos; unfold D1; lra. }
 exists Z2,Z. split.
 { split; auto. split. - intros e He. destruct (s_ext e _ _ E2) as [_ [-> _]]. revert e He. destruct pat as [|[|pat]]; apply t3; cbn [s1 s2 emb]; ring. - destruct (s_ext 0 _ _ E2) as [-> _]. destruct (s_ext 1 _ _ E2) as [-> _]. destruct pat as [|[|pat]]; cbn [s1 emb]; lra. }
 split; auto. split; auto. apply (attl_rev m1 m2 m3 M1 M2 M3); auto. eapply attl_le. 2: exact (attl_tr m1 m2 m3 h _ _ _ _ _ A1 A2).
 assert (E: 4*smu/Ms*(2*(D1*rho)*(2*(D1*rho)))/tau = 16*smu/Ms*(D1*D1)*sr) by (unfold tau; rewrite <- sr2; field; split; lra). assert (F: tau*(smu/(rho/2)+h) = 2*smu*sr+h*(rho*sr)) by (unfold tau; field; lra). rewrite E,F. assert (G: h*(rho*sr)<=h*sr) by (apply Rmult_le_compat_l; [lra|]; rewrite <- (Rmult_1_l sr) at 2; apply Rmult_le_compat_r; lra).
 apply Rle_trans with (C*sr). unfold C. assert (0<smu*sr) by now apply Rmult_lt_0_compat. lra. apply Rle_trans with (C*(ep/C)). apply Rmult_le_compat_l; lra. right. field. lra. Qed.
End C.
