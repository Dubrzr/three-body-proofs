(* Une chaine qui reste proche d'un mouvement garde les memes racines et le meme spineur que lui, tout du long. *)
From Coq Require Import Reals Lra Lia Psatz Classical. From Coquelicot Require Import Coquelicot. Require Import Outil26 Gen5 Base30 Chaine30 Exis30 Euler30 Etat30 Spin31 Loc31 Exis31. Open Scope R_scope.
Lemma pas_sgn (y x x' y':R) : y^2/2-8*((x'+y')^2+(x-y)^2+(y'-y)^2)<=-(x*x').
Proof. set (a := x'+y'). set (b := x-y). set (c := y'-y). replace (-(x*x')) with ((y+b)*(y+c-a)) by (unfold a,b,c; ring). assert (0<=(y/2+b)^2) by apply pow2_ge_0. assert (0<=(y/2+c)^2) by apply pow2_ge_0. assert (0<=(y/2-a)^2) by apply pow2_ge_0. assert (0<=(b+c)^2) by apply pow2_ge_0. assert (0<=(b-a)^2) by apply pow2_ge_0. assert (0<=(y+4*b)^2) by apply pow2_ge_0. assert (0<=(y+4*c)^2) by apply pow2_ge_0. assert (0<=(y-4*a)^2) by apply pow2_ge_0. nra. Qed.
Definition dm e (x y:vec) := (l1 e x-l1 e y)^2+(l2 e x-l2 e y)^2. Definition dpl e (x y:vec) := (l1 e x+l1 e y)^2+(l2 e x+l2 e y)^2.
Lemma dm0_ e x y : 0<=dm e x y. Proof. unfold dm. pose proof (pow2_ge_0 (l1 e x-l1 e y)). pose proof (pow2_ge_0 (l2 e x-l2 e y)). lra. Qed.
Lemma dpl0 e x y : 0<=dpl e x y. Proof. unfold dpl. pose proof (pow2_ge_0 (l1 e x+l1 e y)). pose proof (pow2_ge_0 (l2 e x+l2 e y)). lra. Qed.
Lemma dm_dt e x y : (e<3)%nat -> rel x -> rel y -> dm e x y = ns e x+ns e y-2*dt e x y /\ dpl e x y = ns e x+ns e y+2*dt e x y.
Proof. intros He Rx Ry. rewrite <- (l_n x e Rx He),<- (l_n y e Ry He). unfold dm,dpl,dt. split; ring. Qed.
Lemma dm_pr e x y : (e<3)%nat -> rel x -> rel y -> dm e x y*dpl e x y = (s1 e x-s1 e y)^2+(s2 e x-s2 e y)^2.
Proof. intros He Rx Ry. destruct (Rx e He) as [a [b _]]. destruct (Ry e He) as [c [d _]]. rewrite <- a,<- b,<- c,<- d. unfold dm,dpl. ring. Qed.
Lemma ec_dm x y : ec x y = dm 0 x y+dm 1 x y+dm 2 x y. Proof. unfold ec,dm. ring. Qed.
Section P.
Variables ds q m : R. Hypotheses (ds0 : 0<ds) (q0 : 0<=q) (m0 : 0<m) (m2 : m^2<=ds) (q1 : 64*q<=ds) (q2 : 3072*q<=m^2).
(* une racine : si x et y sont du meme cote et x, x' aussi, alors x', y' aussi *)
Lemma rac_suite e x y x' y' : (e<3)%nat -> rel x -> rel y -> rel x' -> rel y' -> ds<=ns e x -> ds<=ns e y -> ds<=ns e x' -> ds<=ns e y' -> (s1 e x-s1 e y)^2+(s2 e x-s2 e y)^2<=q*ds -> (s1 e x'-s1 e y')^2+(s2 e x'-s2 e y')^2<=q*ds -> dm e y y'<=ds/64 -> 0<dt e x y -> 0<=dt e x x' -> 0<dt e x' y'.
Proof. intros He Rx Ry Rx' Ry' n1 n2 n3 n4 H1 H2 H3 D1 D2. apply Rnot_le_lt. intro N. destruct (dm_dt e x y He Rx Ry) as [a1 a2]. destruct (dm_dt e x' y' He Rx' Ry') as [b1 b2]. rewrite <- (dm_pr e x y He Rx Ry) in H1. rewrite <- (dm_pr e x' y' He Rx' Ry') in H2.
 assert (A: dm e x y<=q). { apply Rnot_lt_le. intro L. pose proof (dm0_ e x y). assert (q*ds<dm e x y*dpl e x y); [|lra]. apply Rlt_le_trans with (dm e x y*ds). now apply Rmult_lt_compat_r. apply Rmult_le_compat_l; lra. }
 assert (B: dpl e x' y'<=q). { apply Rnot_lt_le. intro L. pose proof (dpl0 e x' y'). assert (q*ds<dm e x' y'*dpl e x' y'); [|lra]. rewrite (Rmult_comm (dm _ _ _)). apply Rlt_le_trans with (dpl e x' y'*ds). now apply Rmult_lt_compat_r. apply Rmult_le_compat_l; lra. }
 pose proof (pas_sgn (l1 e y) (l1 e x) (l1 e x') (l1 e y')) as P1. pose proof (pas_sgn (l2 e y) (l2 e x) (l2 e x') (l2 e y')) as P2. pose proof (l_n y e Ry He) as Ny. unfold dm in A,H3. unfold dpl in B. unfold dt in D2. lra. Qed.
Lemma dm_q e x y : (e<3)%nat -> rel x -> rel y -> ds<=ns e x -> ds<=ns e y -> (s1 e x-s1 e y)^2+(s2 e x-s2 e y)^2<=q*ds -> 0<dt e x y -> dm e x y<=q.
Proof. intros He Rx Ry n1 n2 H1 D1. destruct (dm_dt e x y He Rx Ry) as [a1 a2]. rewrite <- (dm_pr e x y He Rx Ry) in H1. apply Rnot_lt_le. intro L. pose proof (dm0_ e x y). assert (q*ds<dm e x y*dpl e x y); [|lra]. apply Rlt_le_trans with (dm e x y*ds). now apply Rmult_lt_compat_r. apply Rmult_le_compat_l; lra. Qed.
Lemma xi_m x : relS x -> (forall e, (e<3)%nat -> ds<=ns e x) -> m<=xi x x.
Proof. intros Rx H. destruct (xi_n x Rx) as [a b]. pose proof (H 0%nat ltac:(lia)). pose proof (H 1%nat ltac:(lia)). pose proof (H 2%nat ltac:(lia)). apply Rnot_lt_le. intro L. assert (xi x x^2<m^2) by (apply pow_lt_compat_l'; lra) || nra. lra. Qed.
Lemma spin_suite x y x' y' : relS x -> relS y -> relS x' -> relS y' -> (forall e, (e<3)%nat -> ds<=ns e x /\ ds<=ns e y /\ ds<=ns e x' /\ ds<=ns e y') -> ec x y<=3*q -> ec x' y'<=3*q -> dw y y'<=m/64 -> 0<xi x y -> 0<=xi x x' -> 0<xi x' y'.
Proof. intros Rx Ry Rx' Ry' H E1 E2 E3 D1 D2. apply Rnot_le_lt. intro N. assert (nx: m<=xi x x) by (apply xi_m; auto; intros; now apply H). assert (ny: m<=xi y y) by (apply xi_m; auto; intros; now apply H). assert (nx': m<=xi x' x') by (apply xi_m; auto; intros; now apply H). assert (ny': m<=xi y' y') by (apply xi_m; auto; intros; now apply H).
 pose proof (proche_p x y (proj2 Rx) (proj2 Ry) ltac:(lra)) as P1. pose proof (proche_ x' y' (proj2 Rx') (proj2 Ry')) as P2. pose proof (dw_xi x' y') as DX. pose proof (sw_xi x' y') as SX. pose proof (dw0 x y) as z1. assert (z2: 0<=sw x' y') by (unfold sw; pose proof (pow2_ge_0 (wa y'+wa x')); pose proof (pow2_ge_0 (wb y'+wb x')); pose proof (pow2_ge_0 (wc y'+wc x')); pose proof (pow2_ge_0 (wd y'+wd x')); lra).
 assert (A: dw x y<=m/64). { apply (Rmult_le_reg_r m); auto. apply Rle_trans with (dw x y*xi x x). now apply Rmult_le_compat_l. replace (m/64*m) with (m^2/64) by field. lra. }
 assert (B: sw x' y'<=m/64). { apply (Rmult_le_reg_r m); auto. apply Rle_trans with (sw x' y'*dw x' y'). apply Rmult_le_compat_l; lra. rewrite Rmult_comm. replace (m/64*m) with (m^2/64) by field. lra. }
 pose proof (pas_sgn (wa y) (wa x) (wa x') (wa y')) as p1. pose proof (pas_sgn (wb y) (wb x) (wb x') (wb y')) as p2. pose proof (pas_sgn (wc y) (wc x) (wc x') (wc y')) as p3. pose proof (pas_sgn (wd y) (wd x) (wd x') (wd y')) as p4. unfold dw in A,E3. unfold sw in B. unfold xi in D2,ny. lra. Qed.
End P.
