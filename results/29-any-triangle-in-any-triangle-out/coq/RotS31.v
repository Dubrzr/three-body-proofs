(* Tourner un point releve, spineur compris : une rotation d'angle th multiplie le spineur par exp(i th/4). *)
From Coq Require Import Reals Lra Lia Psatz Classical. From Coquelicot Require Import Coquelicot. Require Import Outil26 Gen5 Base30 Chaine30 Conc30 Lisse30 Exis30 Euler30 Etat30 Rot30 Triple30 Spin31 Exis31 Conc31 Rel31. Open Scope R_scope.
Definition rotS (th:R) (z:vec) : vec := fun i => match i with
 | 21%nat => cos (th/4)*z 21%nat-sin (th/4)*z 22%nat | 22%nat => sin (th/4)*z 21%nat+cos (th/4)*z 22%nat
 | 23%nat => cos (th/4)*z 23%nat-sin (th/4)*z 24%nat | 24%nat => sin (th/4)*z 23%nat+cos (th/4)*z 24%nat | _ => rot th z i end.
Lemma rotS_10 th z : ext10 (rotS th z) (rot th z). Proof. intros i Hi. do 10 (destruct i as [|i]; [reflexivity|]). lia. Qed.
Lemma rotS_w th z : wa (rotS th z) = cos (th/4)*wa z-sin (th/4)*wb z /\ wb (rotS th z) = sin (th/4)*wa z+cos (th/4)*wb z /\ wc (rotS th z) = cos (th/4)*wc z-sin (th/4)*wd z /\ wd (rotS th z) = sin (th/4)*wc z+cos (th/4)*wd z. Proof. repeat split. Qed.
Lemma rotS_l e th z : (e<3)%nat -> l1 e (rotS th z) = cos (th/2)*l1 e z-sin (th/2)*l2 e z /\ l2 e (rotS th z) = sin (th/2)*l1 e z+cos (th/2)*l2 e z.
Proof. intro He. destruct (l_ext e _ _ He (rotS_10 th z)) as [-> ->]. now apply rot_l. Qed.
Lemma quart th : cos (th/2) = cos (th/4)*cos (th/4)-sin (th/4)*sin (th/4) /\ sin (th/2) = 2*sin (th/4)*cos (th/4).
Proof. replace (th/4) with (th/2/2) by field. apply cs_demi. Qed.
Lemma rotS_spr th z : spr z -> spr (rotS th z).
Proof. intros [e0 [e1 [e2 [e3 [e4 e5]]]]]. destruct (rotS_l 0 th z ltac:(lia)) as [a0 b0]. destruct (rotS_l 1 th z ltac:(lia)) as [a1 b1]. destruct (rotS_l 2 th z ltac:(lia)) as [a2 b2]. destruct (rotS_w th z) as [wA [wB [wC wD]]]. destruct (quart th) as [cq sq].
 unfold spr. rewrite a0,b0,a1,b1,a2,b2,wA,wB,wC,wD,cq,sq. set (c := cos (th/4)). set (s := sin (th/4)).
 assert (e0': l1 0 z = (wa z^2-wb z^2+wc z^2-wd z^2)/2) by lra. assert (e2': l1 1 z = (wa z^2-wb z^2-wc z^2+wd z^2)/2) by lra. rewrite e0',e1,e2',e3,e4,e5. repeat split; field. Qed.
Lemma rotS_relS th z : relS z -> relS (rotS th z). Proof. intros [Rz Sz]. split; [|now apply rotS_spr]. apply (rel_ext (rot th z)). apply ext10_s,rotS_10. now apply rot_rel. Qed.
Lemma rotS_dt e th x y : (e<3)%nat -> dt e (rotS th x) (rotS th y) = dt e x y.
Proof. intro He. unfold dt. destruct (rotS_l e th x He) as [-> ->]. destruct (rotS_l e th y He) as [-> ->]. pose proof (cs1 (th/2)) as H. replace (l1 e x*l1 e y+l2 e x*l2 e y) with ((cos (th/2)*cos (th/2)+sin (th/2)*sin (th/2))*(l1 e x*l1 e y+l2 e x*l2 e y)) by (rewrite H; ring). ring. Qed.
Lemma rotS_xi th x y : xi (rotS th x) (rotS th y) = xi x y.
Proof. unfold xi. destruct (rotS_w th x) as [-> [-> [-> ->]]]. destruct (rotS_w th y) as [-> [-> [-> ->]]]. pose proof (cs1 (th/4)) as H. replace (wa x*wa y+wb x*wb y+wc x*wc y+wd x*wd y) with ((cos (th/4)*cos (th/4)+sin (th/4)*sin (th/4))*(wa x*wa y+wb x*wb y+wc x*wc y+wd x*wd y)) by (rewrite H; ring). ring. Qed.
Lemma rotS_ext th x y : exS x y -> exS (rotS th x) (rotS th y).
Proof. intros [E [a [b [c d]]]]. split. eapply ext10_t. apply rotS_10. eapply ext10_t; [|apply ext10_s,rotS_10]. now apply rot_ext. unfold exw. destruct (rotS_w th x) as [-> [-> [-> ->]]]. destruct (rotS_w th y) as [-> [-> [-> ->]]]. now rewrite a,b,c,d. Qed.
Lemma rotS_0 z : exS (rotS 0 z) z.
Proof. split. eapply ext10_t. apply rotS_10. apply rot_0. unfold exw. destruct (rotS_w 0 z) as [-> [-> [-> ->]]]. replace (0/4) with 0 by field. rewrite cos_0,sin_0. repeat split; ring. Qed.
Lemma rotS_rotS a b z : exS (rotS a (rotS b z)) (rotS (a+b) z).
Proof. split. eapply ext10_t. apply rotS_10. eapply ext10_t; [|apply ext10_s,rotS_10]. eapply ext10_t; [|apply rot_rot]. apply rot_ext,rotS_10.
 unfold exw. destruct (rotS_w a (rotS b z)) as [-> [-> [-> ->]]]. destruct (rotS_w b z) as [-> [-> [-> ->]]]. destruct (rotS_w (a+b) z) as [-> [-> [-> ->]]]. replace ((a+b)/4) with (a/4+b/4) by field. rewrite cos_plus,sin_plus. repeat split; ring. Qed.
Lemma rotS_inv a z : exS (rotS (-a) (rotS a z)) z. Proof. eapply exS_t. apply rotS_rotS. replace (-a+a) with 0 by ring. apply rotS_0. Qed.
Lemma rotS_inv2 a z : exS (rotS a (rotS (-a) z)) z. Proof. eapply exS_t. apply rotS_rotS. replace (a+-a) with 0 by ring. apply rotS_0. Qed.
Section C.
Variables m1 m2 m3 : R. Hypotheses (M1 : 0<m1) (M2 : 0<m2) (M3 : 0<m3).
Notation Kq := (Kq m1 m2 m3). Notation W := (W m1 m2 m3). Notation atteintS := (atteintS m1 m2 m3).
Lemma rotS_Kd a x y : Kq (dfr (rotS a x) (rotS a y)) = Kq (dfr x y).
Proof. rewrite <- (Kq_rot m1 m2 m3 a (dfr x y)). apply Kq_ext. intros i Hi. unfold dfr. do 4 (destruct i as [|i]; [cbn; ring|]). lia. Qed.
Lemma rotS_W dl a x : W dl (rotS a x) = W dl x. Proof. rewrite <- (W_rot m1 m2 m3 dl a x). apply W_ext. apply ext10_4,rotS_10. Qed.
Theorem aS_rotS a dl h X Y c : atteintS dl h X Y c -> atteintS dl h (rotS a X) (rotS a Y) c.
Proof. apply aS_iso; auto.
 - intros x R1 S1. exact (rotS_relS a x (conj R1 S1)).
 - intros x y e He _ _ _ _. now apply rotS_dt.
 - intros x y _ _ _ _. apply rotS_xi.
 - intros x y. apply rotS_ext.
 - intros x y. apply rotS_Kd.
 - intros x. apply rotS_W. Qed.
End C.
