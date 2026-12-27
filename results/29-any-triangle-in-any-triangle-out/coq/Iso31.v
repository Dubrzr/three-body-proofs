(* Les symetries du probleme a trois masses egales, au niveau des releves : rotations, changements de racine, miroir, permutation circulaire des etoiles. *)
From Coq Require Import Reals Lra Lia Psatz Classical. From Coquelicot Require Import Coquelicot. Require Import Outil26 Gen5 Base30 Chaine30 Conc30 Lisse30 Exis30 Euler30 Etat30 Rot30 Triple30 Spin31 Exis31 Conc31 Rel31 Relie31 Coupe31 Deck31 RotS31 Seg31 Tour31. Open Scope R_scope.
Definition isoS (F:vec->vec) := (forall x, relS x -> relS (F x)) /\ (forall x y, relS x -> relS y -> forall e, (e<3)%nat -> exists f, (f<3)%nat /\ dt e (F x) (F y) = dt f x y) /\ (forall x y, relS x -> relS y -> xi (F x) (F y) = xi x y) /\ (forall x y, exS x y -> exS (F x) (F y)) /\ (forall x y, K1 (dfr (F x) (F y)) = K1 (dfr x y)) /\ forall dl x, W 1 1 1 dl (F x) = W 1 1 1 dl x.
Theorem aS_isoS F dl h X Y c : isoS F -> atteintS 1 1 1 dl h X Y c -> atteintS 1 1 1 dl h (F X) (F Y) c.
Proof. intros [H1 [H2 [H3 [H4 [H5 H6]]]]] [T0 [t0 K]]. exists T0. split; auto. intros eta e0. destruct (K eta e0) as [z [z0 Kz]]. exists z. split; auto. intros tau n A B. destruct (Kz tau n A B) as [Z [[[C1 C2] [C3 C4]] [E1 [E2 E3]]]]. assert (RZ: forall j, (j<=n)%nat -> relS (Z j)) by (intros j Hj; split; auto). exists (fun j => F (Z j)). split; [split; split|split; [now apply H4|split; [now apply H4|]]].
 - intros j Hj. exact (proj1 (H1 (Z j) (RZ j Hj))). - intros j e Hj He. change (0<=dt e (F (Z j)) (F (Z (S j)))). destruct (H2 (Z j) (Z (S j)) (RZ j ltac:(lia)) (RZ (S j) ltac:(lia)) e He) as [f [Hf ->]]. now apply C2.
 - intros j Hj. exact (proj2 (H1 (Z j) (RZ j Hj))).
 - intros j Hj. rewrite (H3 (Z j) (Z (S j)) (RZ j ltac:(lia)) (RZ (S j) ltac:(lia))). now apply C4.
 - eapply Rle_trans; [|exact E3]. right. unfold Chaine30.Cst. apply som_ext. intros j Hj. now rewrite H5,H6. Qed.
Lemma isoS_c F G : isoS F -> isoS G -> isoS (fun x => F (G x)).
Proof. intros [F1 [F2 [F3 [F4 [F5 F6]]]]] [G1 [G2 [G3 [G4 [G5 G6]]]]]. split; [|split; [|split; [|split; [|split]]]].
 - auto.
 - intros x y Rx Ry e He. destruct (F2 (G x) (G y) (G1 x Rx) (G1 y Ry) e He) as [f [Hf ->]]. exact (G2 x y Rx Ry f Hf).
 - intros x y Rx Ry. rewrite F3; auto.
 - auto.
 - intros x y. now rewrite F5,G5.
 - intros dl x. now rewrite F6,G6. Qed.
(* un releve est determine par son spineur *)
Lemma relS_w x y : relS x -> relS y -> exw x y -> exS x y.
Proof. intros [Rx Sx] [Ry Sy] E. split; auto. destruct E as [a [b [c d]]]. destruct Sx as [x0 [x1 [x2 [x3 [x4 x5]]]]]. destruct Sy as [y0 [y1 [y2 [y3 [y4 y5]]]]]. rewrite a,b,c,d in x0,x1,x2,x3,x4,x5. rewrite <- y0 in x0. rewrite <- y1 in x1. rewrite <- y2 in x2. rewrite <- y3 in x3. rewrite <- y4 in x4. rewrite <- y5 in x5.
 destruct (Rx 0%nat ltac:(lia)) as [p0 [q0 _]]. destruct (Rx 1%nat ltac:(lia)) as [p1 [q1 _]]. destruct (Ry 0%nat ltac:(lia)) as [r0 [t0 _]]. destruct (Ry 1%nat ltac:(lia)) as [r1 [t1 _]]. assert (x0': l1 0 x = l1 0 y) by lra. assert (x2': l1 1 x = l1 1 y) by lra. rewrite x0',x1 in p0,q0. rewrite x2',x3 in p1,q1. rewrite r0 in p0. rewrite t0 in q0. rewrite r1 in p1. rewrite t1 in q1.
 intros i Hi. cbn [s1 s2] in p0,q0,p1,q1. do 10 (destruct i as [|i]; [first [now symmetry|assumption]|]). lia. Qed.
Lemma iso_rot th : isoS (rotS th).
Proof. split; [|split; [|split; [|split; [|split]]]].
 - apply rotS_relS. - intros x y _ _ e He. exists e. split; auto. now apply rotS_dt. - intros x y _ _. apply rotS_xi. - intros x y. apply rotS_ext. - intros x y. apply rotS_Kd. - intros dl x. apply rotS_W. Qed.
(* changer deux signes : gm e s *)
Lemma gm_ext e s x y : (e<3)%nat -> exS x y -> exS (gm e s x) (gm e s y).
Proof. intros He [E [a [b [c d]]]]. split. 2:{ destruct (gm_w e s x He) as [a1 [b1 [c1 d1]]]. destruct (gm_w e s y He) as [a2 [b2 [c2 d2]]]. unfold exw. rewrite a1,b1,c1,d1,a2,b2,c2,d2,a,b,c,d. auto. }
 assert (L: forall f, (f<3)%nat -> l1 f (gm e s x) = l1 f (gm e s y) /\ l2 f (gm e s x) = l2 f (gm e s y)). { intros f Hf. destruct (gm_l e s x f He Hf) as [-> ->]. destruct (gm_l e s y f He Hf) as [-> ->]. destruct (l_ext f _ _ Hf E) as [-> ->]. auto. }
 destruct (L 0%nat ltac:(lia)) as [a0 b0]. destruct (L 1%nat ltac:(lia)) as [a1 b1]. destruct (L 2%nat ltac:(lia)) as [a2 b2]. intros i Hi. do 4 (destruct i as [|i]; [rewrite !gm_4 by lia; apply E; lia|]). do 6 (destruct i as [|i]; [assumption|]). lia. Qed.
Lemma gm_xi2 e s x y : (e<3)%nat -> s*s = 1 -> xi (gm e s x) (gm e s y) = xi x y.
Proof. intros He s2. unfold xi. destruct (gm_w e s x He) as [-> [-> [-> ->]]]. destruct (gm_w e s y He) as [-> [-> [-> ->]]]. destruct e as [|[|e]]; match goal with |- ?l = ?r => replace l with (s*s*r) by ring end; rewrite s2; ring. Qed.
Lemma iso_gm e s : (e<3)%nat -> s*s = 1 -> isoS (gm e s).
Proof. intros He s2. split; [|split; [|split; [|split; [|split]]]].
 - intros x. now apply gm_relS.
 - intros x y _ _ f Hf. exists f. split; auto. rewrite gm_dt by auto. rewrite dt_sy. rewrite gm_dt by auto. rewrite dt_sy. destruct (Nat.eqb e f); ring.
 - intros x y _ _. now apply gm_xi2.
 - intros x y. now apply gm_ext.
 - intros x y. apply Kq_ext. intros i Hi. unfold dfr. now rewrite !gm_4 by auto.
 - intros dl x. apply W_ext. apply gm_4. Qed.
(* gm commute avec les rotations *)
Lemma gm_rot e s th z : (e<3)%nat -> s*s = 1 -> relS z -> exS (gm e s (rotS th z)) (rotS th (gm e s z)).
Proof. intros He s2 Rz. apply relS_w. apply gm_relS; auto. now apply rotS_relS. apply rotS_relS. now apply gm_relS. unfold exw. destruct (gm_w e s (rotS th z) He) as [-> [-> [-> ->]]]. destruct (rotS_w th (gm e s z)) as [-> [-> [-> ->]]]. destruct (rotS_w th z) as [-> [-> [-> ->]]]. destruct (gm_w e s z He) as [-> [-> [-> ->]]]. destruct e as [|[|e]]; repeat split; ring. Qed.
(* le miroir : conjugaison complexe *)
Definition mi (z:vec) : vec := fun i => match i with 1%nat|3%nat|5%nat|7%nat|9%nat|22%nat|24%nat => -z i | _ => z i end.
Lemma mi_l e z : (e<3)%nat -> l1 e (mi z) = l1 e z /\ l2 e (mi z) = -l2 e z. Proof. intro He. destruct e as [|[|[|e]]]; [| | |lia]; split; reflexivity. Qed.
Lemma mi_w z : wa (mi z) = wa z /\ wb (mi z) = -wb z /\ wc (mi z) = wc z /\ wd (mi z) = -wd z. Proof. repeat split. Qed.
Lemma mi_s e z : s1 e (mi z) = s1 e z /\ s2 e (mi z) = -s2 e z. Proof. destruct e as [|[|e]]; unfold mi; cbn [s1 s2]; split; try reflexivity; ring. Qed.
Lemma mi_n e z : ns e (mi z) = ns e z. Proof. unfold ns. destruct (mi_s e z) as [-> ->]. unfold nr. f_equal. ring. Qed.
Lemma mi_relS z : relS z -> relS (mi z).
Proof. intros [Rz Sz]. split. { intros e He. destruct (mi_l e z He) as [-> ->]. rewrite mi_n. destruct (mi_s e z) as [-> ->]. destruct (Rz e He) as [<- [<- H]]. repeat split; auto; ring. }
 unfold spr. destruct (mi_l 0 z ltac:(lia)) as [-> ->]. destruct (mi_l 1 z ltac:(lia)) as [-> ->]. destruct (mi_l 2 z ltac:(lia)) as [-> ->]. destruct (mi_w z) as [-> [-> [-> ->]]]. destruct Sz as [e0 [e1 [e2 [e3 [e4 e5]]]]]. repeat split; lra. Qed.
Lemma iso_mi : isoS mi.
Proof. split; [|split; [|split; [|split; [|split]]]].
 - apply mi_relS.
 - intros x y _ _ e He. exists e. split; auto. unfold dt. destruct (mi_l e x He) as [-> ->]. destruct (mi_l e y He) as [-> ->]. ring.
 - intros x y _ _. unfold xi. destruct (mi_w x) as [-> [-> [-> ->]]]. destruct (mi_w y) as [-> [-> [-> ->]]]. ring.
 - intros x y [E [a [b [c d]]]]. split. intros i Hi. unfold mi. do 10 (destruct i as [|i]; [first [apply E; lia|f_equal; apply E; lia]|]). lia. unfold exw. destruct (mi_w x) as [-> [-> [-> ->]]]. destruct (mi_w y) as [-> [-> [-> ->]]]. now rewrite a,b,c,d.
 - intros x y. rewrite !K1_e. cbv beta iota delta [dfr mi]. field.
 - intros dl x. rewrite !W1_e. unfold t3. now rewrite !mi_n. Qed.
Lemma mi_mi z : exS (mi (mi z)) z. Proof. split. intros i Hi. unfold mi. do 10 (destruct i as [|i]; [ring|]). lia. unfold exw,wa,wb,wc,wd,mi. repeat split; ring. Qed.
(* la permutation circulaire : a -> -b, b -> a-b *)
Definition cyc (z:vec) : vec := fun i => match i with
 | 0%nat => -z 2%nat | 1%nat => -z 3%nat | 2%nat => z 0%nat-z 2%nat | 3%nat => z 1%nat-z 3%nat | 4%nat => -z 7%nat | 5%nat => z 6%nat | 6%nat => z 8%nat | 7%nat => z 9%nat | 8%nat => z 5%nat | 9%nat => -z 4%nat
 | 21%nat => (z 21%nat-z 22%nat+z 23%nat+z 24%nat)/2 | 22%nat => (z 21%nat+z 22%nat+z 24%nat-z 23%nat)/2 | 23%nat => (-z 21%nat+z 22%nat+z 23%nat+z 24%nat)/2 | 24%nat => (-z 21%nat-z 22%nat+z 24%nat-z 23%nat)/2 | _ => z i end.
Lemma cyc_l z : l1 0 (cyc z) = -l2 1 z /\ l2 0 (cyc z) = l1 1 z /\ l1 1 (cyc z) = l1 2 z /\ l2 1 (cyc z) = l2 2 z /\ l1 2 (cyc z) = l2 0 z /\ l2 2 (cyc z) = -l1 0 z. Proof. repeat split. Qed.
Lemma cyc_s z : s1 0 (cyc z) = -s1 1 z /\ s2 0 (cyc z) = -s2 1 z /\ s1 1 (cyc z) = s1 2 z /\ s2 1 (cyc z) = s2 2 z /\ s1 2 (cyc z) = -s1 0 z /\ s2 2 (cyc z) = -s2 0 z. Proof. unfold cyc. cbn [s1 s2]. repeat split; ring. Qed.
Lemma cyc_w z : wa (cyc z) = (wa z-wb z+wc z+wd z)/2 /\ wb (cyc z) = (wa z+wb z+wd z-wc z)/2 /\ wc (cyc z) = (-wa z+wb z+wc z+wd z)/2 /\ wd (cyc z) = (-wa z-wb z+wd z-wc z)/2. Proof. repeat split. Qed.
Lemma cyc_n z : ns 0 (cyc z) = ns 1 z /\ ns 1 (cyc z) = ns 2 z /\ ns 2 (cyc z) = ns 0 z. Proof. destruct (cyc_s z) as [a [b [c [d [e f]]]]]. unfold ns. rewrite a,b,c,d,e,f. unfold nr. repeat split; f_equal; ring. Qed.
Lemma cyc_relS z : relS z -> relS (cyc z).
Proof. intros [Rz Sz]. destruct (cyc_l z) as [a [b [c [d [e f]]]]]. destruct (cyc_s z) as [a' [b' [c' [d' [e' f']]]]]. destruct (cyc_n z) as [n0 [n1 n2]]. destruct (Rz 0%nat ltac:(lia)) as [r0 [t0 u0]]. destruct (Rz 1%nat ltac:(lia)) as [r1 [t1 u1]]. destruct (Rz 2%nat ltac:(lia)) as [r2 [t2 u2]]. split.
 - intros [|[|[|k]]] Hk; [rewrite a,b,a',b',n0|rewrite c,d,c',d',n1|rewrite e,f,e',f',n2|lia]; repeat split; auto; lra.
 - destruct Sz as [e0 [e1 [e2 [e3 [e4 e5]]]]]. unfold spr. rewrite a,b,c,d,e,f. destruct (cyc_w z) as [-> [-> [-> ->]]]. rewrite e1,e3,e4,e5. assert (h0: l1 0 z = (wa z^2-wb z^2+wc z^2-wd z^2)/2) by lra. assert (h1: l1 1 z = (wa z^2-wb z^2-wc z^2+wd z^2)/2) by lra. rewrite h0,h1. repeat split; field. Qed.
Lemma iso_cyc : isoS cyc.
Proof. split; [|split; [|split; [|split; [|split]]]].
 - apply cyc_relS.
 - intros x y _ _ e He. unfold dt. destruct (cyc_l x) as [a [b [c [d [e0 f]]]]]. destruct (cyc_l y) as [a' [b' [c' [d' [e' f']]]]]. destruct e as [|[|[|e]]]; [exists 1%nat; rewrite a,b,a',b'|exists 2%nat; rewrite c,d,c',d'|exists 0%nat; rewrite e0,f,e',f'|lia]; (split; [lia|ring]).
 - intros x y _ _. unfold xi. destruct (cyc_w x) as [-> [-> [-> ->]]]. destruct (cyc_w y) as [-> [-> [-> ->]]]. field.
 - intros x y [E [a [b [c d]]]]. split. intros i Hi. unfold cyc. do 10 (destruct i as [|i]; [rewrite ?(E 0%nat),?(E 1%nat),?(E 2%nat),?(E 3%nat),?(E 4%nat),?(E 5%nat),?(E 6%nat),?(E 7%nat),?(E 8%nat),?(E 9%nat) by lia; reflexivity|]). lia. unfold exw. destruct (cyc_w x) as [-> [-> [-> ->]]]. destruct (cyc_w y) as [-> [-> [-> ->]]]. now rewrite a,b,c,d.
 - intros x y. rewrite !K1_e. cbv beta iota delta [dfr cyc]. field.
 - intros dl x. rewrite !W1_e. unfold t3. destruct (cyc_n x) as [-> [-> ->]]. ring. Qed.
Lemma cyc_rot th z : relS z -> exS (cyc (rotS th z)) (rotS th (cyc z)).
Proof. intro Rz. apply relS_w. apply cyc_relS. now apply rotS_relS. apply rotS_relS. now apply cyc_relS. unfold exw. destruct (cyc_w (rotS th z)) as [-> [-> [-> ->]]]. destruct (rotS_w th (cyc z)) as [-> [-> [-> ->]]]. destruct (rotS_w th z) as [-> [-> [-> ->]]]. destruct (cyc_w z) as [-> [-> [-> ->]]]. repeat split; field. Qed.
Lemma cyc_gm1 s z : s*s = 1 -> relS z -> exS (cyc (gm 1 s z)) (gm 0 s (cyc z)).
Proof. intros s2 Rz. apply relS_w. apply cyc_relS. now apply gm_relS; [lia| |]. apply gm_relS; [lia|lra|now apply cyc_relS]. unfold exw. destruct (cyc_w (gm 1 s z)) as [-> [-> [-> ->]]]. destruct (gm_w 0 s (cyc z) ltac:(lia)) as [-> [-> [-> ->]]]. destruct (gm_w 1 s z ltac:(lia)) as [-> [-> [-> ->]]]. destruct (cyc_w z) as [-> [-> [-> ->]]]. repeat split; field. Qed.
Lemma cyc_gm0 s z : s*s = 1 -> relS z -> exS (cyc (gm 0 s z)) (gm 2 (-s) (cyc z)).
Proof. intros s2 Rz. apply relS_w. apply cyc_relS. now apply gm_relS; [lia| |]. apply gm_relS; [lia|lra|now apply cyc_relS]. unfold exw. destruct (cyc_w (gm 0 s z)) as [-> [-> [-> ->]]]. destruct (gm_w 2 (-s) (cyc z) ltac:(lia)) as [-> [-> [-> ->]]]. destruct (gm_w 0 s z ltac:(lia)) as [-> [-> [-> ->]]]. destruct (cyc_w z) as [-> [-> [-> ->]]]. repeat split; field. Qed.
