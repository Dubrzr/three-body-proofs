(* Le troisieme theoreme de Mirror.v : la plupart des paires de triangles. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool Classical Ranalysis5. From Coquelicot Require Import Coquelicot.
Require Import Gen1 Gen2 Gen5 Local Flot FlotH Topo1 Vis Prog26 Outil26 Flot26 Fam26 Base30 Chaine30 Euler30 Flot30 Conv30 Etat30 Limite30 Rot30 Donnee30 Taille30 Triple30 Voisin30 Vol30 Bornes30 Exact Triangles Absolu Angle Final30 Spin31 Coupe31 Signe31 Choc31 Generic31 Strict31 Final31 AnyPair Echange33 Paires33 Strict33 Mots33 Trois33 Classes33 Ouvert33 Toutes33 Mirror Miroir33. Open Scope R_scope.
(* le signe demande par la calibration, ecrit avec un determinant *)
Lemma chg_k zA zB e f : (e<3)%nat -> (f<3)%nat -> e<>f -> exists k, forall c1 c2, chg zA zB e f c1 c2 = k*dt2 (T1_ e (Dd zA zB)) (T2_ e (Dd zA zB)) c1 c2.
Proof. intros He Hf N. unfold chg,dt2. six e f; cbn [vef v4 s1 s2 sge]; [exists (2/3)|exists (-2/3)|exists (-2/3)|exists (2/3)|exists (2/3)|exists (-2/3)]; intros; field. Qed.
Lemma T_D e x y : T1_ e (Dd x y) = T1D e x y /\ T2_ e (Dd x y) = T2D e x y. Proof. destruct e as [|[|e]]; cbn [T1_ T2_]; unfold Dd; split; ring. Qed.
Lemma chg_pos zA zB ep e f c1 c2 : (e<3)%nat -> (f<3)%nat -> e<>f -> 0<ep*aire zA zB -> 0<dt2 (T1D e zA zB) (T2D e zA zB) c1 c2*dt2 (T1D e zA zB) (T2D e zA zB) (-T1D f zA zB) (-T2D f zA zB) -> 0<=ep*chg zA zB e f c1 c2.
Proof. intros He Hf N P Q. destruct (chg_k zA zB e f He Hf N) as [k K]. pose proof (chg_aire zA zB f e Hf He (not_eq_sym N)) as A. rewrite K in A |- *. destruct (T_D e zA zB) as [d1 d2]. destruct (T_D f zA zB) as [d3 d4]. rewrite d1,d2,d3,d4 in A. rewrite d1,d2.
 set (u := dt2 (T1D e zA zB) (T2D e zA zB) c1 c2) in *. set (v := dt2 (T1D e zA zB) (T2D e zA zB) (-T1D f zA zB) (-T2D f zA zB)) in *.
 assert (P': 0<ep*k*v) by (replace (ep*k*v) with (2*(ep*aire zA zB)) by (replace (ep*k*v) with (ep*(k*v)) by ring; rewrite A; ring); lra).
 assert (Z: 0<(ep*k*v)*(u*v)) by now apply Rmult_lt_0_compat. replace ((ep*k*v)*(u*v)) with ((ep*(k*u))*(v*v)) in Z by ring. assert (v0: v<>0) by (intro E; rewrite E in Q; lra). assert (vv: 0<v*v) by (pose proof (Rsqr_pos_lt v v0) as w; exact w).
 left. apply (Rmult_lt_reg_r (v*v)); auto. lra. Qed.
Lemma m3s_mot e f g x y ep : (e<3)%nat -> (f<3)%nat -> (g<3)%nat -> e<>f -> f<>g -> 0<ep*aire x y -> m3s e f g x y -> exists w1 w2, mot3 x y ep e f g w1 w2.
Proof. intros He Hf Hg N1 N2 P [w1 [w2 [a [b [c [d m]]]]]]. exists w1,w2. unfold mot3. split; [lra|]. split; [lra|]. split. now apply chg_pos. split. now apply chg_pos; auto. destruct m as [m|m]; [now left|right]. now apply chg_pos. Qed.
(* les cotes et les etoiles *)
Definition si (e:nat) := match e with 0%nat => 2%nat | 1%nat => 0%nat | _ => 1%nat end.
Lemma sd_si e : (e<3)%nat -> sd (si e) = e /\ (si e<3)%nat. Proof. intro H. destruct e as [|[|[|e]]]; cbn [si sd]; lia. Qed.
Lemma closed2_cro h A B x y : 0<h -> triangle 1 1 1 h A -> triangle 1 1 1 h B -> (x<3)%nat -> (y<3)%nat -> closed2 1 h A B x y -> cro (sd x) (sd y) (fun k => -Rl_ A k) (Rl_ B)<18*K1 (fun k => -Rl_ A k).
Proof. intros Hh TA TB Hx Hy P. rewrite (cro_crossed h A B x y TA TB Hx Hy),KmA. destruct (tri_ns h A TA) as [_ ->]. unfold closed2 in P. lra. Qed.
Lemma closed3_m3s h A B x y z : 0<h -> triangle 1 1 1 h A -> triangle 1 1 1 h B -> (x<3)%nat -> (y<3)%nat -> (z<3)%nat -> closed3 1 h A B x y z -> m3s (sd x) (sd y) (sd z) (fun k => -Rl_ A k) (Rl_ B).
Proof. intros Hh TA TB Hx Hy Hz [w [P1 [P2 [P3 [P4 P5]]]]]. exists (3*w 0%nat),(3*w 1%nat). unfold m3w. rewrite KmA. destruct (tri_ns h A TA) as [_ ->].
 destruct (T_opp (sd x) (Rl_ A)) as [-> ->]. destruct (T_opp (sd y) (Rl_ A)) as [-> ->]. destruct (T_opp (sd z) (Rl_ A)) as [-> ->].
 destruct (sd_T h A x TA Hx) as [-> ->]. destruct (sd_T h A y TA Hy) as [-> ->]. destruct (sd_T h A z TA Hz) as [-> ->]. destruct (sd_T h B x TB Hx) as [-> ->]. destruct (sd_T h B y TB Hy) as [-> ->]. destruct (sd_T h B z TB Hz) as [-> ->].
 unfold crossed,square in P1,P2. unfold det,minus in P3,P4,P5. unfold nrj,dt2. cbv beta in *.
 split; [lra|]. split; [lra|]. split; [|split].
 - match type of P3 with 0 < ?u => match goal with |- 0 < ?v => replace v with (81*u) by ring; lra end end.
 - match type of P4 with 0 < ?u => match goal with |- 0 < ?v => replace v with (81*u) by ring; lra end end.
 - destruct P5 as [->|P5]; [now left|right]. match type of P5 with 0 < ?u => match goal with |- 0 < ?v => replace v with (81*u) by ring; lra end end. Qed.
(* les deux conditions, avec les cotes *)
Definition G1 (x y:nat->R) := forall e, (e<3)%nat -> forall f, (f<3)%nat -> e = f \/ m3s e f e x y.
Definition G3 (x y:nat->R) := forall e, (e<3)%nat -> forall f, (f<3)%nat -> forall g, (g<3)%nat -> (e = f \/ f = g \/ e = g) \/ (cro e f x y<18*K1 x \/ cro f g x y<18*K1 x \/ cro e g x y<18*K1 x \/ m3s e f g x y).
Lemma ouv_ou P Q x y : (P x y -> ouv P x y) -> (Q x y -> ouv Q x y) -> P x y \/ Q x y -> ouv (fun x y => P x y \/ Q x y) x y.
Proof. intros H K [p|q]. apply (ouv_imp P); auto. apply (ouv_imp Q); auto. Qed.
Lemma ouv_c (P:Prop) x y : P -> ouv (fun _ _ => P) x y. Proof. intro H. exists 1. split; [lra|auto]. Qed.
Lemma ouv_G1 x y : G1 x y -> ouv G1 x y.
Proof. intro H. unfold G1. apply (ouv_tous (fun e x y => forall f, (f<3)%nat -> e = f \/ m3s e f e x y)). intros e He. apply (ouv_tous (fun f x y => e = f \/ m3s e f e x y)). intros f Hf. apply (ouv_ou (fun _ _ => e = f) (fun x y => m3s e f e x y)). apply ouv_c. apply ouv_m3s. now apply H. Qed.
Lemma ouv_G3 x y : G3 x y -> ouv G3 x y.
Proof. intro H. unfold G3. apply (ouv_tous (fun e x y => forall f, (f<3)%nat -> forall g, (g<3)%nat -> (e = f \/ f = g \/ e = g) \/ (cro e f x y<18*K1 x \/ cro f g x y<18*K1 x \/ cro e g x y<18*K1 x \/ m3s e f g x y))). intros e He.
 apply (ouv_tous (fun f x y => forall g, (g<3)%nat -> (e = f \/ f = g \/ e = g) \/ (cro e f x y<18*K1 x \/ cro f g x y<18*K1 x \/ cro e g x y<18*K1 x \/ m3s e f g x y))). intros f Hf.
 apply (ouv_tous (fun g x y => (e = f \/ f = g \/ e = g) \/ (cro e f x y<18*K1 x \/ cro f g x y<18*K1 x \/ cro e g x y<18*K1 x \/ m3s e f g x y))). intros g Hg.
 apply (ouv_ou (fun _ _ => e = f \/ f = g \/ e = g) (fun x y => cro e f x y<18*K1 x \/ cro f g x y<18*K1 x \/ cro e g x y<18*K1 x \/ m3s e f g x y)). apply ouv_c. 2: now apply H.
 apply (ouv_ou (fun x y => cro e f x y<18*K1 x) (fun x y => cro f g x y<18*K1 x \/ cro e g x y<18*K1 x \/ m3s e f g x y)). apply ouv_cro.
 apply (ouv_ou (fun x y => cro f g x y<18*K1 x) (fun x y => cro e g x y<18*K1 x \/ m3s e f g x y)). apply ouv_cro.
 apply (ouv_ou (fun x y => cro e g x y<18*K1 x) (fun x y => m3s e f g x y)). apply ouv_cro. apply ouv_m3s. Qed.
Lemma G1_f x y : G1 x y -> ferme1 x y. Proof. intros H ep e2 P e f He Hf N. destruct (H e He f Hf) as [E|E]; [now destruct N|]. apply (m3s_mot e f e x y ep); auto. Qed.
Lemma G3_f x y : G3 x y -> ferme3 x y.
Proof. intros H ep e2 P e f g He Hf Hg N1 N2 N3. destruct (H e He f Hf g Hg) as [[E|[E|E]]|[E|[E|[E|E]]]]; try contradiction; [left|right; left|right; right; left|right; right; right]; try lra. apply (m3s_mot e f g x y ep); auto. Qed.
Theorem plupart1 h A B : 0<h -> triangle 1 1 1 h A -> triangle 1 1 1 h B -> good_pair 1 h A B -> forall eta, 0<eta ->
 exists A' B', triangle 1 1 1 h A' /\ triangle 1 1 1 h B' /\ close eta A' A /\ close eta B' B /\ flies 1 1 1 h A' B'.
Proof. intros Hh TA TB HG. destruct HG as [[x [y [Hx [Hy [N [P1 P2]]]]]]|HG]. exact (crossed1 h A B x y Hh TA TB Hx Hy N P1 P2).
 destruct (Rle_dec 0 (area2 A*area2 B)) as [L|L]. { intros eta e0. exact (unite h A B Hh TA TB L eta e0). }
 destruct (tri_ns h A TA) as [_ Ka]. destruct (tri_ns h B TB) as [_ Kb]. assert (Cx: crs (fun i => -Rl_ A i)*crs (Rl_ B)<=0). { assert (E: crs (fun i => -Rl_ A i) = crs (Rl_ A)) by (unfold crs; ring). rewrite E,!crs_area. lra. }
 apply uniteG; auto. destruct HG as [H|H].
 - assert (G: G1 (fun i => -Rl_ A i) (Rl_ B)). { intros e He f Hf. destruct (Nat.eq_dec e f) as [E|N]; [now left|right]. destruct (sd_si e He) as [E1 E2]. destruct (sd_si f Hf) as [F1 F2]. rewrite <- E1,<- F1. apply (closed3_m3s h A B); auto. apply H; auto. intro E. apply N. rewrite <- E1,<- F1. now rewrite E. }
   apply (approche G1); auto; try (rewrite KmA; lra). now apply ouv_G1. intros x y Kx EK Cx' Gn Gg eps e0. apply coeurV3; auto. now apply G1_f.
 - assert (G: G3 (fun i => -Rl_ A i) (Rl_ B)). { intros e He f Hf g Hg. destruct (Nat.eq_dec e f) as [E|N1]; [left; now left|]. destruct (Nat.eq_dec f g) as [E|N2]; [left; right; now left|]. destruct (Nat.eq_dec e g) as [E|N3]; [left; right; now right|]. right.
     destruct (sd_si e He) as [E1 E2]. destruct (sd_si f Hf) as [F1 F2]. destruct (sd_si g Hg) as [I1 I2]. destruct (H (si e) (si f) (si g) E2 F2 I2) as [P|[P|[P|P]]].
     1,2,3: intro E; first [apply N1; rewrite <- E1,<- F1; now rewrite E|apply N2; rewrite <- F1,<- I1; now rewrite E|apply N3; rewrite <- E1,<- I1; now rewrite E].
     - left. apply (closed2_cro h) in P; auto. now rewrite E1,F1 in P. - right; left. apply (closed2_cro h) in P; auto. now rewrite F1,I1 in P. - right; right; left. apply (closed2_cro h) in P; auto. now rewrite E1,I1 in P.
     - right; right; right. apply (closed3_m3s h) in P; auto. now rewrite E1,F1,I1 in P. }
   apply (approche G3); auto; try (rewrite KmA; lra). now apply ouv_G3. intros x y Kx EK Cx' Gn Gg eps e0. apply coeurV4; auto. now apply G3_f. Qed.
Lemma good_M M h A B : 0<M -> good_pair M h A B -> good_pair 1 (h/M) A B.
Proof. intros M0 H. assert (Lt: forall u v, crossed M u v<h -> crossed 1 u v<h/M). { intros u v Hu. rewrite crossed_M in Hu. apply (Rmult_lt_reg_l M); auto. replace (M*(h/M)) with h by (field; lra). exact Hu. }
 assert (L3: forall x y z, closed3 M h A B x y z -> closed3 1 (h/M) A B x y z) by (intros x y z [w [a [b c]]]; exists w; split; [now apply Lt|]; split; [now apply Lt|exact c]). unfold good_pair,closed2 in *.
 destruct H as [[x [y [a [b [c [d e]]]]]]|[H|H]]; [left; exists x,y; auto 10|right; left; auto|right; right]. intros x y z a b c d e f. destruct (H x y z a b c d e f) as [P|[P|[P|P]]]; auto. Qed.
Theorem good_pairs : good_pair_statement.
Proof. intros M h M0 Hh A B TA TB HG eta et0. assert (E: M*(h/M) = h) by (field; lra).
 destruct (plupart1 (h/M) A B ltac:(now apply Rdiv_lt_0_compat) (tri_1 M h A M0 TA) (tri_1 M h B M0 TB) (good_M M h A B M0 HG) eta et0) as [A' [B' [a [b [c [d f]]]]]]. exists A',B'.
 split; [|split; [|split; [exact c|split; [exact d|]]]]. rewrite <- E. now apply tri_M. rewrite <- E. now apply tri_M. rewrite <- E. now apply masse. Qed.
