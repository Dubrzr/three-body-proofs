(* Le cout d'un concurrent quand la petite force tend vers 0 ; symetries ; un chemin derivable sans collision est un concurrent. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool Classical. From Coquelicot Require Import Coquelicot.
Require Import Outil26 Gen5 Base30 Chaine30 Conc30 Exis30 Lisse30 Euler30 Flot30 Conv30 Etat30 Limite30 Rot30 Donnee30 Taille30 Triple30 Lcb30 Paire30 Relev35. Open Scope R_scope.
(* changer le signe des racines *)
Definition fl (s:nat->R) (x:vec) : vec := fun i => match i with 4%nat|5%nat => s 0%nat*x i | 6%nat|7%nat => s 1%nat*x i | 8%nat|9%nat => s 2%nat*x i | _ => x i end.
Definition sgn3 (s:nat->R) := forall e, (e<3)%nat -> s e*s e = 1.
(* le miroir *)
Definition cj (x:vec) : vec := fun i => match i with 1%nat|3%nat|5%nat|7%nat|9%nat => -x i | _ => x i end.
Lemma fl_4 s x : ext4 (fl s x) x. Proof. intros i Hi. revert i Hi. apply q4; reflexivity. Qed.
Lemma fl_l s e x : (e<3)%nat -> l1 e (fl s x) = s e*l1 e x /\ l2 e (fl s x) = s e*l2 e x. Proof. revert e. apply t3; split; reflexivity. Qed.
Lemma fl_rel s x : sgn3 s -> rel x -> rel (fl s x).
Proof. intros Hs R e He. destruct (R e He) as [r1 [r2 r3]]. destruct (s_ext e _ _ (fl_4 s x)) as [-> [-> ->]]. destruct (fl_l s e x He) as [-> ->]. pose proof (Hs e He) as q. split; [|split]; auto. rewrite <- r1. replace ((s e*l1 e x)^2-(s e*l2 e x)^2) with (s e*s e*(l1 e x^2-l2 e x^2)) by ring. rewrite q. ring. rewrite <- r2. replace (2*(s e*l1 e x)*(s e*l2 e x)) with (s e*s e*(2*l1 e x*l2 e x)) by ring. rewrite q. ring. Qed.
Lemma fl_ext s x y : ext10 x y -> ext10 (fl s x) (fl s y). Proof. intros E i Hi. revert i Hi. apply i10; cbn [fl]; rewrite E by lia; reflexivity. Qed.
Lemma fl_fl s x : sgn3 s -> ext10 (fl s (fl s x)) x.
Proof. intro H. pose proof (H 0%nat ltac:(lia)) as a. pose proof (H 1%nat ltac:(lia)) as b. pose proof (H 2%nat ltac:(lia)) as c. intros i Hi. revert i Hi. apply i10; cbn [fl]; try reflexivity; rewrite <- Rmult_assoc; rewrite ?a,?b,?c; ring. Qed.
Lemma cj_s e x : s1 e (cj x) = s1 e x /\ s2 e (cj x) = -s2 e x. Proof. destruct e as [|[|e]]; cbn [s1 s2 cj]; split; ring. Qed.
Lemma cj_l e x : (e<3)%nat -> l1 e (cj x) = l1 e x /\ l2 e (cj x) = -l2 e x. Proof. revert e. apply t3; split; reflexivity. Qed.
Lemma cj_n e x : ns e (cj x) = ns e x. Proof. unfold ns,nr. destruct (cj_s e x) as [-> ->]. f_equal. ring. Qed.
Lemma cj_rel x : rel x -> rel (cj x).
Proof. intros R e He. destruct (R e He) as [r1 [r2 r3]]. rewrite cj_n. destruct (cj_s e x) as [-> ->]. destruct (cj_l e x He) as [-> ->]. split; [|split]; auto. rewrite <- r1. ring. rewrite <- r2. ring. Qed.
Lemma cj_ext x y : ext10 x y -> ext10 (cj x) (cj y). Proof. intros E i Hi. revert i Hi. apply i10; cbn [cj]; rewrite E by lia; reflexivity. Qed.
Lemma cj_cj x : ext10 (cj (cj x)) x. Proof. intros i Hi. revert i Hi. apply i10; cbn [cj]; ring. Qed.
(* deux releves des memes positions different par des signes *)
Lemma deux_rel x y : rel x -> rel y -> ext4 x y -> exists s, sgn3 s /\ ext10 (fl s x) y.
Proof. intros Rx Ry E. assert (Q: forall e, (e<3)%nat -> exists s, s*s = 1 /\ s*l1 e x = l1 e y /\ s*l2 e x = l2 e y).
 { intros e He. destruct (Rx e He) as [a1 [a2 a3]]. destruct (Ry e He) as [b1 [b2 b3]]. destruct (s_ext e _ _ E) as [e1 [e2 e3]]. rewrite e1 in a1. rewrite e2 in a2. pose proof (l_n x e Rx He) as nx. pose proof (l_n y e Ry He) as ny. rewrite e3 in nx. set (p := l1 e x) in *. set (q := l2 e x) in *. set (p' := l1 e y) in *. set (q' := l2 e y) in *.
   assert (K: (p-p')*(p+p')-(q-q')*(q+q') = 0) by (replace ((p-p')*(p+p')-(q-q')*(q+q')) with ((p^2-q^2)-(p'^2-q'^2)) by ring; lra). assert (P2: p^2 = p'^2) by lra. assert (Q2: q^2 = q'^2) by lra. assert (PQ: p*q = p'*q') by lra. rewrite e3 in a3.
   destruct (Req_dec p 0) as [z|z]. - assert (p' = 0) by (apply Rsqr_0_uniq; unfold Rsqr; rewrite z in P2; lra). assert (q<>0) by (intro z2; rewrite z,z2 in nx; lra). destruct (Rmult_integral (q-q') (q+q') ltac:(lra)) as [k|k]. exists 1. repeat split; lra. exists (-1). repeat split; lra.
   - destruct (Rmult_integral (p-p') (p+p') ltac:(lra)) as [k|k]. + assert (k': p = p') by lra. exists 1. rewrite <- k' in PQ. apply Rmult_eq_reg_l in PQ; auto. repeat split; lra. + assert (k': p' = -p) by lra. exists (-1). rewrite k' in PQ. assert (q = -q') by (apply (Rmult_eq_reg_l p); auto; lra). repeat split; lra. }
 destruct (Q 0%nat ltac:(lia)) as [a [a1 [a2 a3]]]. destruct (Q 1%nat ltac:(lia)) as [b [b1 [b2 b3]]]. destruct (Q 2%nat ltac:(lia)) as [c [c1 [c2 c3]]]. exists (fun e => match e with 0%nat => a | 1%nat => b | _ => c end). split. unfold sgn3. apply t3; auto. intros i Hi. revert i Hi. apply i10; cbn [fl]; try (apply E; lia); auto. Qed.
Section C.
Variables m1 m2 m3 : R. Hypotheses (M1 : 0<m1) (M2 : 0<m2) (M3 : 0<m3).
Notation Kq := (Kq m1 m2 m3). Notation Dq := (Dq m1 m2 m3). Notation W := (W m1 m2 m3). Notation Ms := (Ms m1 m2 m3). Notation mu := (mu m1 m2 m3). Notation atteint := (atteint m1 m2 m3).
Lemma atteint_iso (F:vec->vec) dl h X Y c : (forall x, rel x -> rel (F x)) -> (forall e x y, (e<3)%nat -> l1 e (F x)*l1 e (F y)+l2 e (F x)*l2 e (F y) = l1 e x*l1 e y+l2 e x*l2 e y) -> (forall x y, ext10 x y -> ext10 (F x) (F y)) -> (forall x y, Kq (dfr (F x) (F y)) = Kq (dfr x y)) -> (forall x, W dl (F x) = W dl x) ->
 atteint dl h X Y c -> atteint dl h (F X) (F Y) c.
Proof. intros H1 H2 H4 H5 H6 [T0 [t0 K]]. exists T0. split; auto. intros eta e0. destruct (K eta e0) as [z [z0 Kz]]. exists z. split; auto. intros tau n A B. destruct (Kz tau n A B) as [Z [[C1 C2] [E1 [E2 E3]]]]. exists (fun j => F (Z j)). split; [split|split; [now apply H4|split; [now apply H4|]]].
 - intros j Hj. apply H1. now apply C1. - intros j e Hj He. rewrite H2 by auto. now apply C2.
 - eapply Rle_trans; [|exact E3]. right. unfold Chaine30.Cst. apply som_ext. intros j Hj. now rewrite H5,H6. Qed.
Lemma atteint_fl s dl h X Y c : sgn3 s -> atteint dl h X Y c -> atteint dl h (fl s X) (fl s Y) c.
Proof. intro Hs. apply (atteint_iso (fl s)). - intros; now apply fl_rel. - intros e x y He. destruct (fl_l s e x He) as [-> ->]. destruct (fl_l s e y He) as [-> ->]. replace (s e*l1 e x*(s e*l1 e y)+s e*l2 e x*(s e*l2 e y)) with (s e*s e*(l1 e x*l1 e y+l2 e x*l2 e y)) by ring. rewrite (Hs e He). ring. - intros; now apply fl_ext. - intros x y. apply Kq_ext. intros i Hi. unfold dfr. now rewrite !fl_4 by auto. - intro x. apply W_ext. apply fl_4. Qed.
Lemma atteint_cj dl h X Y c : atteint dl h X Y c -> atteint dl h (cj X) (cj Y) c.
Proof. apply (atteint_iso cj). - intros; now apply cj_rel. - intros e x y He. destruct (cj_l e x He) as [-> ->]. destruct (cj_l e y He) as [-> ->]. ring. - intros; now apply cj_ext.
 - intros x y. unfold Base30.Kq,tr. assert (Q: forall e, s1 e (dfr (cj x) (cj y))^2+s2 e (dfr (cj x) (cj y))^2 = s1 e (dfr x y)^2+s2 e (dfr x y)^2) by (intro e; destruct (s_dfr e (cj x) (cj y)) as [-> ->]; destruct (s_dfr e x y) as [-> ->]; destruct (cj_s e x) as [-> ->]; destruct (cj_s e y) as [-> ->]; ring). now rewrite !Q.
 - intro x. unfold Base30.W,tr. now rewrite !cj_n. Qed.
(* le cout a la limite *)
Definition attl h X Z c := forall ep, 0<ep -> exists d0, 0<d0 /\ forall dl, 0<dl<=d0 -> atteint dl h X Z (c+ep).
Lemma attl_le h X Z c c' : c<=c' -> attl h X Z c -> attl h X Z c'.
Proof. intros H K ep e0. destruct (K ep e0) as [d [d0 Hd]]. exists d. split; auto. intros dl Hdl. apply (atteint_le m1 m2 m3 dl h X Z (c+ep)). lra. now apply Hd. Qed.
Lemma attl_ext h X Z X' Z' c : ext10 X X' -> ext10 Z Z' -> attl h X Z c -> attl h X' Z' c.
Proof. intros H H' K ep e0. destruct (K ep e0) as [d [d0 Hd]]. exists d. split; auto. intros dl Hdl. apply (atteint_ext m1 m2 m3 dl h X Z); auto. Qed.
Lemma attl_tr h X Y Z c c' : attl h X Y c -> attl h Y Z c' -> attl h X Z (c+c').
Proof. intros H K ep e0. destruct (H (ep/2) ltac:(lra)) as [d [d0 Hd]]. destruct (K (ep/2) ltac:(lra)) as [d' [d0' Hd']]. exists (Rmin d d'). pose proof (Rmin_l d d'). pose proof (Rmin_r d d'). split. now apply Rmin_glb_lt. intros dl Hdl. replace (c+c'+ep) with ((c+ep/2)+(c'+ep/2)) by field. apply (atteint_tr m1 m2 m3 dl h X Y). apply Hd; lra. apply Hd'; lra. Qed.
Lemma attl_rev h X Y c : rel Y -> attl h X Y c -> attl h Y X c.
Proof. intros RY K ep e0. destruct (K ep e0) as [d [d0 Hd]]. exists d. split; auto. intros dl Hdl. apply (atteint_rev m1 m2 m3 M1 M2 M3); auto. lra. Qed.
Lemma attl_fl s h X Y c : sgn3 s -> attl h X Y c -> attl h (fl s X) (fl s Y) c.
Proof. intros Hs K ep e0. destruct (K ep e0) as [d [d0 Hd]]. exists d. split; auto. intros dl Hdl. apply atteint_fl; auto. Qed.
Lemma attl_cj h X Y c : attl h X Y c -> attl h (cj X) (cj Y) c.
Proof. intros K ep e0. destruct (K ep e0) as [d [d0 Hd]]. exists d. split; auto. intros dl Hdl. apply atteint_cj; auto. Qed.
Lemma attl_rot a h X Y c : attl h X Y c -> attl h (rot a X) (rot a Y) c.
Proof. intros K ep e0. destruct (K ep e0) as [d [d0 Hd]]. exists d. split; auto. intros dl Hdl. apply atteint_rot; auto. Qed.
Definition V2 (x:vec) := tr (fun e => mu e*/ns e x^2).
Lemma W_V dl x : W dl x = W 0 x+dl*V2 x. Proof. unfold Base30.W,V2,tr. ring. Qed.
Lemma ns_cont (p:R->vec) e u : (forall i, (i<4)%nat -> continuous (fun t => p t i) u) -> continuous (fun t => ns e (p t)) u.
Proof. intro C. destruct (s_cont p e u C) as [a b]. apply (continuous_ext (fun t => sqrt (s1 e (p t)*s1 e (p t)+s2 e (p t)*s2 e (p t)))). intro v. unfold ns,nr. f_equal. ring. apply ctq. apply ctp; now apply ctm. Qed.
(* un chemin derivable releve *)
Theorem attl_chemin h a b (p p':R->vec) (lam k k':R->R) c : 0<=h -> a<b -> (forall u, a<=u<=b -> forall i, (i<4)%nat -> is_derive (fun u => p u i) u (p' u i)) -> (forall u, a<=u<=b -> forall i, (i<4)%nat -> continuous (fun u => p' u i) u) -> (forall u, a<=u<=b -> forall i, (i<10)%nat -> continuous (fun u => p u i) u) -> (forall u, a<=u<=b -> rel (p u)) ->
 (forall u, a<=u<=b -> 0<lam u) -> (forall u, a<=u<=b -> continuous lam u) -> (forall u, a<=u<=b -> is_derive k u (k' u)) -> (forall u, a<=u<=b -> Kq (p' u)/lam u+lam u*(W 0 (p u)+h)<=c+k' u) -> attl h (p a) (p b) (c*(b-a)+(k b-k a)).
Proof. intros Hh ab Dp Cp' Cp Rp Lp Lc Dk Hr ep e0. assert (Cv: forall u, a<=u<=b -> continuous (fun u => V2 (p u)) u). { intros u Hu. assert (Q: forall e, (e<3)%nat -> continuous (fun u => mu e*/ns e (p u)^2) u). { intros e He. apply ctm. apply continuous_const. assert (n0: 0<ns e (p u)) by (now apply (Rp u Hu e He)). apply (cti (fun u => ns e (p u)^2)). apply pow_nonzero. lra. apply (continuous_ext (fun u => ns e (p u)*ns e (p u))). intro; eqR; ring. apply ctm; apply ns_cont; intros i Hi; apply Cp; auto; lia. }
   unfold V2,tr. apply ctp. apply ctp; apply Q; lia. apply Q; lia. }
 destruct (borne (fun u => V2 (p u)) a b ltac:(lra) Cv) as [B [B0 HB]]. destruct (borne lam a b ltac:(lra) Lc) as [L [L0 HL]]. set (d0 := ep/((L*B+1)*(b-a))). assert (LB: 0<=L*B) by now apply Rmult_le_pos. assert (d00: 0<d0) by (apply Rdiv_lt_0_compat; auto; apply Rmult_lt_0_compat; lra). exists d0. split; auto. intros dl Hdl.
 assert (E: dl*(L*B)*(b-a)<=ep). { apply Rle_trans with (d0*((L*B+1)*(b-a))). rewrite Rmult_assoc. apply Rmult_le_compat; try lra. apply Rmult_le_pos; lra. right. unfold d0. field. lra. }
 apply (atteint_le m1 m2 m3 dl h _ _ ((c*b+k b+dl*(L*B)*b)-(c*a+k a+dl*(L*B)*a))). replace (c*(b-a)+(k b-k a)+ep) with ((c*b+k b)-(c*a+k a)+ep) by ring. replace (c*b+k b+dl*(L*B)*b-(c*a+k a+dl*(L*B)*a)) with ((c*b+k b)-(c*a+k a)+dl*(L*B)*(b-a)) by ring. lra.
 apply (atteint_ab m1 m2 m3 M1 M2 M3 dl h a b p p' lam (fun u => c*u+k u+dl*(L*B)*u) (fun u => c+k' u+dl*(L*B))); auto. lra.
 - intros u Hu. evar_last. apply dso. apply dso. apply (is_derive_scal (fun u => u) u c). apply is_derive_id. now apply Dk. apply (is_derive_scal (fun u => u) u (dl*(L*B))). apply is_derive_id. eqR. change (c*1+k' u+dl*(L*B)*1 = c+k' u+dl*(L*B)). ring.
 - intros u Hu. rewrite W_V. pose proof (Hr u Hu) as r. pose proof (HB u Hu) as b1. cbv beta in b1. pose proof (HL u Hu) as l1_. pose proof (Lp u Hu) as l0. rewrite (Rabs_right (lam u)) in l1_ by lra. pose proof (Rle_abs (V2 (p u))) as b2. assert (lam u*(dl*V2 (p u))<=dl*(L*B)). { replace (lam u*(dl*V2 (p u))) with (dl*(lam u*V2 (p u))) by ring. apply Rmult_le_compat_l. lra. apply Rle_trans with (lam u*B). apply Rmult_le_compat_l; lra. apply Rmult_le_compat_r; lra. } replace (lam u*(W 0 (p u)+dl*V2 (p u)+h)) with (lam u*(W 0 (p u)+h)+lam u*(dl*V2 (p u))) by ring. lra. Qed.
End C.
