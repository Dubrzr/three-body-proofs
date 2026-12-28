(* Une application en forme normale : rotation d'angle al + b.(rayons au carre), plus des termes d'ordre au moins 5. L'etat de depart est bon. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List. From Coquelicot Require Import Coquelicot. Require Import Serie Alg Four Four2 Deriv Div Div2 Subst Subst2 Ordre Appli Etat Echelle Init Init2. Import ListNotations. Open Scope R_scope.
(* la partie normale *)
Definition ww (al:R*R) (b:nat->nat->R) (c:nat) (X:vec) : R := co c al+b c 0%nat*(X 0%nat*X 0%nat+X 2%nat*X 2%nat)+b c 1%nat*(X 1%nat*X 1%nat+X 3%nat*X 3%nat).
Definition RR (al:R*R) (b:nat->nat->R) (j:nat) (X:vec) : R := match j with
 | 0%nat => X 0%nat*cos (ww al b 0 X/2)-X 2%nat*sin (ww al b 0 X/2) | 2%nat => X 0%nat*sin (ww al b 0 X/2)+X 2%nat*cos (ww al b 0 X/2)
 | 1%nat => X 1%nat*cos (ww al b 1 X/2)-X 3%nat*sin (ww al b 1 X/2) | _ => X 1%nat*sin (ww al b 1 X/2)+X 3%nat*cos (ww al b 1 X/2) end.
(* sa valeur sur les cercles *)
Definition circ (al:R*R) (b:nat->nat->R) (s:R) (j:nat) (u v x y:R) : R := let w1 := fst al+s*s*(b 0%nat 0%nat*(u*u)+b 0%nat 1%nat*(v*v)) in let w2 := snd al+s*s*(b 1%nat 0%nat*(u*u)+b 1%nat 1%nat*(v*v)) in
 match j with 0%nat => s*(u*cos (x+w1/2)) | 2%nat => s*(u*sin (x+w1/2)) | 1%nat => s*(v*cos (y+w2/2)) | _ => s*(v*sin (y+w2/2)) end.
Definition cer (u v x y:R) : vec := fun i => match i with 0%nat => u*cos x | 1%nat => v*cos y | 2%nat => u*sin x | 3%nat => v*sin y | _ => 0 end.
Lemma RR_cer al b s j u v x y : (j<4)%nat -> RR al b j (fun i => s*cer u v x y i) = circ al b s j u v x y.
Proof. intro Hj. assert (E: forall a t, s*(a*cos t)*(s*(a*cos t))+s*(a*sin t)*(s*(a*sin t)) = s*s*(a*a)). { intros. pose proof (sin2_cos2 t) as Q. unfold Rsqr in Q. replace (s*(a*cos t)*(s*(a*cos t))+s*(a*sin t)*(s*(a*sin t))) with (s*s*(a*a)*(sin t*sin t+cos t*cos t)) by ring. rewrite Q. ring. }
 assert (E0: ww al b 0 (fun i => s*cer u v x y i) = fst al+s*s*(b 0%nat 0%nat*(u*u)+b 0%nat 1%nat*(v*v))). { unfold ww,cer. rewrite !E. cbn [co]. ring. } assert (E1: ww al b 1 (fun i => s*cer u v x y i) = snd al+s*s*(b 1%nat 0%nat*(u*u)+b 1%nat 1%nat*(v*v))). { unfold ww,cer. rewrite !E. cbn [co]. ring. }
 destruct j as [|[|[|[|j]]]]; try lia; unfold RR,circ; rewrite ?E0,?E1; cbn [cer]; rewrite ?cos_plus,?sin_plus; ring. Qed.
Section G.
Variables (al:R*R)(b bi:nat->nat->R)(s:R)(D:R*R->Prop).
Hypotheses (Hs:0<s<=1)(HD:forall z, D z -> 1<=fst z<=2 /\ 1<=snd z<=2)(Hbi:forall c c', (c<2)%nat -> (c'<2)%nat -> b c 0%nat*bi 0%nat c'+b c 1%nat*bi 1%nat c' = dl c c').
Notation L := (Lam D). Notation cb := (cb D). Notation bd := (@bd L cb). Notation C := (CB D).
Variables (q g:nat->nat->list mot)(rho:R)(Wq V:nat->R)(Vm:R).
Hypotheses (r0:0<rho)(Hq:forall j, ser (fun n => wps rho (q j n)) (Wq j))(Hg:forall j, ser (fun n => wps rho (g j n)) (V j))(HV:forall j, V j<=Vm)(H5:forall j, ord5 (g j)).
Hypothesis NF : forall j X, (j<4)%nat -> bv X rho -> val (q j) X = RR al b j X+val (g j) X.
Definition m1 := 1+2*Bb b. Definition A1 := 18*m1.
Lemma m1p : 1<=m1. Proof. unfold m1. pose proof (Bb0 b). lra. Qed.
Hypothesis small : s*(A1+1)<=rho/2.
Definition h0 : nat->L->R := fun _ _ => 0. Definition h1 : nat->L->R := fun c l => co c (omL al b s D l)/2.
Definition rd := rad D.
Definition Ps : nat->nat->list mot := fun j n => sc s (q j n).
Definition S0 : stt L := ST (KK rd h0) (KK rd h1) (UU rd h0) (UU rd h1) (NN h0) (NN h1) (QQ rd h1) (fun c c' l => s*s*(b c c'*rd c' l)) (fun c c' l => /(s*s)*(bi c c'*/rd c l)).
Lemma hh0 c : cb (fun l => cos (h0 c l)) m1 /\ cb (fun l => sin (h0 c l)) m1.
Proof. pose proof m1p. unfold h0. split. apply (b_eq C (fun _ => 1)). intro. now rewrite cos_0. apply (b_le C _ (Rabs 1)). rewrite Rabs_R1. lra. apply (ca_cst _ C). apply (b_eq C (fun _ => 0)). intro. now rewrite sin_0. apply (b_le C _ 0). lra. apply (b_0 C). Qed.
Lemma hh1 c : cb (fun l => cos (h1 c l)) m1 /\ cb (fun l => sin (h1 c l)) m1. Proof. unfold h1,m1. now apply cb_cs. Qed.
Lemma K0c l x i : at4 (KK rd h0) (l,x) i = cer (rd 0 l) (rd 1 l) (fst x) (snd x) i.
Proof. unfold at4. destruct i as [|[|[|[|i]]]]; cbn [Nat.ltb Nat.leb KK cer]; unfold ev2,h0; cbn [fst snd co]; rewrite ?cos_0,?sin_0; ring. Qed.
Lemma K1c l x j : (j<4)%nat -> s*KK rd h1 j (l,x) = circ al b s j (rd 0 l) (rd 1 l) (fst x) (snd x).
Proof. intro Hj. assert (E0: h1 0 l = (fst al+s*s*(b 0%nat 0%nat*(rd 0 l*rd 0 l)+b 0%nat 1%nat*(rd 1 l*rd 1 l)))/2) by reflexivity. assert (E1: h1 1 l = (snd al+s*s*(b 1%nat 0%nat*(rd 0 l*rd 0 l)+b 1%nat 1%nat*(rd 1 l*rd 1 l)))/2) by reflexivity.
 destruct j as [|[|[|[|j]]]]; try lia; cbn [KK]; unfold ev2,circ; cbn [fst snd co]; rewrite <- ?E0,<- ?E1,?cos_plus,?sin_plus; ring. Qed.
Lemma rdb c l : 1<=rd c l<=2. Proof. now apply rad_b. Qed.
Lemma cer_b u v x y : 0<=u<=3 -> 0<=v<=3 -> bv (cer u v x y) 3.
Proof. intros Hu Hv i. assert (G: forall a t, 0<=a<=3 -> Rabs (a*cos t)<=3 /\ Rabs (a*sin t)<=3). { intros a t Ha. rewrite !Rabs_mult,(Rabs_right a) by lra. assert (Rabs (cos t)<=1) by (apply Rabs_le; apply COS_bound). assert (Rabs (sin t)<=1) by (apply Rabs_le; apply SIN_bound). pose proof (Rabs_pos (cos t)). pose proof (Rabs_pos (sin t)). split; (apply Rle_trans with (3*1); [apply Rmult_le_compat; lra|lra]). }
 destruct i as [|[|[|[|i]]]]; cbn [cer]; try (apply G; auto). rewrite Rabs_R0. lra. Qed.
Lemma A3 : 18<=A1. Proof. unfold A1. pose proof m1p. lra. Qed.
Lemma sbv X m : m<=A1 -> bv X m -> bv (fun i => s*X i) (rho/2). Proof. intros Hm HX i. rewrite Rabs_mult,(Rabs_right s) by lra. specialize (HX i). apply Rle_trans with (s*(A1+1)); auto. apply Rmult_le_compat_l; lra. Qed.
Lemma half X : bv X (rho/2) -> bv X rho. Proof. intros H i. specialize (H i). lra. Qed.
Lemma VS (f:nat->nat->list mot) U j X : (forall j, ser (fun n => wps rho (f j n)) (U j)) -> bv (fun i => s*X i) rho -> val (f j) (fun i => s*X i) = s*val (fun n => sc s (f j n)) X. Proof. intros H K. apply (val_sc s ltac:(lra) (f j) rho (U j)); auto. Qed.
(* l'erreur sur K : les termes d'ordre 5 seulement *)
Lemma eK0 j p : (j<4)%nat -> eK Ps S0 j p = val (fun n => sc s (g j n)) (at4 (KK rd h0) p).
Proof. intro Hj. destruct p as [l x]. unfold eK,PV. cbn [K0 K1 S0]. set (X := at4 (KK rd h0) (l,x)). assert (BX: bv X 3). { intro i. unfold X. rewrite K0c. apply cer_b; pose proof (rdb 0 l); pose proof (rdb 1 l); lra. } pose proof A3 as a3. pose proof (half _ (sbv X 3 ltac:(lra) BX)) as Bs.
 assert (E: s*val (Ps j) X = s*KK rd h1 j (l,x)+s*val (fun n => sc s (g j n)) X). { rewrite K1c by auto. unfold Ps. rewrite <- (VS q Wq j X Hq Bs),<- (VS g V j X Hg Bs),NF by auto. f_equal. rewrite <- RR_cer by auto. unfold RR,ww. unfold X. rewrite !K0c. reflexivity. }
 apply Rmult_eq_reg_l with s; [|lra]. rewrite Rmult_minus_distr_l,E. ring. Qed.
Lemma N0c l x c i : (c<2)%nat -> at4 (fun i => NN h0 i c) (l,x) i = (match c with O => cer 1 0 (fst x) (snd x) i | _ => cer 0 1 (fst x) (snd x) i end).
Proof. intro Hc. unfold at4. destruct c as [|[|c]]; try lia; destruct i as [|[|[|[|i]]]]; cbn [Nat.ltb Nat.leb NN cer]; unfold ev2,h0,Z; cbn [fst snd co]; rewrite ?cos_0,?sin_0; ring. Qed.
Definition e0 (c:nat) : R := match c with O => 1 | _ => 0 end. Definition e1 (c:nat) : R := match c with O => 0 | _ => 1 end.
Lemma Cder l x j c : (j<4)%nat -> (c<2)%nat -> is_derive (fun t => circ al b s j (rd 0 l+e0 c*sin t) (rd 1 l+e1 c*sin t) (fst x) (snd x)) 0 (s*(NN h1 j c (l,x)+s2 (fun c' p => UU rd h1 j c' p*T S0 c' c (fst p)) (l,x))).
Proof. intros Hj Hc. assert (E0: h1 0 l = (fst al+s*s*(b 0%nat 0%nat*(rd 0 l*rd 0 l)+b 0%nat 1%nat*(rd 1 l*rd 1 l)))/2) by reflexivity. assert (E1: h1 1 l = (snd al+s*s*(b 1%nat 0%nat*(rd 0 l*rd 0 l)+b 1%nat 1%nat*(rd 1 l*rd 1 l)))/2) by reflexivity.
 set (u := rd 0 l) in *. set (v := rd 1 l) in *. destruct x as [x1 x2]. cbn [fst snd].
 destruct j as [|[|[|[|j]]]]; try lia; destruct c as [|[|c]]; try lia; unfold circ,e0,e1; cbn [NN UU T S0]; unfold ev2,Z,s2; cbn [fst snd co UU]; unfold ev2,Z; cbn [fst snd co]; fold u v; rewrite ?E0,?E1; (auto_derive; [auto|]); rewrite ?sin_0,?cos_0,?Rmult_0_r,?Rmult_1_l,?Rmult_0_l,?Rplus_0_r; unfold Rdiv; rewrite ?cos_plus,?sin_plus; field. Qed.
Lemma eN0 j c p : (j<4)%nat -> (c<2)%nat -> eN Ps S0 j c p = der (fun n => sc s (g j n)) (at4 (KK rd h0) p) (at4 (fun i => NN h0 i c) p).
Proof. intros Hj Hc. destruct p as [l x]. unfold eN,PD. cbn [K0 N0 N1 U1 S0]. set (X := at4 (KK rd h0) (l,x)). set (N := at4 (fun i => NN h0 i c) (l,x)). pose proof A3 as a3. pose proof (rdb 0 l) as u1. pose proof (rdb 1 l) as v1.
 assert (BX: bv X 3) by (intro i; unfold X; rewrite K0c; apply cer_b; lra). assert (BN: bv N 3) by (intro i; unfold N; rewrite N0c by auto; destruct c; apply cer_b; lra). pose proof (sbv X 3 ltac:(lra) BX) as Bs.
 set (Xt := fun (t:R) (i:nat) => s*cer (rd 0 l+e0 c*sin t) (rd 1 l+e1 c*sin t) (fst x) (snd x) i). set (Xt' := fun (t:R) (i:nat) => s*(cos t*N i)).
 assert (sb: forall t, -1<=sin t<=1) by (intro; apply SIN_bound). assert (cbd: forall t, Rabs (cos t)<=1) by (intro; apply Rabs_le; apply COS_bound).
 assert (B1: forall t, bv (Xt t) (rho/2)). { intro t. unfold Xt. apply (sbv (cer (rd 0 l+e0 c*sin t) (rd 1 l+e1 c*sin t) (fst x) (snd x)) 3). lra. specialize (sb t). apply cer_b; unfold e0,e1; destruct c; lra. }
 assert (B2: forall t, bv (Xt' t) (s*3)). { intros t i. unfold Xt'. rewrite !Rabs_mult,(Rabs_right s) by lra. apply Rmult_le_compat_l. lra. specialize (cbd t). specialize (BN i). pose proof (Rabs_pos (cos t)). pose proof (Rabs_pos (N i)). apply Rle_trans with (1*3). apply Rmult_le_compat; lra. lra. }
 assert (Dx: forall i t, is_derive (fun t => Xt t i) t (Xt' t i)). { intros i t. unfold Xt,Xt',N. rewrite N0c by auto. destruct c as [|[|c]]; try lia; destruct i as [|[|[|[|i]]]]; cbn [cer]; unfold e0,e1; auto_derive; auto; ring. }
 assert (X0: forall i, Xt 0 i = s*X i). { intro i. unfold Xt,X. rewrite K0c,sin_0. do 2 f_equal; ring. } assert (X0': forall i, Xt' 0 i = s*N i) by (intro i; unfold Xt'; rewrite cos_0; ring).
 assert (h2: 0<rho/2) by lra. assert (h3: rho/2+rho/2<=rho) by lra. assert (h4: 0<=rho/2) by lra.
 pose proof (chaine (q j) rho (Wq j) (rho/2) (rho/2) (Hq j) h2 h4 h3 Xt Xt' (s*3) 0 Dx B1 B2) as Dq. pose proof (chaine (g j) rho (V j) (rho/2) (rho/2) (Hg j) h2 h4 h3 Xt Xt' (s*3) 0 Dx B1 B2) as Dg. pose proof (Cder l x j c Hj Hc) as Dc.
 assert (E: der (q j) (Xt 0) (Xt' 0) = s*(NN h1 j c (l,x)+s2 (fun c' p => UU rd h1 j c' p*T S0 c' c (fst p)) (l,x))+der (g j) (Xt 0) (Xt' 0)).
 { rewrite <- (is_derive_unique _ _ _ Dq). apply is_derive_unique. apply (is_derive_ext (fun t => circ al b s j (rd 0 l+e0 c*sin t) (rd 1 l+e1 c*sin t) (fst x) (snd x)+val (g j) (Xt t))). intro t. rewrite NF by (auto using half). f_equal. symmetry. apply RR_cer. exact Hj. apply (is_derive_plus (V:=R_NormedModule) (fun t => circ al b s j (rd 0 l+e0 c*sin t) (rd 1 l+e1 c*sin t) (fst x) (snd x)) (fun t => val (g j) (Xt t))); auto. }
 rewrite (der_ext (q j) _ (fun i => s*X i) _ (fun i => s*N i) X0 X0'),(der_ext (g j) _ (fun i => s*X i) _ (fun i => s*N i) X0 X0') in E.
 assert (Q: exists d, 0<d /\ bv (fun i => s*X i) (rho-d) /\ 0<=rho-d). { exists (rho/2). split. lra. split. replace (rho-rho/2) with (rho/2) by field. exact Bs. lra. }
 rewrite (der_sc2 s ltac:(lra) (q j) rho (Wq j) X N 3 (Hq j) BN Q),(der_sc2 s ltac:(lra) (g j) rho (V j) X N 3 (Hg j) BN Q) in E. apply Rmult_eq_reg_l with s; [|lra]. unfold Ps. cbv beta in E |- *. rewrite !Rmult_minus_distr_l,E. ring. Qed.
End G.
