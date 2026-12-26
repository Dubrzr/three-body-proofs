(* Justesse du comptage des zeros sur un pas. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool. From Bignums Require Import BigN BigZ. From Coquelicot Require Import Coquelicot.
Require Import Num Gen1 Gen2 Gen3 Gen4 Gen5 Prog Champ Poly Poly2 Pas Zeros. Import ListNotations. Open Scope R_scope.
Notation inb := (Num.inb P Sc). Notation zr := (list BigZ.t).
Lemma Sc_ok : (zz Sc = zz P-24)%Z. Proof. rewrite P56. reflexivity. Qed.
Lemma mkb x m e : Rabs (x*u1-iz m)<=iz e -> inb x (mk Sc m e). Proof. apply mk_ok; [exact Sc_ok|exact HP]. Qed.
Lemma inb_i x b : inb x b -> Rabs (x*u1-iz (bm b))<=iz (be b). Proof. now intros [H _]. Qed.
Lemma zle a b : BigZ.leb a b = true -> iz a<=iz b. Proof. rewrite BigZ.spec_leb. intro H. apply IZR_le. now apply Z.leb_le. Qed.
Lemma zlt a b : BigZ.ltb a b = true -> iz a<iz b. Proof. rewrite BigZ.spec_ltb. intro H. apply IZR_lt. now apply Z.ltb_lt. Qed.
Lemma Un_ok : iz Un = u1. Proof. unfold Un. rewrite shl by (rewrite P56; lia). unfold Num.un. change (zz 1%bigZ) with 1%Z. now rewrite Z.mul_1_l. Qed.
Lemma nz_nil i : nz i [] = 0%bigZ. Proof. destruct i; reflexivity. Qed.
Lemma bol_ok {n} X x (T:tm n) : (forall i, Rabs (X i)<=1) -> dans X x T -> inb x (bol T).
Proof. intros HX [C H]. unfold bol. apply mkb. rewrite zadd,zsub,zabs. pose proof (c0_ok X HX T C) as K. set (c := iz (c0 T)) in *. replace (x*u1-c) with ((x*u1-val X n (co T))+(val X n (co T)-c)) by ring. eapply Rle_trans; [apply Rabs_triang|]. lra. Qed.
(* Horner *)
Fixpoint hr (l:list R) (s acc:R) := match l with c::l => hr l s (acc*s+c) | [] => acc end.
Lemma horn_ok l : forall L s S acc A, Forall2 inb l L -> inb s S -> inb acc A -> inb (hr l s acc) (horn P Sc L S A).
Proof. induction l as [|c l IH]; intros L s S acc A H Hs HA; inversion H; subst; cbn [hr horn]; auto. apply IH; auto. apply plus_ok; try exact Sc_ok; try exact HP; auto. apply mul_ok; auto; try exact Sc_ok; try exact HP. Qed.
Lemma hr_som a s n : forall acc, hr (rev (map a (seq 0 n))) s acc = acc*s^n+som n (fun k => a k*s^k).
Proof. induction n as [|n IH]; intro acc. cbn. ring. rewrite seq_S,map_app,rev_app_distr. cbn [map rev app hr som pow Nat.add]. rewrite IH. ring. Qed.
Lemma horz_ok a n L s S : Forall2 inb (map a (seq 0 n)) L -> inb s S -> inb (som n (fun k => a k*s^k)) (horz L S).
Proof. intros H Hs. unfold horz. replace (som n (fun k => a k*s^k)) with (hr (rev (map a (seq 0 n))) s 0) by (rewrite hr_som; ring). apply horn_ok; auto. apply F2_rev,H. exact (i_0 P Sc). Qed.
Lemma sf_som f n : sum_f_R0 f n = som (S n) f. Proof. induction n as [|n IH]. simpl. ring. rewrite tech5,IH. reflexivity. Qed.
(* derivee *)
Definition dd (a:nat->R) (k:nat) := INR (S k)*a (S k).
Lemma F2_map {A B} (R0:R->A->Prop) (R1:R->B->Prop) (f:R->R) (g:A->B) l L : (forall x y, R0 x y -> R1 (f x) (g y)) -> Forall2 R0 l L -> Forall2 R1 (map f l) (map g L).
Proof. intros H K. induction K; simpl; constructor; auto. Qed.
Lemma deriv_ok a L : forall m n, Forall2 inb (map a (seq m n)) L -> Forall2 inb (map (fun k => INR k*a k) (seq m n)) (map2 (fun n c => mk Sc (n*bm c)%bigZ (n*be c)%bigZ) (map (fun n => BigZ.of_Z (Z.of_nat n)) (seq m n)) L).
Proof. induction L as [|x L IH]; intros m [|n] H; cbn [seq map] in *; inversion H; subst; cbn [map2]; constructor; auto. apply mkb. rewrite !zmul,BigZ.spec_of_Z,<- INR_IZR_INZ. pose proof (inb_i _ _ H3) as K. replace (INR m*a m*u1-INR m*iz (bm x)) with (INR m*(a m*u1-iz (bm x))) by ring. rewrite Rabs_mult,(Rabs_right (INR m)) by (apply Rle_ge,pos_INR). apply Rmult_le_compat_l; auto using pos_INR. Qed.
Lemma deriv_ok2 a L n : Forall2 inb (map a (seq 0 (S n))) L -> Forall2 inb (map (dd a) (seq 0 n)) (deriv (List.tl L)).
Proof. intro H. cbn [seq map] in H. inversion H; subst. cbn [List.tl]. unfold deriv. assert (E: length l' = n). { apply Forall2_length in H4. now rewrite map_length,seq_length in H4. } rewrite E. pose proof (deriv_ok a l' 1 n H4) as K. rewrite <- (seq_shift n 0). rewrite <- (seq_shift n 0) in K. rewrite (map_map S (fun k => INR k*a k)) in K. exact K. Qed.
Lemma pui k r : 0<=r<1 -> INR (S k)*r^k<=/(1-r).
Proof. intros [A B]. assert (G: forall k, INR (S k)*r^k<=som (S k) (fun j => r^j)). { induction k0 as [|j IH]. simpl. lra. cbn [som]. rewrite S_INR. cbn [som] in IH. assert (P0: 0<=r^j) by now apply pow_le. replace (r^S j) with (r*r^j) by reflexivity. assert (Q: INR (S j)*(r*r^j)<=INR (S j)*r^j). { apply Rmult_le_compat_l. apply pos_INR. nra. } lra. }
 eapply Rle_trans; [apply G|]. assert (E: (1-r)*som (S k) (fun j => r^j) = 1-r^S k). { clear G. induction k as [|k IH]. simpl. ring. cbn [som] in *. rewrite Rmult_plus_distr_l,IH. simpl. ring. } apply Rmult_le_reg_l with (1-r). lra. rewrite E,Rinv_r by lra. assert (0<=r^S k) by now apply pow_le. lra. Qed.
Lemma reste_d f N w s r : bd f -> (forall M, Nf (tl N f) M<=w) -> 0<=s<=r -> r<1 -> Rabs (PSeries (PS_derive f) s-som N (fun k => dd f k*s^k))<=w/(1-r).
Proof. intros B W Hs R1. assert (W0: 0<=w) by (eapply Rle_trans; [apply (Nf_pos (tl N f) 0)|apply W]). assert (E: ex_series (fun k => PS_derive f k*s^k)). { apply ex_pseries_R. apply CV_radius_inside. rewrite CV_radius_derive. apply bd_ray; auto. rewrite Rabs_right; lra. } apply Series_correct in E.
 apply (lim_borne (sum_f_R0 (fun k => PS_derive f k*s^k)) (PSeries (PS_derive f) s) _ _ N). - unfold PSeries. eapply is_lim_seq_ext; [|exact E]. intro n. apply sum_n_Reals.
 - intros m Hm. rewrite sf_som. apply Rle_trans with (Nf (tl N f) (S m)*/(1-r)); [|unfold Rdiv; apply Rmult_le_compat_r; [apply Rlt_le,Rinv_0_lt_compat; lra|apply W]].
   assert (G: forall m, (N<=m)%nat -> Rabs (som m (fun k => PS_derive f k*s^k)-som N (fun k => dd f k*s^k))<=Nf (tl N f) m*/(1-r)).
   { clear m Hm. induction 1 as [|m Hm IH]. - unfold PS_derive,dd. unfold Rminus. rewrite Rplus_opp_r,Rabs_R0. apply Rmult_le_pos. apply Nf_pos. apply Rlt_le,Rinv_0_lt_compat. lra.
     - cbn [som]. unfold Nf in *. rewrite tech5,Rmult_plus_distr_r. replace (som m (fun k => PS_derive f k*s^k)+PS_derive f m*s^m-som N (fun k => dd f k*s^k)) with ((som m (fun k => PS_derive f k*s^k)-som N (fun k => dd f k*s^k))+PS_derive f m*s^m) by ring. eapply Rle_trans; [apply Rabs_triang|]. apply Rplus_le_compat; auto.
       unfold PS_derive,tl. replace (Nat.leb (S m) N) with false by (symmetry; apply Nat.leb_gt; lia). replace (INR (S m)*f (S m)*s^m) with (f (S m)*(INR (S m)*s^m)) by ring. rewrite Rabs_mult. apply Rmult_le_compat_l. apply Rabs_pos. rewrite Rabs_right. eapply Rle_trans; [apply (pui m s); lra|]. apply Rinv_le_contravar; lra.
       apply Rle_ge,Rmult_le_pos. apply pos_INR. apply pow_le. lra. }
   apply (G (S m)). lia. Qed.
Lemma dPS f s : bd f -> Rabs s<1 -> is_derive (PSeries f) s (PSeries (PS_derive f) s). Proof. intros B S. apply is_derive_PSeries. now apply bd_ray. Qed.
(* un intervalle *)
Lemma signe_ok x b t : inb x b -> signe b = Some t -> sg t x.
Proof. intros H E. apply inb_i in H. pose proof u1p as U. unfold signe in E. apply Rabs_le_between in H. destruct (BigZ.ltb (be b) (bm b)) eqn:A. - injection E as <-. apply zlt in A. simpl. apply Rmult_lt_reg_r with u1; auto. lra.
 - destruct (BigZ.ltb (bm b) (BigZ.opp (be b))) eqn:B; [|discriminate]. injection E as <-. apply zlt in B. rewrite zopp in B. simpl. apply Rmult_lt_reg_r with u1; auto. lra. Qed.
Lemma bint_ok a b s : iz a<=s*u1<=iz b -> inb s (bint a b).
Proof. intro H. unfold bint. apply mkb. rewrite zadd. rewrite !BigZ.spec_shiftr. change (zz 1%bigZ) with 1%Z. rewrite !sr by lia. rewrite BigZ.spec_add,BigZ.spec_sub. change (2^1)%Z with 2%Z. pose proof (div_bas (zz a+zz b) 2 ltac:(lia)) as [A1 A2]. pose proof (div_bas (zz b-zz a) 2 ltac:(lia)) as [B1 B2]. rewrite plus_IZR in A1,A2. rewrite minus_IZR in B1,B2. change (iz 2%bigZ) with 2. apply Rabs_le. lra. Qed.
Section Zer.
Variables (f:nat->R)(N:nat)(w:BigZ.t)(l:list bo). Hypotheses (Bf:bd f)(Hl:Forall2 inb (map f (seq 0 (S N))) l)(Hw:forall M, Nf (tl N f) M<=iz w/u1).
Lemma inb_el x y b r : inb x b -> Rabs (y-x)*u1<=iz r -> inb y (mk Sc (bm b) (be b+r)%bigZ).
Proof. intros H K. apply inb_i in H. apply mkb. rewrite zadd. pose proof u1p as U. replace (y*u1-iz (bm b)) with ((y-x)*u1+(x*u1-iz (bm b))) by ring. eapply Rle_trans; [apply Rabs_triang|]. rewrite Rabs_mult,(Rabs_right u1) by lra. lra. Qed.
Lemma BMX_ok x b : inb x b -> BigZ.leb (BigZ.abs (bm b)+be b)%bigZ BMX = true -> Rabs x<=64.
Proof. intros H E. apply zle in E. rewrite zadd,zabs in E. apply inb_i in H. pose proof u1p as U. assert (B: iz BMX = 64*u1). { unfold BMX. rewrite shl by (rewrite P56; lia). rewrite mult_IZR. reflexivity. } rewrite B in E.
 apply Rmult_le_reg_r with u1; auto. replace (Rabs x*u1) with (Rabs (x*u1)) by (rewrite Rabs_mult,(Rabs_right u1); lra). replace (x*u1) with ((x*u1-iz (bm b))+iz (bm b)) by ring. eapply Rle_trans; [apply Rabs_triang|]. lra. Qed.
Lemma un_int_ok a b x y : un_int l (deriv (List.tl l)) w a b x = Some y -> 0<=iz a/u1 /\ iz b/u1<1 /\ forall s1 s2, iz a/u1<=s1 -> s1<=s2 -> s2<=iz b/u1 -> avance x y (PSeries f) s1 s2 /\ forall z, s1<=z<=s2 -> Rabs (PSeries f z)<=64.
Proof. unfold un_int. destruct (BigZ.leb 0 a) eqn:Ea; [|discriminate]. destruct (BigZ.leb a b) eqn:Eab; [|discriminate]. destruct (BigZ.ltb b Un) eqn:Eb; [|discriminate]. cbn [andb negb]. apply zle in Ea,Eab. apply zlt in Eb. rewrite Un_ok in Eb. rewrite z0 in Ea. pose proof u1p as U. pose proof iu as I.
 cbv zeta. set (S := bint a b). set (vf := horz l S). destruct (BigZ.leb (BigZ.abs (bm (mk Sc (bm vf) (be vf+w)%bigZ))+be (mk Sc (bm vf) (be vf+w)%bigZ))%bigZ BMX) eqn:Em; [|discriminate]. set (vd := horz (deriv (List.tl l)) S). set (r := (BigZ.shiftl w P/(Un-b)+1)%bigZ). intro E.
 assert (b1: iz b/u1<1). { apply Rmult_lt_reg_r with u1; auto. unfold Rdiv. rewrite Rmult_assoc,Rinv_l by lra. lra. } assert (a0: 0<=iz a/u1) by (apply Rmult_le_pos; lra). split; auto. split; auto. intros s1 s2 H1 H12 H2.
 assert (IS: forall z, s1<=z<=s2 -> inb z S). { intros z Hz. apply bint_ok. split. - replace (iz a) with (iz a/u1*u1) by (field; lra). apply Rmult_le_compat_r; lra. - replace (iz b) with (iz b/u1*u1) by (field; lra). apply Rmult_le_compat_r; lra. }
 assert (VF: forall z, s1<=z<=s2 -> inb (PSeries f z) (mk Sc (bm vf) (be vf+w)%bigZ)).
 { intros z Hz. apply (inb_el (som (Datatypes.S N) (fun k => f k*z^k))). apply horz_ok; auto. pose proof (reste f N _ z Bf Hw ltac:(rewrite Rabs_right; lra)) as Q. rewrite sf_som in Q. apply Rmult_le_compat_r with (r := u1) in Q; [|lra]. unfold Rdiv in Q. rewrite Rmult_assoc,Rinv_l,Rmult_1_r in Q by lra. exact Q. }
 split; [|intros z Hz; exact (BMX_ok _ _ (VF z Hz) Em)].
 assert (W0: 0<=iz w/u1) by (eapply Rle_trans; [apply (Nf_pos (tl N f) 0)|apply Hw]).
 assert (VD: forall z, s1<=z<=s2 -> inb (PSeries (PS_derive f) z) (mk Sc (bm vd) (be vd+r)%bigZ)).
 { intros z Hz. apply (inb_el (som N (fun k => dd f k*z^k))). apply horz_ok; auto. now apply deriv_ok2. pose proof (reste_d f N _ z (iz b/u1) Bf Hw ltac:(lra) b1) as Q. apply Rmult_le_compat_r with (r := u1) in Q; [|lra]. eapply Rle_trans; [exact Q|]. unfold r. rewrite zadd,BigZ.spec_div,shl by (rewrite P56; lia). rewrite BigZ.spec_sub.
   assert (D: (0<zz Un-zz b)%Z) by (apply lt_IZR; rewrite minus_IZR,Un_ok; lra). pose proof (div_bas (zz w*2^zz P) (zz Un-zz b) D) as [_ K]. rewrite mult_IZR,minus_IZR,Un_ok in K. fold (Num.un P) in K. change (iz 1%bigZ) with 1.
   replace (iz w/u1/(1-iz b/u1)*u1) with (iz w*u1/(u1-iz b)) by (field; repeat split; lra). lra. }
 unfold avc in E. destruct x as [n s]. destruct (signe (mk Sc (bm vf) (be vf+w)%bigZ)) as [t|] eqn:Sf.
 - injection E as <-. apply av_signe; auto. intros z Hz. now apply (signe_ok _ _ _ (VF z Hz)).
 - destruct (signe (mk Sc (bm vd) (be vd+r)%bigZ)) as [t|] eqn:Sd; [|discriminate]. destruct (Bool.eqb s t) eqn:St; [discriminate|]. injection E as <-. apply (av_pente n s (PSeries f) (PSeries (PS_derive f))); auto. intros z Hz. apply dPS; auto. rewrite Rabs_right; lra.
   intros z Hz. replace (negb s) with t by (destruct s,t; simpl in *; congruence). now apply (signe_ok _ _ _ (VD z Hz)). Qed.
Lemma ints_ok pas slo shi j : forall a0 x y, ints l (deriv (List.tl l)) w a0 pas j slo shi x = Some y -> forall s, iz slo/u1<=s<=iz shi/u1 -> (j = 0%nat -> a0 = slo) -> 0<=iz a0/u1 /\ iz a0/u1<=s /\ s<1 /\ avance x y (PSeries f) (iz a0/u1) s /\ forall z, iz a0/u1<=z<=s -> Rabs (PSeries f z)<=64.
Proof. pose proof iu as I. induction j as [|j IH]; intros a0 x y H s Hs J.
 - rewrite (J eq_refl) in *. cbn [ints] in H. apply un_int_ok in H as [A0 [B1 H]]. split; auto. split. lra. split. lra. apply H; lra.
 - cbn [ints] in H. set (b := match j with O => slo | _ => (a0+pas)%bigZ end) in *. destruct (un_int l (deriv (List.tl l)) w a0 b x) as [z|] eqn:E; [|discriminate].
   assert (AB: iz a0<=iz b). { unfold un_int in E. destruct (BigZ.leb 0 a0); [|discriminate]. destruct (BigZ.leb a0 b) eqn:Eab; [|discriminate]. now apply zle. } apply un_int_ok in E as [A0 [B1 E]].
   assert (Jb: j = 0%nat -> b = slo) by (intros ->; reflexivity). destruct (IH b z y H s Hs Jb) as [H1 [H2 [H3 [H4 H5]]]]. assert (AB': iz a0/u1<=iz b/u1) by (apply Rmult_le_compat_r; lra). split; auto. split. lra. split; auto. destruct (E (iz a0/u1) (iz b/u1) ltac:(lra) ltac:(lra) ltac:(lra)) as [E1 E2]. split. apply (av_app x z y _ _ (iz b/u1)); auto. intros v Hv. destruct (Rle_dec v (iz b/u1)); [apply E2|apply H5]; lra. Qed.
End Zer.
