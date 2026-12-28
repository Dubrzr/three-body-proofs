(* Resultat VI : un vol accepte par le calcul donne une application contractante de facteur 63/64, dont les points fixes sont de vrais vols. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool FunctionalExtensionality. From Bignums Require Import BigZ. From Coquelicot Require Import Coquelicot.
Require Import Num SuiteM FlotM CodeM JetsM PenteM DJetsM MajoM ArcM ValeurM PassesM EtatM PointM BoutsM BoutsOkM FinOkM Code6M Depart6M Vol6M Fam6M Lien6M.
Import ListNotations. Open Scope R_scope.
Definition s5 (f:i5->R) := f F1+f F2+f F3+f F4+f F5.
Lemma s5_abs f : Rabs (s5 f)<=s5 (fun k => Rabs (f k)).
Proof. unfold s5. pose proof (Rabs_triang (f F1+f F2+f F3+f F4) (f F5)). pose proof (Rabs_triang (f F1+f F2+f F3) (f F4)). pose proof (Rabs_triang (f F1+f F2) (f F3)). pose proof (Rabs_triang (f F1) (f F2)). lra. Qed.
Lemma s5_le f g : (forall k, f k<=g k) -> s5 f<=s5 g. Proof. intro H. unfold s5. pose proof (H F1). pose proof (H F2). pose proof (H F3). pose proof (H F4). pose proof (H F5). lra. Qed.
Lemma s4_abs f : Rabs (s4 f)<=s4 (fun k => Rabs (f k)).
Proof. unfold s4. pose proof (Rabs_triang (f K1+f K2+f K3) (f K4)). pose proof (Rabs_triang (f K1+f K2) (f K3)). pose proof (Rabs_triang (f K1) (f K2)). lra. Qed.
Lemma s4_le f g : (forall k, f k<=g k) -> s4 f<=s4 g. Proof. intro H. unfold s4. pose proof (H K1). pose proof (H K2). pose proof (H K3). pose proof (H K4). lra. Qed.
Lemma z5_IZR f : IZR (zz (z5 f)) = s5 (fun k => IZR (zz (f k))). Proof. unfold z5,s5. rewrite !BigZ.spec_add,!plus_IZR. reflexivity. Qed.
Lemma z4_IZR' f : IZR (zz (z4 f)) = s4 (fun k => IZR (zz (f k))). Proof. unfold z4,s4. rewrite !BigZ.spec_add,!plus_IZR. reflexivity. Qed.
Lemma et5_ok f : et5 f = true -> forall j, f j = true. Proof. unfold et5. rewrite !andb_true_iff. intros [[[[a b] c] d] e] [| | | |]; auto. Qed.
Lemma p2z n : (0<=n)%Z -> 0<IZR (2^n). Proof. intro. apply IZR_lt,Z.pow_pos_nonneg; lia. Qed.
Lemma p2a a b : (0<=a)%Z -> (0<=b)%Z -> IZR (2^(a+b)) = IZR (2^a)*IZR (2^b). Proof. intros. now rewrite Z.pow_add_r,mult_IZR by lia. Qed.
Section C.
Variables P Sc : BigZ.t. Hypotheses (HS:(zz Sc = zz P-24)%Z)(HP:(40<=zz P)%Z).
Notation inb := (inb P Sc). Notation un := (un P).
Variables (A A':pos) (V:vol6) (kc L kb:BigZ.t).
Hypotheses (Kc:(0<=zz kc)%Z)(Kb:(0<=zz kb)%Z)(Ls0:(0<=zz (v_ls V))%Z)(LsL:(zz (v_ls V)<=zz L)%Z)(EA:forall j, (0<=zz (ep A j)<=zz L)%Z)(EA':forall j, (0<=zz (ep A' j)<=zz L)%Z).
Notation cR i k := (IZR (zz (v_C V i k))/IZR (2^zz kc)).
(* C inversible *)
Lemma inv_ok : inversible V kc kb = true -> forall r:i5->R, (forall i, s5 (fun k => cR i k*r k) = 0) -> forall i, r i = 0.
Proof. intros H r Hr. pose proof (p2z _ Kc) as q1. pose proof (p2z _ Kb) as q2. set (m := Rmax (Rabs (r F1)) (Rmax (Rabs (r F2)) (Rmax (Rabs (r F3)) (Rmax (Rabs (r F4)) (Rabs (r F5)))))).
 assert (Hm: forall i, Rabs (r i)<=m). { intro i. unfold m. pose proof (Rmax_l (Rabs (r F1)) (Rmax (Rabs (r F2)) (Rmax (Rabs (r F3)) (Rmax (Rabs (r F4)) (Rabs (r F5)))))). pose proof (Rmax_r (Rabs (r F1)) (Rmax (Rabs (r F2)) (Rmax (Rabs (r F3)) (Rmax (Rabs (r F4)) (Rabs (r F5)))))). pose proof (Rmax_l (Rabs (r F2)) (Rmax (Rabs (r F3)) (Rmax (Rabs (r F4)) (Rabs (r F5))))). pose proof (Rmax_r (Rabs (r F2)) (Rmax (Rabs (r F3)) (Rmax (Rabs (r F4)) (Rabs (r F5))))).
   pose proof (Rmax_l (Rabs (r F3)) (Rmax (Rabs (r F4)) (Rabs (r F5)))). pose proof (Rmax_r (Rabs (r F3)) (Rmax (Rabs (r F4)) (Rabs (r F5)))). pose proof (Rmax_l (Rabs (r F4)) (Rabs (r F5))). pose proof (Rmax_r (Rabs (r F4)) (Rabs (r F5))). destruct i; lra. }
 assert (HD: forall i, Rabs (r i)<=m/2).
 { intro i. pose proof (et5_ok _ H i) as h. apply leb_le in h. rewrite BigZ.spec_mul,shl in h by (rewrite BigZ.spec_add; lia). apply IZR_le in h. rewrite mult_IZR in h. change (zz 2%bigZ) with 2%Z in h. change (zz 1%bigZ) with 1%Z in h. rewrite Z.mul_1_l,BigZ.spec_add,p2a in h by auto. rewrite z5_IZR in h.
   set (D := fun j => (BigZ.abs (d5 i j*BigZ.shiftl 1 (kc+kb)-z5 (fun k => (v_I V i k*v_C V k j)%bigZ)))%bigZ) in *. set (Q := IZR (2^zz kc)*IZR (2^zz kb)) in *. assert (Q0: 0<Q) by now apply Rmult_lt_0_compat.
   assert (E: r i*Q = s5 (fun j => IZR (zz (d5 i j*BigZ.shiftl 1 (kc+kb)-z5 (fun k => (v_I V i k*v_C V k j)%bigZ))%bigZ)*r j)).
   { assert (Z0: s5 (fun k => IZR (zz (v_I V i k))*(IZR (2^zz kc)*s5 (fun j => cR k j*r j))) = 0) by (unfold s5 at 1; rewrite !Hr; ring).
     assert (S1: forall k, IZR (2^zz kc)*s5 (fun j => cR k j*r j) = s5 (fun j => IZR (zz (v_C V k j))*r j)) by (intro k; unfold s5; field; lra).
     assert (Z1: s5 (fun k => IZR (zz (v_I V i k))*s5 (fun j => IZR (zz (v_C V k j))*r j)) = 0). { rewrite <- Z0. unfold s5 at 1 3. now rewrite !S1. }
     assert (T: forall j, IZR (zz (d5 i j*BigZ.shiftl 1 (kc+kb)-z5 (fun k => (v_I V i k*v_C V k j)%bigZ))%bigZ) = IZR (zz (d5 i j))*Q-s5 (fun k => IZR (zz (v_I V i k))*IZR (zz (v_C V k j)))).
     { intro j. rewrite BigZ.spec_sub,BigZ.spec_mul,shl by (rewrite BigZ.spec_add; lia). change (zz 1%bigZ) with 1%Z. rewrite Z.mul_1_l,BigZ.spec_add,minus_IZR,mult_IZR,p2a,z5_IZR by auto. fold Q. unfold s5. rewrite !BigZ.spec_mul,!mult_IZR. reflexivity. }
     transitivity (r i*Q-s5 (fun k => IZR (zz (v_I V i k))*s5 (fun j => IZR (zz (v_C V k j))*r j))). rewrite Z1. ring. unfold s5 at 3. rewrite !T. unfold s5. destruct i; cbn [d5]; change (zz 1%bigZ) with 1%Z; change (zz 0%bigZ) with 0%Z; ring. }
   assert (B: Rabs (r i)*Q<=s5 (fun j => IZR (zz (D j)))*m). { rewrite <- (Rabs_right Q) at 1 by lra. rewrite <- Rabs_mult,E. eapply Rle_trans; [apply s5_abs|]. unfold s5. rewrite !Rmult_plus_distr_r.
     assert (G: forall j, Rabs (IZR (zz (d5 i j*BigZ.shiftl 1 (kc+kb)-z5 (fun k => (v_I V i k*v_C V k j)%bigZ))%bigZ)*r j)<=IZR (zz (D j))*m). { intro j. rewrite Rabs_mult. unfold D. rewrite BigZ.spec_abs,abs_IZR. apply Rmult_le_compat_l. apply Rabs_pos. apply Hm. }
     pose proof (G F1). pose proof (G F2). pose proof (G F3). pose proof (G F4). pose proof (G F5). lra. }
   apply Rmult_le_reg_r with Q; auto. eapply Rle_trans; [exact B|]. replace (m/2*Q) with ((Q/2)*m) by field. apply Rmult_le_compat_r. eapply Rle_trans; [apply Rabs_pos|apply (Hm F1)]. change (2*s5 (fun j => IZR (zz (D j)))<=Q) in h. lra. }
 assert (m0: m<=0). { assert (m<=m/2). { unfold m at 1. repeat apply Rmax_lub; apply HD. } lra. }
 intro i. pose proof (Hm i). pose proof (Rabs_pos (r i)). destruct (Req_dec (r i) 0); auto. pose proof (Rabs_pos_lt _ H2). lra. Qed.
Lemma dev6_ok (c:i5->BigZ.t) (q:Z) e t T B : (forall k, inb (T k) (B k)) -> (0<=e)%Z -> zz t = (q*2^(zz P+zz kc+e))%Z ->
 Rabs (IZR q-s5 (fun k => IZR (zz (c k))/IZR (2^zz kc)*T k)*/IZR (2^e))*IZR (2^(zz P+zz kc+e))<=IZR (zz (dev6 c t B)).
Proof. intros H He Et. pose proof (p2z _ Kc) as q1. pose proof (p2z _ He) as q2. pose proof (un0 P HP) as U. assert (Q: IZR (2^(zz P+zz kc+e)) = un*IZR (2^zz kc)*IZR (2^e)) by (rewrite !p2a by lia; reflexivity).
 unfold dev6. rewrite BigZ.spec_add,plus_IZR,BigZ.spec_abs,abs_IZR,BigZ.spec_sub,minus_IZR,Et,mult_IZR,!z5_IZR,Q. set (K := IZR (2^zz kc)) in *. set (E := IZR (2^e)) in *. rewrite <- (Rabs_right (un*K*E)) at 1 by (apply Rle_ge,Rlt_le,Rmult_lt_0_compat; [now apply Rmult_lt_0_compat|auto]). rewrite <- Rabs_mult.
 replace ((IZR q-s5 (fun k => IZR (zz (c k))/K*T k)*/E)*(un*K*E)) with (IZR q*(un*K*E)-s5 (fun k => IZR (zz (c k))*(T k*un))) by (unfold s5; field; lra).
 assert (S: s5 (fun k => IZR (zz (c k))*(T k*un)) = s5 (fun k => IZR (zz (c k*bm (B k))%bigZ))+s5 (fun k => IZR (zz (c k))*(T k*un-IZR (zz (bm (B k)))))). { unfold s5. rewrite !BigZ.spec_mul,!mult_IZR. ring. } rewrite S.
 match goal with |- Rabs (?a-(?b+?d))<=_ => replace (a-(b+d)) with ((a-b)+-d) by ring end. eapply Rle_trans; [apply Rabs_triang|]. apply Rplus_le_compat_l. rewrite Rabs_Ropp. eapply Rle_trans; [apply s5_abs|]. apply s5_le. intro k. rewrite Rabs_mult,BigZ.spec_mul,BigZ.spec_abs,mult_IZR,abs_IZR. apply Rmult_le_compat_l. apply Rabs_pos. apply (H k). Qed.
Variables (r0:i5->bo) (M:i4->i5->bo) (Ms:i5->bo).
Hypothesis HC : contracte P A A' V kc L r0 M Ms = true.
Notation UU := (IZR (2^(zz P+zz kc+zz L))).
Lemma UU0 : 0<UU. Proof. apply p2z. destruct (EA K1). lia. Qed.
Notation tb := (ta (ep A)). Notation tb' := (ta (ep A')). Notation sg := (sg6 V).
Lemma shl_ok x e : (0<=e<=zz L)%Z -> forall E, zz E = e -> IZR (zz (BigZ.shiftl x (L-E))) = IZR (zz x)*IZR (2^(zz L-e)).
Proof. intros He E EE. rewrite shl by (rewrite BigZ.spec_sub; lia). rewrite BigZ.spec_sub,EE,mult_IZR. reflexivity. Qed.
Lemma split_u e : (0<=e<=zz L)%Z -> UU = IZR (2^(zz P+zz kc+e))*IZR (2^(zz L-e)). Proof. intro H. rewrite <- p2a by lia. do 2 f_equal. lia. Qed.
(* une ligne : somme des coefficients de la difference *)
Lemma ligne_ok i (T:i4->i5->R) (Ts:i5->R) (al be:i4->R) (ga de:R) : (forall j k, inb (T j k) (M j k)) -> (forall k, inb (Ts k) (Ms k)) -> 0<=de -> (forall j, Rabs (al j)<=de) -> (forall j, Rabs (be j)<=de) -> Rabs ga<=de ->
 Rabs (s4 (fun j => (IZR (zz (dx i j))-s5 (fun k => cR i k*T j k)*tb j)*al j)+s4 (fun j => (IZR (zz (dy i j))+s5 (fun k => cR i k*(IZR (zz (rg A' k j))/un))*tb' j)*be j)+(IZR (zz (d5 i F5))-s5 (fun k => cR i k*Ts k)*sg)*ga)*UU<=IZR (zz (ligne P A A' V kc L M Ms i))*de.
Proof. intros HT HTs d0 Ha Hb Hg. pose proof UU0 as u0. pose proof (un0 P HP) as U. unfold ligne. rewrite !BigZ.spec_add,!plus_IZR,!z4_IZR'.
 assert (X1: forall j, Rabs ((IZR (zz (dx i j))-s5 (fun k => cR i k*T j k)*tb j)*al j)*UU<=IZR (zz (BigZ.shiftl (dev6 (v_C V i) (dx i j*BigZ.shiftl 1 (P+kc+ep A j)) (M j)) (L-ep A j)))*de).
 { intro j. rewrite (shl_ok _ _ (EA j) _ eq_refl),(split_u _ (EA j)),Rabs_mult. pose proof (dev6_ok (v_C V i) (zz (dx i j)) (zz (ep A j)) (dx i j*BigZ.shiftl 1 (P+kc+ep A j))%bigZ (T j) (M j) (HT j) (proj1 (EA j))) as D.
   rewrite BigZ.spec_mul,shl in D by (rewrite !BigZ.spec_add; destruct (EA j); lia). change (zz 1%bigZ) with 1%Z in D. rewrite Z.mul_1_l,!BigZ.spec_add in D. specialize (D eq_refl). unfold ta. pose proof (p2z (zz L-zz (ep A j)) ltac:(destruct (EA j); lia)) as p1.
   set (X := Rabs (_-_)) in *. set (Y := IZR (2^(zz P+zz kc+zz (ep A j)))) in *. set (W := IZR (zz (dev6 _ _ _))) in *. replace (X*Rabs (al j)*(Y*IZR (2^(zz L-zz (ep A j))))) with ((X*Y)*IZR (2^(zz L-zz (ep A j)))*Rabs (al j)) by ring.
   assert (0<=X*Y) by (apply Rmult_le_pos; [apply Rabs_pos|apply Rlt_le,p2z; destruct (EA j); lia]). apply Rmult_le_compat; auto. apply Rmult_le_pos; lra. apply Rabs_pos. apply Rmult_le_compat_r; lra. }
 assert (X2: forall j, Rabs ((IZR (zz (dy i j))+s5 (fun k => cR i k*(IZR (zz (rg A' k j))/un))*tb' j)*be j)*UU<=IZR (zz (BigZ.shiftl (BigZ.abs (dy i j*BigZ.shiftl 1 (P+kc+ep A' j)+z5 (fun k => (v_C V i k*rg A' k j)%bigZ))) (L-ep A' j)))*de).
 { intro j. rewrite (shl_ok _ _ (EA' j) _ eq_refl),(split_u _ (EA' j)),Rabs_mult. pose proof (p2z (zz L-zz (ep A' j)) ltac:(destruct (EA' j); lia)) as p1. pose proof (p2z _ (proj1 (EA' j))) as p3. pose proof (p2z _ Kc) as p4.
   assert (D: Rabs (IZR (zz (dy i j))+s5 (fun k => cR i k*(IZR (zz (rg A' k j))/un))*tb' j)*IZR (2^(zz P+zz kc+zz (ep A' j))) = IZR (zz (BigZ.abs (dy i j*BigZ.shiftl 1 (P+kc+ep A' j)+z5 (fun k => (v_C V i k*rg A' k j)%bigZ))%bigZ))).
   { rewrite BigZ.spec_abs,abs_IZR,BigZ.spec_add,plus_IZR,BigZ.spec_mul,shl by (rewrite !BigZ.spec_add; destruct (EA' j); lia). change (zz 1%bigZ) with 1%Z. rewrite Z.mul_1_l,!BigZ.spec_add,mult_IZR,z5_IZR. set (QQ := IZR (2^(zz P+zz kc+zz (ep A' j)))). assert (q0: 0<QQ) by (apply p2z; destruct (EA' j); lia).
     rewrite <- (Rabs_right QQ) at 1 by lra. rewrite <- Rabs_mult. f_equal. assert (Eq: QQ = un*IZR (2^zz kc)*IZR (2^zz (ep A' j))) by (unfold QQ; rewrite !p2a by (destruct (EA' j); lia); reflexivity). rewrite Eq. unfold ta,s5. rewrite !BigZ.spec_mul,!mult_IZR. field. lra. }
   set (X := Rabs (_+_)) in *. set (Y := IZR (2^(zz P+zz kc+zz (ep A' j)))) in *. rewrite <- D. replace (X*Rabs (be j)*(Y*IZR (2^(zz L-zz (ep A' j))))) with ((X*Y)*IZR (2^(zz L-zz (ep A' j)))*Rabs (be j)) by ring.
   assert (0<=X*Y) by (apply Rmult_le_pos; [apply Rabs_pos|apply Rlt_le,p2z; destruct (EA' j); lia]). apply Rmult_le_compat_l; auto. apply Rmult_le_pos; lra. }
 assert (X3: Rabs ((IZR (zz (d5 i F5))-s5 (fun k => cR i k*Ts k)*sg)*ga)*UU<=IZR (zz (BigZ.shiftl (dev6 (v_C V i) (d5 i F5*BigZ.shiftl 1 (P+kc+v_ls V)) Ms) (L-v_ls V)))*de).
 { rewrite (shl_ok _ _ (conj Ls0 LsL) _ eq_refl),(split_u _ (conj Ls0 LsL)),Rabs_mult. pose proof (dev6_ok (v_C V i) (zz (d5 i F5)) (zz (v_ls V)) (d5 i F5*BigZ.shiftl 1 (P+kc+v_ls V))%bigZ Ts Ms HTs Ls0) as D.
   rewrite BigZ.spec_mul,shl in D by (rewrite !BigZ.spec_add; lia). change (zz 1%bigZ) with 1%Z in D. rewrite Z.mul_1_l,!BigZ.spec_add in D. specialize (D eq_refl). unfold sg6. pose proof (p2z (zz L-zz (v_ls V)) ltac:(lia)) as p1.
   set (X := Rabs (_-_)) in *. set (Y := IZR (2^(zz P+zz kc+zz (v_ls V)))) in *. set (W := IZR (zz (dev6 _ _ _))) in *. replace (X*Rabs ga*(Y*IZR (2^(zz L-zz (v_ls V))))) with ((X*Y)*IZR (2^(zz L-zz (v_ls V)))*Rabs ga) by ring.
   assert (0<=X*Y) by (apply Rmult_le_pos; [apply Rabs_pos|apply Rlt_le,p2z; lia]). apply Rmult_le_compat; auto. apply Rmult_le_pos; lra. apply Rabs_pos. apply Rmult_le_compat_r; lra. }
 set (U1 := fun j => (IZR (zz (dx i j))-s5 (fun k => cR i k*T j k)*tb j)*al j) in *. set (U2 := fun j => (IZR (zz (dy i j))+s5 (fun k => cR i k*(IZR (zz (rg A' k j))/un))*tb' j)*be j) in *. set (U3 := (IZR (zz (d5 i F5))-s5 (fun k => cR i k*Ts k)*sg)*ga) in *.
 pose proof (Rabs_triang (s4 U1+s4 U2) U3) as t1. pose proof (Rabs_triang (s4 U1) (s4 U2)) as t2. pose proof (s4_abs U1) as t3. pose proof (s4_abs U2) as t4.
 assert (TT: Rabs (s4 U1+s4 U2+U3)<=s4 (fun k => Rabs (U1 k))+s4 (fun k => Rabs (U2 k))+Rabs U3) by lra. apply (Rmult_le_compat_r UU) in TT; [|lra]. eapply Rle_trans; [exact TT|]. unfold s4.
 pose proof (X1 K1). pose proof (X1 K2). pose proof (X1 K3). pose proof (X1 K4). pose proof (X2 K1). pose proof (X2 K2). pose proof (X2 K3). pose proof (X2 K4). fold (U1 K1) (U1 K2) (U1 K3) (U1 K4) (U2 K1) (U2 K2) (U2 K3) (U2 K4) in *. rewrite !Rmult_plus_distr_r. lra. Qed.
End C.
