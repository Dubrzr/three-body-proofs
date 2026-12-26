(* Justesse des modeles polynomiaux, suite : les operations du moteur. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool. From Bignums Require Import BigN BigZ. From Coquelicot Require Import Coquelicot.
Require Import Num Gen1 Gen2 Gen3 Gen4 ModCode ModRing. Import ListNotations. Open Scope R_scope.
Section Sem.
Variables (P w:BigZ.t)(L:nat). Hypotheses (HP:(0<=zz P)%Z)(Hw:(0<=zz w)%Z).
Variables a b : R. Hypotheses (Ha:Rabs a<=1)(Hb:Rabs b<=1).
Notation u1 := (Num.un P). Notation inm := (inm P w a b). Notation er2 := (er2 a b). Notation W2 := (W2 w). Notation om := (om w).
Let U0 : 0<u1 := u10 P HP. Let O1 : 1<=om := om1 w Hw.
Lemma m_mk x c e : Rabs (x*u1-er2 c)<=iz e -> inm x (mkm w c e). Proof. now apply mkm_ok. Qed.
Lemma m_ad x y m n : inm x m -> inm y n -> inm (x+y) (mad w m n).
Proof. intros [H _] [K _]. apply m_mk. rewrite add2_ok,BigZ.spec_add,plus_IZR. replace ((x+y)*u1-(er2 (pc m)+er2 (pc n))) with ((x*u1-er2 (pc m))+(y*u1-er2 (pc n))) by ring. eapply Rle_trans; [apply Rabs_triang|]. lra. Qed.
Lemma m_su x y m n : inm x m -> inm y n -> inm (x-y) (msu w m n).
Proof. intros [H _] [K _]. apply m_mk. rewrite add2_ok,(map2_ex a b _ (-1)) by (intro; rewrite BigZ.spec_opp,opp_IZR; ring). rewrite BigZ.spec_add,plus_IZR. replace ((x-y)*u1-(er2 (pc m)+-1*er2 (pc n))) with ((x*u1-er2 (pc m))-(y*u1-er2 (pc n))) by ring. unfold Rminus at 1. eapply Rle_trans; [apply Rabs_triang|]. rewrite Rabs_Ropp. lra. Qed.
Lemma m_fa c x m : inm x m -> inm (IZR c*x) (mfa w c m).
Proof. intros [H _]. unfold mfa. cbv zeta. apply m_mk. rewrite (map2_ex a b _ (IZR c)) by (intro; rewrite BigZ.spec_mul,BigZ.spec_of_Z,mult_IZR; ring). rewrite BigZ.spec_mul,BigZ.spec_abs,BigZ.spec_of_Z,mult_IZR,abs_IZR. replace (IZR c*x*u1-IZR c*er2 (pc m)) with (IZR c*(x*u1-er2 (pc m))) by ring. rewrite Rabs_mult. apply Rmult_le_compat_l; auto using Rabs_pos. Qed.
Lemma wL_ok : om^L = IZR (2^zz (wL w L)).
Proof. unfold wL,ModRing.om. rewrite BigZ.spec_mul,BigZ.spec_of_Z. rewrite pow_IZR,<- Z.pow_mul_r by lia. reflexivity. Qed.
Lemma wL0 : (0<=zz (wL w L))%Z. Proof. unfold wL. rewrite BigZ.spec_mul,BigZ.spec_of_Z. nia. Qed.
Lemma m_terme x y m n acc s E : inm x m -> inm y n -> forme L acc -> Rabs (s*(u1*u1)-er2 acc)<=iz E ->
  forme L (pm (pc m) (pc n) acc) /\ Rabs ((s+x*y)*(u1*u1)-er2 (pm (pc m) (pc n) acc))<=iz (E+(pn m*pe n+pe m*(pn n+pe n)+(BigZ.shiftr (pw m*pw n) (wL w L)+1)))%bigZ.
Proof. intros H K F S. pose proof (e0 P w a b x m H) as ex0. pose proof (e0 P w a b y n K) as ey0. destruct H as [H1 [H2 H3]]. destruct K as [K1 [K2 K3]].
 destruct (pm_ok w Hw a b Ha Hb (pc m) (pc n) L acc F) as [F' G]. split; auto.
 pose proof (W2p w Hw (pc m)) as Wm. pose proof (W2p w Hw (pc n)) as Wn. pose proof (sh2 (wL w L) (pw m*pw n)%bigZ wL0) as V. rewrite <- wL_ok in V. rewrite BigZ.spec_mul,mult_IZR in V.
 assert (V': W2 (pc m)*W2 (pc n)*/om^L<=iz (BigZ.shiftr (pw m*pw n) (wL w L)+1)%bigZ). { eapply Rle_trans; [|exact V]. rewrite (Rmult_comm (/om^L)). apply Rmult_le_compat_r. apply Rlt_le,omn; auto. apply Rmult_le_compat; auto. }
 set (T := (BigZ.shiftr (pw m*pw n) (wL w L)+1)%bigZ) in *. rewrite BigZ.spec_add,(BigZ.spec_add _ T),BigZ.spec_add,!BigZ.spec_mul,BigZ.spec_add,!plus_IZR,!mult_IZR,plus_IZR.
 set (p := er2 (pc m)) in *. set (q := er2 (pc n)) in *. set (r := er2 (pm (pc m) (pc n) acc)) in *. set (dx := x*u1-p) in *. set (dy := y*u1-q) in *.
 replace ((s+x*y)*(u1*u1)-r) with ((s*(u1*u1)-er2 acc)+((p*dy+dx*(q+dy))+(er2 acc+p*q-r))) by (unfold dx,dy; ring).
 eapply Rle_trans; [apply Rabs_triang|]. apply Rplus_le_compat; auto. eapply Rle_trans; [apply Rabs_triang|]. apply Rplus_le_compat; [|lra].
 eapply Rle_trans; [apply Rabs_triang|]. rewrite !Rabs_mult. apply Rplus_le_compat; apply Rmult_le_compat; try apply Rabs_pos; auto. eapply Rle_trans; [apply Rabs_triang|]. lra. Qed.
Lemma m_fin s acc E : Rabs (s*(u1*u1)-er2 acc)<=iz E -> inm s (finm P w acc E).
Proof. intro H. unfold finm. apply m_mk. change (map (map (fun c => BigZ.shiftr c P)) acc) with (mapc (fun c => BigZ.shiftr c P) acc). pose proof (map2_ap a b Ha Hb _ (/IZR (2^zz P)) acc (fun c => sh1 P c HP)) as K. fold (Num.un P) in K.
 rewrite BigZ.spec_add,plus_IZR. pose proof (sh2 P E HP) as V. fold (Num.un P) in V. set (r := er2 (mapc _ acc)) in *. assert (I0: 0</u1) by (apply Rinv_0_lt_compat; auto).
 assert (Q: Rabs (/u1*(s*(u1*u1)-er2 acc))<=iz (BigZ.shiftr E P+1)%bigZ). { rewrite Rabs_mult,(Rabs_right (/u1)) by lra. eapply Rle_trans; [|exact V]. apply Rmult_le_compat_l; auto. lra. }
 replace (s*u1-r) with (/u1*(s*(u1*u1)-er2 acc)+-(r-/u1*er2 acc)) by (field; lra). eapply Rle_trans; [apply Rabs_triang|]. rewrite Rabs_Ropp. lra. Qed.
Lemma m_dota A : forall B l l' s acc E, Forall2 inm l A -> Forall2 inm l' B -> forme L acc -> Rabs (s*(u1*u1)-er2 acc)<=iz E -> inm (s+sp l l') (dotm P w L A B acc E).
Proof. induction A as [|m A IH]; intros B l l' s acc E HA HB F H.
 - inversion HA; subst. cbn [sp dotm]. rewrite Rplus_0_r. now apply m_fin.
 - inversion HA as [|x ? l1 ? Hx Hl]; subst. destruct B as [|n B]. inversion HB; subst. cbn [sp dotm]. rewrite Rplus_0_r. now apply m_fin.
   inversion HB as [|y ? l2 ? Hy Hl']; subst. cbn [dotm sp]. rewrite <- Rplus_assoc. destruct (m_terme x y m n acc s E Hx Hy F H) as [F' K]. now apply IH. Qed.
Lemma m_dot l l' A B : Forall2 inm l A -> Forall2 inm l' B -> inm (sp l l') (mdot P w L A B).
Proof. intros H K. rewrite <- (Rplus_0_l (sp l l')). destruct (vide_ok a b L) as [F V]. unfold mdot. apply m_dota; auto. rewrite V. change (iz 0%bigZ) with 0. replace (0*(u1*u1)-0) with 0 by ring. rewrite Rabs_R0. lra. Qed.
Lemma m_mul x y m n : inm x m -> inm y n -> inm (x*y) (mmul P w L m n).
Proof. intros H K. replace (x*y) with (sp [x] [y]) by (cbn; ring). apply m_dot; auto. Qed.
Lemma m_no x m : inm x m -> Rabs x<=vu P (mno m).
Proof. intros H. pose proof (e0 P w a b x m H) as ex0. destruct H as [H1 [H2 _]]. unfold vu,mno. set (z := (pn m+pe m)%bigZ).
 assert (P0: 0<=iz (pn m)) by (eapply Rle_trans; [apply Rabs_pos|exact H2]). assert (E: IZR (nn (BigZ.to_N z)) = iz z). { f_equal. assert (Z0: (0<=zz z)%Z) by (unfold z; rewrite BigZ.spec_add; apply le_IZR in ex0,P0; lia). clearbody z. destruct z as [n|n]; cbn [BigZ.to_N]. reflexivity. change (zz (BigZ.Neg n)) with (-nn n)%Z in *. pose proof (nnp n). lia. }
 rewrite E. apply Rmult_le_reg_r with u1; auto. unfold Rdiv. rewrite Rmult_assoc,Rinv_l,Rmult_1_r by lra. unfold z. rewrite BigZ.spec_add,plus_IZR.
 replace (Rabs x*u1) with (Rabs (x*u1)) by (rewrite Rabs_mult,(Rabs_right u1) by lra; ring). replace (x*u1) with ((x*u1-er2 (pc m))+er2 (pc m)) by ring. eapply Rle_trans; [apply Rabs_triang|]. lra. Qed.
Lemma m_0 : inm 0 m0. Proof. unfold m0. split; [|split]; cbn [pc pe pn pw er2 ModRing.er2 ModRing.W2]. replace (0*u1-0) with 0 by ring. rewrite Rabs_R0. apply Rle_refl. rewrite Rabs_R0. apply Rle_refl. apply Rle_refl. Qed.
Section Pas.
Variables h1 b1 : BigZ.t. Hypotheses (Hh:(0<=zz h1)%Z)(Hb1:(0<=zz b1)%Z).
Lemma dv1 d c : (0<d)%Z -> Rabs (IZR (zz h1*c/d)-IZR (zz h1)/IZR d*IZR c)<=1.
Proof. intro D. pose proof (div_bas (zz h1*c) d D) as [B1 B2]. rewrite mult_IZR in B1,B2. replace (IZR (zz h1)/IZR d*IZR c) with (IZR (zz h1)*IZR c/IZR d) by (unfold Rdiv; ring). apply Rabs_le_between. lra. Qed.
Lemma m_nx n x m : inm x m -> inm (hh h1 b1*x/INR (S n)) (mnx w h1 b1 n m).
Proof. intros [H _]. unfold mnx. cbv zeta. set (d := BigZ.shiftl (BigZ.of_Z (Z.of_nat (S n))) b1). assert (Ed: zz d = (Z.of_nat (S n)*2^zz b1)%Z) by (unfold d; rewrite BigZ.spec_shiftl,BigZ.spec_of_Z,Z.shiftl_mul_pow2; auto).
 assert (D: (0<zz d)%Z) by (rewrite Ed; apply Z.mul_pos_pos; [lia|apply Z.pow_pos_nonneg; lia]). assert (D0: 0<iz d) by now apply IZR_lt. assert (Hh0: 0<=iz h1) by now apply IZR_le.
 assert (E: hh h1 b1*x/INR (S n) = iz h1/iz d*x). { unfold hh. rewrite Ed,mult_IZR,zS. assert (N1: INR (S n)<>0) by (apply not_0_INR; lia). assert (N2: IZR (2^zz b1)<>0) by (apply Rgt_not_eq,IZR_lt,Z.pow_pos_nonneg; lia). field. auto. }
 rewrite E. apply m_mk. pose proof (map2_ap a b Ha Hb (fun c => (h1*c/d)%bigZ) (iz h1/iz d) (pc m)) as K. specialize (K ltac:(intro c; cbv beta; rewrite BigZ.spec_div,BigZ.spec_mul; now apply dv1)). set (r := er2 (mapc _ (pc m))) in *.
 rewrite !BigZ.spec_add,BigZ.spec_div,BigZ.spec_mul,!plus_IZR. change (iz 1%bigZ) with 1. pose proof (dv1 (zz d) (zz (pe m)) D) as V. apply Rabs_le_between in V.
 replace (iz h1/iz d*x*u1-r) with (iz h1/iz d*(x*u1-er2 (pc m))+-(r-iz h1/iz d*er2 (pc m))) by ring. eapply Rle_trans; [apply Rabs_triang|]. rewrite Rabs_Ropp,Rabs_mult. assert (Q: 0<=iz h1/iz d) by (apply Rmult_le_pos; auto; apply Rlt_le,Rinv_0_lt_compat; auto). rewrite (Rabs_right _ (Rle_ge _ _ Q)).
 pose proof (Rmult_le_compat_l _ _ _ Q H). lra. Qed.
End Pas.
Section Val.
Variables sn sb : BigZ.t. Hypotheses (Hs:(0<=zz sn)%Z)(Hsb:(0<=zz sb)%Z).
Lemma sc1 c : Rabs (iz (BigZ.shiftr (c*sn) sb)-sg sn sb*iz c)<=1.
Proof. pose proof (sh1 sb (c*sn)%bigZ Hsb) as H. rewrite BigZ.spec_mul,mult_IZR in H. unfold sg. replace (iz sn/IZR (2^zz sb)*iz c) with (/IZR (2^zz sb)*(iz c*iz sn)) by (unfold Rdiv; ring). exact H. Qed.
Lemma sg0 : 0<=sg sn sb. Proof. unfold sg. apply Rmult_le_pos. now apply IZR_le. apply Rlt_le,Rinv_0_lt_compat,IZR_lt,Z.pow_pos_nonneg; lia. Qed.
Lemma m_hs x y m c : inm x m -> inm y c -> inm (x*sg sn sb+y) (mhs w sn sb m c).
Proof. intros [H _] [K _]. apply m_mk. rewrite add2_ok. pose proof (map2_ap a b Ha Hb _ (sg sn sb) (pc m) sc1) as J. set (r := er2 (mapc _ (pc m))) in *. rewrite !BigZ.spec_add,!plus_IZR. change (iz 1%bigZ) with 1. pose proof (sc1 (pe m)) as V. apply Rabs_le_between in V. pose proof sg0 as S0.
 replace ((x*sg sn sb+y)*u1-(r+er2 (pc c))) with ((sg sn sb*(x*u1-er2 (pc m))+-(r-sg sn sb*er2 (pc m)))+(y*u1-er2 (pc c))) by ring. eapply Rle_trans; [apply Rabs_triang|]. apply Rplus_le_compat; auto. eapply Rle_trans; [apply Rabs_triang|]. rewrite Rabs_Ropp,Rabs_mult,(Rabs_right _ (Rle_ge _ _ S0)). pose proof (Rmult_le_compat_l _ _ _ S0 H). lra. Qed.
Lemma m_ho l : forall A x y, Forall2 inm l A -> inm x y -> inm (horR sn sb l x) (mho w sn sb A y).
Proof. induction l as [|c l IH]; intros A x y H K; inversion H; subst; cbn [horR mho]; auto. apply IH; auto. now apply m_hs. Qed.
Lemma m_val f n l t y : Forall2 inm (map f (seq 0 (S n))) l -> Rabs (y-sum_f_R0 (fun k => f k*sg sn sb^k) n)<=vu P t -> inm y (mval w sn sb (rev l) t).
Proof. intros H K. unfold mval. cbv zeta. apply F2_rev in H. pose proof (m_ho _ _ 0 m0 H m_0) as Q. rewrite horR_som in Q. destruct Q as [Q [Q2 Q3]]. set (r := mho w sn sb (rev l) m0) in *. set (v := sum_f_R0 (fun k => f k*sg sn sb^k) n) in *. split; [|split; auto]. cbn [pc pe]. rewrite BigZ.spec_add,plus_IZR. change (iz (BigZ.Pos t)) with (IZR (nn t)).
 replace (y*u1-er2 (pc r)) with ((v*u1-er2 (pc r))+(y-v)*u1) by ring. eapply Rle_trans; [apply Rabs_triang|]. apply Rplus_le_compat; auto. rewrite Rabs_mult,(Rabs_right u1) by lra. unfold vu in K. apply Rmult_le_compat_r with (r := u1) in K; [|lra]. unfold Rdiv in K. rewrite Rmult_assoc,Rinv_l,Rmult_1_r in K by lra. exact K. Qed.
End Val.
End Sem.
