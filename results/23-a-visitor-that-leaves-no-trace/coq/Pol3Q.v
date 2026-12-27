(* Justesse des operations du moteur de calcul sur les modeles a trois parametres. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool. From Bignums Require Import BigN BigZ. From Coquelicot Require Import Coquelicot.
Require Import Num Gen1 Gen2 Gen3 Gen4 ModCode ModRing Pol3 Pol3P. Import ListNotations. Open Scope R_scope.
Lemma so_inj (A:Type) (x y:A) : Some x = Some y -> x = y. Proof. intro H. now injection H. Qed.
Section Sem.
Variables (P:BigZ.t)(L:nat). Hypothesis HP:(0<=zz P)%Z.
Variables a b c : R. Hypotheses (Ha:Rabs a<=1)(Hb:Rabs b<=1)(Hc:Rabs c<=1).
Notation u1 := (Num.un P). Notation er3 := (er3 a b c).
Let U0 : 0<u1 := u10 P HP.
Definition in3 (x:R) (m:m3) := Rabs (x*u1-er3 (c3 m))<=iz (e3 m) /\ n3 m = N3 (c3 m).
Lemma m_mk x l e : Rabs (x*u1-er3 l)<=iz e -> in3 x (mk3 l e). Proof. intro H. split; [exact H|reflexivity]. Qed.
Lemma ee x m : in3 x m -> 0<=iz (e3 m). Proof. intros [H _]. eapply Rle_trans; [apply Rabs_pos|exact H]. Qed.
Lemma en x m : in3 x m -> Rabs (er3 (c3 m))<=iz (tot (n3 m)). Proof. intros [_ H]. rewrite H. now apply b3. Qed.
Lemma m_ad x y m n : in3 x m -> in3 y n -> in3 (x+y) (ad3 m n).
Proof. intros [H _] [K _]. apply m_mk. rewrite add3_ok,iza. replace ((x+y)*u1-(er3 (c3 m)+er3 (c3 n))) with ((x*u1-er3 (c3 m))+(y*u1-er3 (c3 n))) by ring. eapply Rle_trans; [apply Rabs_triang|]. lra. Qed.
Lemma m_su x y m n : in3 x m -> in3 y n -> in3 (x-y) (su3 m n).
Proof. intros [H _] [K _]. apply m_mk. rewrite add3_ok,(map3_ex a b c _ (-1)) by (intro; rewrite BigZ.spec_opp,opp_IZR; ring). rewrite iza. replace ((x-y)*u1-(er3 (c3 m)+-1*er3 (c3 n))) with ((x*u1-er3 (c3 m))-(y*u1-er3 (c3 n))) by ring. unfold Rminus at 1. eapply Rle_trans; [apply Rabs_triang|]. rewrite Rabs_Ropp. lra. Qed.
Lemma m_fa k x m : in3 x m -> in3 (IZR k*x) (fa3 k m).
Proof. intros [H _]. unfold fa3. cbv zeta. apply m_mk. rewrite (map3_ex a b c _ (IZR k)) by (intro; rewrite BigZ.spec_mul,BigZ.spec_of_Z,mult_IZR; ring). rewrite izm,iabs,BigZ.spec_of_Z. replace (IZR k*x*u1-IZR k*er3 (c3 m)) with (IZR k*(x*u1-er3 (c3 m))) by ring. rewrite Rabs_mult. apply Rmult_le_compat_l; auto using Rabs_pos. Qed.
Lemma m_terme x y m n acc s E : in3 x m -> in3 y n -> forme3 L acc -> Rabs (s*(u1*u1)-er3 acc)<=iz E ->
  forme3 L (qm (c3 m) (c3 n) acc) /\ Rabs ((s+x*y)*(u1*u1)-er3 (qm (c3 m) (c3 n) acc))<=iz (E+(tot (n3 m)*e3 n+e3 m*(tot (n3 n)+e3 n)+perdu L (n3 m) (n3 n)))%bigZ.
Proof. intros H K F S. pose proof (ee x m H) as ex0. pose proof (ee y n K) as ey0. pose proof (en x m H) as H2. pose proof (en y n K) as K2. destruct H as [H1 H3]. destruct K as [K1 K3].
 destruct (qm3 a b c Ha Hb Hc (c3 m) (c3 n) L acc F) as [F' G]. split; auto. rewrite <- H3,<- K3 in G. rewrite !iza,!izm,!iza.
 set (p := er3 (c3 m)) in *. set (q := er3 (c3 n)) in *. set (r := er3 (qm (c3 m) (c3 n) acc)) in *. set (dx := x*u1-p) in *. set (dy := y*u1-q) in *.
 replace ((s+x*y)*(u1*u1)-r) with ((s*(u1*u1)-er3 acc)+((p*dy+dx*(q+dy))+(er3 acc+p*q-r))) by (unfold dx,dy; ring).
 eapply Rle_trans; [apply Rabs_triang|]. apply Rplus_le_compat; auto. eapply Rle_trans; [apply Rabs_triang|]. apply Rplus_le_compat; [|exact G].
 eapply Rle_trans; [apply Rabs_triang|]. rewrite !Rabs_mult. apply Rplus_le_compat; apply Rmult_le_compat; try apply Rabs_pos; auto. eapply Rle_trans; [apply Rabs_triang|]. lra. Qed.
Lemma m_fin s acc E : Rabs (s*(u1*u1)-er3 acc)<=iz E -> in3 s (fin3 P acc E).
Proof. intro H. unfold fin3. apply m_mk. pose proof (map3_ap a b c Ha Hb Hc _ (/IZR (2^zz P)) acc (fun c => sh1 P c HP)) as K. fold (Num.un P) in K.
 rewrite iza. pose proof (sh2 P E HP) as V. fold (Num.un P) in V. set (r := er3 (map3 _ acc)) in *. assert (I0: 0</u1) by (apply Rinv_0_lt_compat; auto).
 assert (Q: Rabs (/u1*(s*(u1*u1)-er3 acc))<=iz (BigZ.shiftr E P+1)%bigZ). { rewrite Rabs_mult,(Rabs_right (/u1)) by lra. eapply Rle_trans; [|exact V]. apply Rmult_le_compat_l; auto. lra. }
 replace (s*u1-r) with (/u1*(s*(u1*u1)-er3 acc)+-(r-/u1*er3 acc)) by (field; lra). eapply Rle_trans; [apply Rabs_triang|]. rewrite Rabs_Ropp. lra. Qed.
Lemma m_dota A : forall B l l' s acc E, Forall2 in3 l A -> Forall2 in3 l' B -> forme3 L acc -> Rabs (s*(u1*u1)-er3 acc)<=iz E -> in3 (s+sp l l') (dot3 P L A B acc E).
Proof. induction A as [|m A IH]; intros B l l' s acc E HA HB F H.
 - inversion HA; subst. cbn [sp dot3]. rewrite Rplus_0_r. now apply m_fin.
 - inversion HA as [|x ? l1 ? Hx Hl]; subst. destruct B as [|n B]. inversion HB; subst. cbn [sp dot3]. rewrite Rplus_0_r. now apply m_fin.
   inversion HB as [|y ? l2 ? Hy Hl']; subst. cbn [dot3 sp]. rewrite <- Rplus_assoc. destruct (m_terme x y m n acc s E Hx Hy F H) as [F' K]. now apply IH. Qed.
Lemma m_dot l l' A B : Forall2 in3 l A -> Forall2 in3 l' B -> in3 (sp l l') (tdot3 P L A B).
Proof. intros H K. rewrite <- (Rplus_0_l (sp l l')). destruct (vide3_ok a b c L) as [F V]. unfold tdot3. apply m_dota; auto. rewrite V. change (iz 0%bigZ) with 0. replace (0*(u1*u1)-0) with 0 by ring. rewrite Rabs_R0. lra. Qed.
Lemma m_mul x y m n : in3 x m -> in3 y n -> in3 (x*y) (mul3 P L m n).
Proof. intros H K. replace (x*y) with (sp [x] [y]) by (cbn; ring). apply m_dot; auto. Qed.
Lemma mag3 x m : in3 x m -> Rabs (x*u1)<=iz (tot (n3 m)+e3 m)%bigZ.
Proof. intros H. pose proof (en x m H) as H2. destruct H as [H1 _]. rewrite iza. replace (x*u1) with ((x*u1-er3 (c3 m))+er3 (c3 m)) by ring. eapply Rle_trans; [apply Rabs_triang|]. lra. Qed.
Lemma m_no x m : in3 x m -> Rabs x<=vu P (no3 m).
Proof. intros H. pose proof (mag3 x m H) as M. unfold vu,no3. set (z := (tot (n3 m)+e3 m)%bigZ) in *.
 assert (E: IZR (nn (BigZ.to_N z)) = iz z). { f_equal. assert (Z0: (0<=zz z)%Z) by (apply le_IZR; eapply Rle_trans; [apply Rabs_pos|exact M]). clearbody z. destruct z as [n|n]; cbn [BigZ.to_N]. reflexivity. change (zz (BigZ.Neg n)) with (-nn n)%Z in *. pose proof (nnp n). lia. }
 rewrite E. apply Rmult_le_reg_r with u1; auto. unfold Rdiv. rewrite Rmult_assoc,Rinv_l,Rmult_1_r by lra. rewrite Rabs_mult,(Rabs_right u1) in M by lra. exact M. Qed.
Lemma m_0 : in3 0 z3. Proof. unfold z3. split; cbn [c3 e3 n3 Pol3P.er3]. replace (0*u1-0) with 0 by ring. rewrite Rabs_R0. apply Rle_refl. reflexivity. Qed.
Section Pas.
Variables h1 b1 : BigZ.t. Hypotheses (Hh:(0<=zz h1)%Z)(Hb1:(0<=zz b1)%Z).
Lemma dv1 d x : (0<d)%Z -> Rabs (IZR (zz h1*x/d)-IZR (zz h1)/IZR d*IZR x)<=1.
Proof. intro D. pose proof (div_bas (zz h1*x) d D) as [B1 B2]. rewrite mult_IZR in B1,B2. replace (IZR (zz h1)/IZR d*IZR x) with (IZR (zz h1)*IZR x/IZR d) by (unfold Rdiv; ring). apply Rabs_le_between. lra. Qed.
Lemma m_nx n x m : in3 x m -> in3 (hh h1 b1*x/INR (S n)) (nx3 h1 b1 n m).
Proof. intros [H _]. unfold nx3. cbv zeta. set (d := BigZ.shiftl (BigZ.of_Z (Z.of_nat (S n))) b1). assert (Ed: zz d = (Z.of_nat (S n)*2^zz b1)%Z) by (unfold d; rewrite BigZ.spec_shiftl,BigZ.spec_of_Z,Z.shiftl_mul_pow2; auto).
 assert (D: (0<zz d)%Z) by (rewrite Ed; apply Z.mul_pos_pos; [lia|apply Z.pow_pos_nonneg; lia]). assert (D0: 0<iz d) by now apply IZR_lt. assert (Hh0: 0<=iz h1) by now apply IZR_le.
 assert (E: hh h1 b1*x/INR (S n) = iz h1/iz d*x). { unfold hh. rewrite Ed,mult_IZR,zS. assert (N1: INR (S n)<>0) by (apply not_0_INR; lia). assert (N2: IZR (2^zz b1)<>0) by (apply Rgt_not_eq,IZR_lt,Z.pow_pos_nonneg; lia). field. auto. }
 rewrite E. apply m_mk. pose proof (map3_ap a b c Ha Hb Hc (fun c => (h1*c/d)%bigZ) (iz h1/iz d) (c3 m)) as K. specialize (K ltac:(intro x0; cbv beta; rewrite BigZ.spec_div,BigZ.spec_mul; now apply dv1)). set (r := er3 (map3 _ (c3 m))) in *.
 rewrite !iza,BigZ.spec_div,BigZ.spec_mul. change (iz 1%bigZ) with 1. pose proof (dv1 (zz d) (zz (e3 m)) D) as V. apply Rabs_le_between in V.
 replace (iz h1/iz d*x*u1-r) with (iz h1/iz d*(x*u1-er3 (c3 m))+-(r-iz h1/iz d*er3 (c3 m))) by ring. eapply Rle_trans; [apply Rabs_triang|]. rewrite Rabs_Ropp,Rabs_mult. assert (Q: 0<=iz h1/iz d) by (apply Rmult_le_pos; auto; apply Rlt_le,Rinv_0_lt_compat; auto). rewrite (Rabs_right _ (Rle_ge _ _ Q)).
 pose proof (Rmult_le_compat_l _ _ _ Q H). lra. Qed.
End Pas.
Section Val.
Variables sn sb : BigZ.t. Hypotheses (Hs:(0<=zz sn)%Z)(Hsb:(0<=zz sb)%Z).
Lemma sc1 x : Rabs (iz (BigZ.shiftr (x*sn) sb)-sg sn sb*iz x)<=1.
Proof. pose proof (sh1 sb (x*sn)%bigZ Hsb) as H. rewrite izm in H. unfold sg. replace (iz sn/IZR (2^zz sb)*iz x) with (/IZR (2^zz sb)*(iz x*iz sn)) by (unfold Rdiv; ring). exact H. Qed.
Lemma sg0 : 0<=sg sn sb. Proof. unfold sg. apply Rmult_le_pos. now apply IZR_le. apply Rlt_le,Rinv_0_lt_compat,IZR_lt,Z.pow_pos_nonneg; lia. Qed.
Lemma m_hs x y m n : in3 x m -> in3 y n -> in3 (x*sg sn sb+y) (hs3 sn sb m n).
Proof. intros [H _] [K _]. apply m_mk. rewrite add3_ok. pose proof (map3_ap a b c Ha Hb Hc _ (sg sn sb) (c3 m) sc1) as J. set (r := er3 (map3 _ (c3 m))) in *. rewrite !iza. change (iz 1%bigZ) with 1. pose proof (sc1 (e3 m)) as V. apply Rabs_le_between in V. pose proof sg0 as S0.
 replace ((x*sg sn sb+y)*u1-(r+er3 (c3 n))) with ((sg sn sb*(x*u1-er3 (c3 m))+-(r-sg sn sb*er3 (c3 m)))+(y*u1-er3 (c3 n))) by ring. eapply Rle_trans; [apply Rabs_triang|]. apply Rplus_le_compat; auto. eapply Rle_trans; [apply Rabs_triang|]. rewrite Rabs_Ropp,Rabs_mult,(Rabs_right _ (Rle_ge _ _ S0)). pose proof (Rmult_le_compat_l _ _ _ S0 H). lra. Qed.
Lemma m_ho l : forall A x y, Forall2 in3 l A -> in3 x y -> in3 (horR sn sb l x) (ho3 sn sb A y).
Proof. induction l as [|d l IH]; intros A x y H K; inversion H; subst; cbn [horR ho3]; auto. apply IH; auto. now apply m_hs. Qed.
Lemma m_val f n l t y : Forall2 in3 (map f (seq 0 (S n))) l -> Rabs (y-sum_f_R0 (fun k => f k*sg sn sb^k) n)<=vu P t -> in3 y (val3 sn sb (rev l) t).
Proof. intros H K. unfold val3. cbv zeta. apply F2_rev in H. pose proof (m_ho _ _ 0 z3 H m_0) as Q. rewrite horR_som in Q. destruct Q as [Q Q2]. set (r := ho3 sn sb (rev l) z3) in *. set (v := sum_f_R0 (fun k => f k*sg sn sb^k) n) in *. split; [|exact Q2]. cbn [c3 e3]. rewrite iza. change (iz (BigZ.Pos t)) with (IZR (nn t)).
 replace (y*u1-er3 (c3 r)) with ((v*u1-er3 (c3 r))+(y-v)*u1) by ring. eapply Rle_trans; [apply Rabs_triang|]. apply Rplus_le_compat; auto. rewrite Rabs_mult,(Rabs_right u1) by lra. unfold vu in K. apply Rmult_le_compat_r with (r := u1) in K; [|lra]. unfold Rdiv in K. rewrite Rmult_assoc,Rinv_l,Rmult_1_r in K by lra. exact K. Qed.
End Val.
(* constantes, copies, inverse de la racine carree *)
Lemma m_cst d : in3 (iz d/u1) (cst3 d). Proof. apply m_mk. cbn [Pol3P.er3 ModRing.er2 ModRing.er1]. replace (iz d/u1*u1-(iz d+b*0+a*0+c*0)) with 0 by (field; lra). rewrite Rabs_R0. apply Rle_refl. Qed.
Lemma Un_v : iz (Un3 P) = u1. Proof. unfold Un3. rewrite BigZ.spec_shiftl,Z.shiftl_mul_pow2 by exact HP. change (zz 1%bigZ) with 1%Z. rewrite Z.mul_1_l. reflexivity. Qed.
Lemma m_un : in3 1 (cst3 (Un3 P)). Proof. pose proof (m_cst (Un3 P)) as H. rewrite Un_v in H. replace (u1/u1) with 1 in H by (field; lra). exact H. Qed.
Definition propre (m:m3) := e3 m = 0%bigZ /\ n3 m = N3 (c3 m).
Lemma propre_in m : propre m -> in3 (er3 (c3 m)/u1) m. Proof. intros [E H]. split; auto. rewrite E. replace (er3 (c3 m)/u1*u1-er3 (c3 m)) with 0 by (field; lra). rewrite Rabs_R0. apply Rle_refl. Qed.
Lemma propre_newt n q : propre (newt3 P L n q). Proof. unfold newt3. cbv zeta. split; reflexivity. Qed.
Lemma propre_iter it n d : propre (Nat.iter it (newt3 P L n) (cst3 d)). Proof. destruct it as [|it]. split; reflexivity. apply propre_newt. Qed.
Lemma alg0 (x y z:R) : 2*x-(y+(0+z)) = 2*x-y+-z. Proof. ring. Qed.
Lemma bas1 l : 2*iz (nth 0 l 0%bigZ)-iz (tot (N1 l))<=ModRing.er1 b l.
Proof. destruct l as [|d l]; cbn [nth ModRing.er1]. change (iz 0%bigZ) with 0. change (iz (tot (N1 []))) with 0. lra. change (N1 (d::l)) with (BigZ.abs d::N1 l). rewrite tot_c,iabs. pose proof (mb b _ _ Hb (b1 b Hb l)) as M. apply Rabs_le_between in M. pose proof (Rle_abs (iz d)). lra. Qed.
Lemma bas2 l : 2*iz (nth 0 (nth 0 l []) 0%bigZ)-iz (tot (N2 l))<=ModRing.er2 a b l.
Proof. destruct l as [|r l]; cbn [nth ModRing.er2 N2]. change (iz 0%bigZ) with 0. change (iz (tot [])) with 0. lra. rewrite tot_a,tot_c,iz0. pose proof (mb a _ _ Ha (b2 a b Ha Hb l)) as M. apply Rabs_le_between in M. pose proof (bas1 r). lra. Qed.
Lemma bas m : n3 m = N3 (c3 m) -> 2*iz (c0_ m)-iz (tot (n3 m))<=er3 (c3 m).
Proof. intros ->. unfold c0_. destruct (c3 m) as [|r l]; cbn [nth Pol3P.er3 N3]. change (iz 0%bigZ) with 0. change (iz (tot [])) with 0. lra. rewrite tot_a,tot_c,iz0. pose proof (mb c _ _ Hc (b3 a b c Ha Hb Hc l)) as M. apply Rabs_le_between in M. pose proof (bas2 r) as H. eapply Rle_trans; [|apply Rplus_le_compat; [exact H|exact (proj1 M)]]. right. apply alg0. Qed.
Lemma rac_inv y q : 0<y -> 0<q -> Rabs (1-q*q*y)<=1/2 -> Rabs (/sqrt y-q)<=q*Rabs (1-q*q*y).
Proof. intros Y0 Q0 H. set (d := 1-q*q*y) in *. pose proof (sqrt_lt_R0 y Y0) as S0. pose proof (sqrt_sqrt y (Rlt_le _ _ Y0)) as SS. set (s := sqrt y) in *. assert (T0: 0</s) by now apply Rinv_0_lt_compat. set (t := /s) in *. assert (T2: t*t*y = 1). { unfold t. rewrite <- SS. field. lra. }
 assert (E: q*q = t*t*(1-d)). { apply Rmult_eq_reg_r with y; [|lra]. replace (t*t*(1-d)*y) with ((t*t*y)*(1-d)) by ring. rewrite T2. unfold d. ring. } assert (D: -(1/2)<=d<=1/2) by (apply Rabs_le_between; auto).
 assert (Q1: t/2<=q) by (apply Rnot_lt_le; intro N; assert (q*q<t/2*(t/2)) by nra; nra). assert (F: (t-q)*(t+q) = t*t*d) by (replace ((t-q)*(t+q)) with (t*t-q*q) by ring; rewrite E; ring).
 apply Rmult_le_reg_r with (t+q). lra. replace (Rabs (t-q)*(t+q)) with (Rabs ((t-q)*(t+q))) by (rewrite Rabs_mult,(Rabs_right (t+q)) by lra; ring). rewrite F,Rabs_mult,(Rabs_right (t*t)) by nra. pose proof (Rabs_pos d). assert (t*t<=q*(t+q)) by nra. replace (q*Rabs d*(t+q)) with (q*(t+q)*Rabs d) by ring. now apply Rmult_le_compat_r. Qed.
Lemma rac_inv2 y q : 0<y -> 0<q -> Rabs (1-q*q*y)<=1/2 -> Rabs (/sqrt y-q)<=q*(Rabs (1-q*q*y)/2+Rabs (1-q*q*y)*Rabs (1-q*q*y)).
Proof. intros Y0 Q0 H. set (d := 1-q*q*y) in *. pose proof (sqrt_lt_R0 y Y0) as S0. pose proof (sqrt_sqrt y (Rlt_le _ _ Y0)) as SS. set (s := sqrt y) in *. assert (T0: 0</s) by now apply Rinv_0_lt_compat. set (t := /s) in *. assert (T2: t*t*y = 1). { unfold t. rewrite <- SS. field. lra. }
 assert (E: q*q = t*t*(1-d)). { apply Rmult_eq_reg_r with y; [|lra]. replace (t*t*(1-d)*y) with ((t*t*y)*(1-d)) by ring. rewrite T2. unfold d. ring. } assert (D: -(1/2)<=d<=1/2) by (apply Rabs_le_between; auto).
 assert (F: (t-q)*(t+q) = t*t*d) by (replace ((t-q)*(t+q)) with (t*t-q*q) by ring; rewrite E; ring). apply Rmult_le_reg_r with (t+q). lra. replace (Rabs (t-q)*(t+q)) with (Rabs ((t-q)*(t+q))) by (rewrite Rabs_mult,(Rabs_right (t+q)) by lra; ring). rewrite F,Rabs_mult,(Rabs_right (t*t)) by nra.
 assert (G: t*t<=q*(t+q)*(1/2+Rabs d)). { assert (tt: 0<t*t) by now apply Rmult_lt_0_compat. unfold Rabs. destruct (Rcase_abs d) as [N|N].
   - assert (Qt: t<=q) by (apply Rnot_lt_le; intro L0; assert (q*q<t*t) by nra; nra). assert (2*(t*t)<=q*(t+q)) by nra. nra.
   - assert (Qt: t*(1-d)<=q). { apply Rnot_lt_le. intro L0. assert (q*q<(t*(1-d))*(t*(1-d))) by (apply Rmult_le_0_lt_compat; lra). assert ((1-d)*(1-d)<=1-d) by nra. nra. }
     assert (A: 2*(1-d)*(t*t)<=q*(t+q)) by nra. assert (B: 1<=2*(1-d)*(1/2+d)) by nra. apply Rle_trans with (2*(1-d)*(t*t)*(1/2+d)). nra. apply Rmult_le_compat_r; lra. }
 pose proof (Rabs_pos d). replace (q*(Rabs d/2+Rabs d*Rabs d)*(t+q)) with (q*(t+q)*(1/2+Rabs d)*Rabs d) by field. now apply Rmult_le_compat_r. Qed.
Theorem m_isq it n y q : in3 y n -> 0<y -> isq3 P L it n = Some q -> in3 (/sqrt y) q.
Proof. intros H Y0. unfold isq3. cbv zeta. destruct (BigZ.ltb 0 (c0_ n))%bigZ; [|discriminate]. match goal with |- context[Nat.iter it ?f ?z] => set (Q := Nat.iter it f z) end. set (E := (tot (n3 (su3 (cst3 (Un3 P)) (mul3 P L (mul3 P L Q Q) n)))+e3 (su3 (cst3 (Un3 P)) (mul3 P L (mul3 P L Q Q) n)))%bigZ).
 destruct (BigZ.leb (2*E) (Un3 P) && BigZ.ltb 0 (2*c0_ Q-tot (n3 Q)))%bigZ eqn:C; [|discriminate]. intro Z. apply so_inj in Z. rewrite <- Z. clear Z q. apply andb_true_iff in C as [C1 C2].
 rewrite BigZ.spec_leb in C1. apply Z.leb_le,IZR_le in C1. rewrite BigZ.spec_ltb in C2. apply Z.ltb_lt,IZR_lt in C2. assert (Pq: propre Q) by apply propre_iter. set (x := er3 (c3 Q)/u1). pose proof (propre_in Q Pq) as Hx. fold x in Hx.
 pose proof (m_su _ _ _ _ m_un (m_mul _ _ _ _ (m_mul _ _ _ _ Hx Hx) H)) as Rr. pose proof (mag3 _ _ Rr) as B. fold E in B. rewrite Un_v,izm in C1. change (iz 2%bigZ) with 2 in C1. rewrite BigZ.spec_sub,minus_IZR,izm in C2. change (iz 2%bigZ) with 2 in C2. change (IZR 0) with 0 in C2.
 destruct Pq as [Q1 Q2]. pose proof (bas Q Q2) as B0. assert (X0: 0<x). { unfold x. apply Rmult_lt_0_compat. change (iz 0%bigZ) with 0 in C2. lra. now apply Rinv_0_lt_compat. }
 rewrite Rabs_mult,(Rabs_right u1) in B by lra. assert (D: Rabs (1-x*x*y)<=1/2) by (apply Rmult_le_reg_r with u1; auto; lra). pose proof (rac_inv2 y x Y0 X0 D) as K. split; [|exact Q2]. cbn [c3 e3].
 replace (/sqrt y*u1-er3 (c3 Q)) with ((/sqrt y-x)*u1) by (unfold x; assert (sqrt y<>0) by (apply Rgt_not_eq,sqrt_lt_R0; auto); field; split; lra). rewrite Rabs_mult,(Rabs_right u1) by lra.
 assert (HP1: (0<=zz (P+1)%bigZ)%Z) by (rewrite BigZ.spec_add; change (zz 1%bigZ) with 1%Z; lia). assert (U2: IZR (2^zz (P+1)%bigZ) = 2*u1). { rewrite BigZ.spec_add. change (zz 1%bigZ) with 1%Z. rewrite Z.pow_add_r by lia. rewrite mult_IZR. unfold Num.un. change (IZR (2^1)) with 2. ring. }
 pose proof (sh2 (P+1)%bigZ (tot (n3 Q)*(E+(BigZ.shiftr (2*E*E) P+1)))%bigZ HP1) as V. rewrite U2,izm,iza in V. pose proof (sh2 P (2*E*E)%bigZ HP) as V2. fold (Num.un P) in V2. rewrite !izm in V2. change (iz 2%bigZ) with 2 in V2.
 set (F := iz (BigZ.shiftr (2*E*E) P+1)%bigZ) in *. set (r := Rabs (1-x*x*y)) in *. assert (r0: 0<=r) by apply Rabs_pos. eapply Rle_trans; [|exact V]. apply Rle_trans with (x*(r/2+r*r)*u1). apply Rmult_le_compat_r; lra.
 replace (x*(r/2+r*r)*u1) with (/(2*u1)*((x*u1)*(r*u1+/u1*(2*(r*u1)*(r*u1))))) by (field; lra). apply Rmult_le_compat_l. apply Rlt_le,Rinv_0_lt_compat; lra. assert (ru: 0<=r*u1) by (apply Rmult_le_pos; lra). assert (I1: 0</u1) by (now apply Rinv_0_lt_compat). apply Rmult_le_compat. apply Rmult_le_pos; lra. apply Rplus_le_le_0_compat; auto. apply Rmult_le_pos. lra. apply Rmult_le_pos; lra.
 replace (x*u1) with (er3 (c3 Q)) by (unfold x; field; lra). rewrite Q2. eapply Rle_trans; [apply Rle_abs|now apply b3]. apply Rplus_le_compat; auto. eapply Rle_trans; [|exact V2]. apply Rmult_le_compat_l. lra. apply Rmult_le_compat; try lra. Qed.
End Sem.
