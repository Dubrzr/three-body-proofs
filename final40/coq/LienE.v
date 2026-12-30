(* Les deux sortes de maillons : d'un voisin du triangle equilateral a un autre, quatre fois plus petit (E) ; du dernier alignement au premier voisin du triangle equilateral (A). *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool FunctionalExtensionality. From Bignums Require Import BigZ. From Coquelicot Require Import Coquelicot.
Require Import Num Suite Flot Code Jets Pente DJets Majo Arc Valeur Passes Etat Point Bouts BoutsOk FinOk Code6 Depart6 Vol6 Fam6 Lien6 Contr6 Appli6 Norm6 Forme6 Unic6 Vols6 DepE ArrE TrajE ContrE NormE.
Import ListNotations. Open Scope R_scope.
Section Ok.
Variables P Sc : BigZ.t. Hypotheses (HS:(zz Sc = zz P-24)%Z)(HP:(40<=zz P)%Z).
Notation inb := (inb P Sc). Notation dans := (dans P Sc). Notation un := (un P).
Variable cz:pa->pa->BigZ.t. Hypothesis Hcz : forall p q, IZR (zz (cz p q)) = cr 1 p q.
Variables iM iD : nat.
Variables (N0:nat) (n10 m90 d60:BigZ.t). Hypotheses (Hn0:zz n10 = (3*Z.of_nat (S N0))%Z)(H90:zz m90 = (9^Z.of_nat (S N0))%Z)(H60:zz d60 = (6*Z.of_nat (S N0))%Z).
Variables (N:nat) (n1 m9 d6:BigZ.t). Hypotheses (Hn:zz n1 = (3*Z.of_nat (S N))%Z)(H9:zz m9 = (9^Z.of_nat (S N))%Z)(H6:zz d6 = (6*Z.of_nat (S N))%Z).
Variables q1 q2 : BigZ.t. Hypotheses (Q1:(0<=zz q1)%Z)(Q2:(0<=zz q2)%Z).
Variable hB:bo. Hypothesis HhB : inb hs hB.
Definition sBv (V:vol6) := mk Sc (v_s V) (BigZ.shiftl 1 (P-v_ls V)).
Lemma sBv_ok V t : (0<=zz (v_ls V)<=zz P)%Z -> Rabs t<=1 -> inb (s0R P V+t*sg6 V) (sBv V).
Proof. intros k4 Ht. pose proof (un0 P HP) as U. unfold sBv. apply mk_ok; auto. rewrite shl; rewrite BigZ.spec_sub; [|lia]. change (zz 1%bigZ) with 1%Z. rewrite Z.mul_1_l. unfold s0R,sg6.
 assert (Q: 0<IZR (2^zz (v_ls V))) by (apply IZR_lt,Z.pow_pos_nonneg; lia). assert (EU: un = IZR (2^(zz P-zz (v_ls V)))*IZR (2^zz (v_ls V))). { unfold Num.un. rewrite <- mult_IZR,<- Z.pow_add_r by lia. do 2 f_equal. lia. }
 replace ((IZR (zz (v_s V))/un+t*/IZR (2^zz (v_ls V)))*un-IZR (zz (v_s V))) with (t*(un*/IZR (2^zz (v_ls V)))) by (field; lra). rewrite EU at 1. replace (IZR (2^(zz P-zz (v_ls V)))*IZR (2^zz (v_ls V))*/IZR (2^zz (v_ls V))) with (IZR (2^(zz P-zz (v_ls V)))) by (field; lra).
 assert (0<=IZR (2^(zz P-zz (v_ls V)))) by (apply IZR_le,Z.pow_nonneg; lia). rewrite Rabs_mult,(Rabs_right (IZR _)) by lra. rewrite <- (Rmult_1_l (IZR (2^(zz P-zz (v_ls V))))) at 2. now apply Rmult_le_compat_r. Qed.
Definition bout (b3:bool) (es:i4->BigZ.t) (A':pos) (V:vol6) (c:eb) (D:i4->eb) : option ((i5->bo)*(i4->i5->bo)*(i5->bo)) :=
 match finc P Sc cz iM N0 m90 d60 (v_hf V) (ex Sc (v_s V)) c,fin4E P Sc cz iM iD N m9 d6 q1 q2 hB b3 (v_hf V) (sBv V) (boite Sc es c D) D with
 | Some y0,Some (M,Ms) => let r := arrEB q1 q2 P Sc hB b3 y0 in Some (tabF (fun i => match i with F1 => moins Sc (r F1) (ex Sc (ce A' K1)) | F2 => moins Sc (r F2) (ex Sc (ce A' K2)) | F3 => moins Sc (r F3) (ex Sc (ce A' K3)) | F4 => moins Sc (r F4) (ex Sc (ce A' K4)) | F5 => r F5 end),M,Ms)
 | _,_ => None end.
Definition hfV (V:vol6) := hr (fst (v_hf V)) (snd (v_hf V)).
Lemma bout_ok b3 es A' V c D r0 M Ms : bout b3 es A' V c D = Some (r0,M,Ms) -> (forall j, (0<=zz (es j))%Z) -> (0<=zz (v_ls V)<=zz P)%Z ->
 exists B, 0<=B /\ forall y:v4->etat, dans (y o4) c -> fam P Sc es y D -> 0<hfV V /\
 (forall i, inb (arrE q1 q2 b3 (Y 1 (hfV V) (y o4) (s0R P V)) i-cF P A' i) (r0 i)) /\
 (forall z z' t, bx z -> bx z' -> Rabs t<=1 -> exists T:i4->i5->R, (forall j i, inb (T j i) (M j i)) /\ forall i, arrE q1 q2 b3 (Y 1 (hfV V) (y z) (s0R P V+t*sg6 V)) i-arrE q1 q2 b3 (Y 1 (hfV V) (y z') (s0R P V+t*sg6 V)) i = s4 (fun j => T j i*(ta es j*(z j-z' j)))) /\
 (forall z t t', bx z -> Rabs t<=1 -> Rabs t'<=1 -> exists Ts:i5->R, (forall i, inb (Ts i) (Ms i)) /\ forall i, arrE q1 q2 b3 (Y 1 (hfV V) (y z) (s0R P V+t*sg6 V)) i-arrE q1 q2 b3 (Y 1 (hfV V) (y z) (s0R P V+t'*sg6 V)) i = Ts i*(sg6 V*(t-t'))) /\
 (forall z t, bx z -> Rabs t<=1 -> let s := s0R P V+t*sg6 V in 0<s<=9/8 /\ bon (Y 1 (hfV V) (y z) s) /\ vrad (nat3 b3 (Y 1 (hfV V) (y z) s))<0 /\ exists f d, 0<d /\ sol 1 f (-d) (hfV V*s+d) /\ f 0 = y z /\ f (hfV V*s) = Y 1 (hfV V) (y z) s /\ forall t', 0<=t'<=hfV V*s -> 0<aire (nat3 b3 (f t')) /\ forall p c, Rabs (f t' p c)<=B).
Proof. intros H Hes HL. unfold bout in H. unfold hfV. destruct (v_hf V) as [af bf] eqn:Ehf. cbn [fst snd]. destruct (finc P Sc cz iM N0 m90 d60 (af,bf) (ex Sc (v_s V)) c) as [y0|] eqn:E3; [|discriminate].
 destruct (fin4E P Sc cz iM iD N m9 d6 q1 q2 hB b3 (af,bf) (sBv V) (boite Sc es c D) D) as [[M' Ms']|] eqn:E4; [|discriminate]. injection H as <- <- <-.
 destruct (fin4E_ok P Sc HS HP cz Hcz iM iD N0 n10 m90 d60 Hn0 H90 H60 N n1 m9 d6 Hn H9 H6 es q1 q2 Q1 Q2 hB HhB b3 af bf (sBv V) _ D M' Ms' E4) as [B [B0 K]]. exists B. split; auto. intros y Hc F.
 assert (HB2: forall z, bx z -> dans (y z) (boite Sc es c D)) by (intros z Hz; apply (boite_ok P Sc HS HP N0 n10 m90 d60 Hn0 H90 H60 N n1 m9 d6 Hn H9 H6 es Hes y D c z F Hc Hz)).
 destruct (K y HB2 F) as [hf0 [G1 [G2 G3]]]. split; auto. split; [|split; [|split]].
 - pose proof (finc_ok P Sc HS HP cz Hcz iM N0 n10 m90 d60 Hn0 H90 H60 af bf _ c y0 (y o4) (s0R P V) E3 Hc (ex_ok P Sc HS HP (v_s V))) as Hy0. intro i. pose proof (fun q => arrEB_ok q1 q2 P Sc HS HP hB HhB Q1 Q2 b3 _ y0 q Hy0) as Q.
   destruct i; cbn [tabF cF]; try (apply moins_ok; auto; now apply ex_ok). rewrite Rminus_0_r. apply Q.
 - intros z z' t Hz Hz' Ht. apply G1; auto. now apply sBv_ok.
 - intros z t t' Hz Ht Ht'. destruct (G2 z _ _ Hz (sBv_ok V t HL Ht) (sBv_ok V t' HL Ht')) as [Ts [g1 g2]]. exists Ts. split; auto. intro i. rewrite g2. ring.
 - intros z t Hz Ht. exact (G3 z _ Hz (sBv_ok V t HL Ht)). Qed.
Section V.
Variables (A A':pos) (V:vol6) (kc L kb:BigZ.t).
Definition boule (i:i4) : bo := mk Sc (ce A i) (z4 (fun j => BigZ.succ (BigZ.shiftr (BigZ.abs (re A i j)) (ep A j)))).
Lemma boule_ok z i : (forall j, (0<=zz (ep A j))%Z) -> bx z -> inb (carte P A z i) (tab4 boule i).
Proof. intros E0 Hz. pose proof (un0 P HP) as U. rewrite tab4_ok. unfold boule. apply mk_ok; auto. unfold carte. rewrite Rmult_plus_distr_r. replace (IZR (zz (ce A i))/un*un) with (IZR (zz (ce A i))) by (field; lra). match goal with |- Rabs (?u+?v-?u)<=_ => replace (u+v-u) with v by ring end. rewrite z4_IZR.
 assert (G: forall j, Rabs (IZR (zz (re A i j))/un*(ta (ep A) j*z j))*un<=IZR (zz (BigZ.succ (BigZ.shiftr (BigZ.abs (re A i j)) (ep A j))))).
 { intro j. pose proof (gros_ok P Sc HP N0 n10 m90 d60 Hn0 H90 H60 N n1 m9 d6 Hn H9 H6 _ (ex Sc (re A i j)) (ep A j) (z j) (ex_ok P Sc HS HP (re A i j)) (E0 j) (Hz j)) as g. unfold gros,ex,mk in g. cbn [bm be] in g. rewrite !BigZ.spec_succ,!BigZ.spec_shiftr,!BigZ.spec_add,!BigZ.spec_abs in *. change (zz 0%bigZ) with 0%Z in g. rewrite Z.add_0_r in g. exact g. }
 pose proof (G K1) as g1. pose proof (G K2) as g2. pose proof (G K3) as g3. pose proof (G K4) as g4. unfold s4. set (A1 := _*(_*z K1)) in *. set (A2 := _*(_*z K2)) in *. set (A3 := _*(_*z K3)) in *. set (A4 := _*(_*z K4)) in *.
 rewrite <- (Rabs_right un) in g1,g2,g3,g4 by lra. rewrite <- !Rabs_mult in *. rewrite !Rmult_plus_distr_r. pose proof (Rabs_triang (A1*un+A2*un+A3*un) (A4*un)). pose proof (Rabs_triang (A1*un+A2*un) (A3*un)). pose proof (Rabs_triang (A1*un) (A2*un)). lra. Qed.
Lemma point_ok i : inb (carte P A o4 i) (tab4 (fun i => ex Sc (ce A i)) i). Proof. rewrite tab4_ok,carte_o. now apply ex_ok. Qed.
Definition tests := (BigZ.leb 0 kc && BigZ.leb 0 kb && BigZ.leb 0 L && et4 (fun j => BigZ.leb (ep A j) L) && et4 (fun j => BigZ.leb 0 (ep A' j) && BigZ.leb (ep A' j) L) && BigZ.leb (v_ls V) L).
Definition juge (r:option ((i5->bo)*(i4->i5->bo)*(i5->bo))) := match r with Some (r0,M,Ms) => contracte P A A' V kc L r0 M Ms && inversible V kc kb && tests | None => false end.
(* ---- maillon E ---- *)
Variable HB:bo. (* l'energie, a l'echelle du triangle de depart *)
Definition calcE := let x0 := prepE P Sc hB HB (tab4 (fun i => ex Sc (ce A i))) in let xb := prepE P Sc hB HB (tab4 boule) in
 if prepEok P Sc x0 && prepEok P Sc xb && et4 (fun j => BigZ.leb 0 (ep A j)) && BigZ.leb 0 (v_ls V) && BigZ.leb (v_ls V) P then
  match etape P Sc (ep A) cz iM iD N0 n10 N n1 (alE P Sc) (v_h0 V) (depE P Sc hB x0) (tab4 (fun j => penEB P Sc hB xb (fun i => ex Sc (re A i j)))) with None => None | Some (c1,D1) =>
  match trajE P Sc cz iM iD N0 n10 N n1 (ep A) (v_hs V) c1 D1 with None => None | Some (c,D) => bout false (ep A) A' V c D end end else None.
Definition zeros : bool := let z x := (zz x=?0)%Z in (z (ce A K1) && z (ce A K2) && z (ce A K3) && z (ce A K4)) && (z (ce A' K1) && z (ce A' K2) && z (ce A' K3) && z (ce A' K4)) && (z (v_C V F1 F5) && z (v_C V F2 F5) && z (v_C V F3 F5) && z (v_C V F4 F5)).
Lemma zeros_ok : zeros = true -> (forall i, carte P A o4 i = 0) /\ (forall i, carte P A' o4 i = 0) /\ forall i, i<>F5 -> zz (v_C V i F5) = 0%Z.
Proof. unfold zeros. rewrite !andb_true_iff,!Z.eqb_eq. intros [[[[[a1 a2] a3] a4] [[[b1 b2] b3] b4]] [[[c1 c2] c3] c4]]. split; [|split].
 - intros [| | |]; rewrite carte_o; [rewrite a1|rewrite a2|rewrite a3|rewrite a4]; unfold Rdiv; ring. - intros [| | |]; rewrite carte_o; [rewrite b1|rewrite b2|rewrite b3|rewrite b4]; unfold Rdiv; ring. - intros [| | | |] n; auto. congruence. Qed.
Definition NEx (h:R) := NwE P A' V kc (fun z s i => arrE q1 q2 false (Y 1 (hfV V) (iter 1 (v_hs V) (saut 1 (hr (fst (v_h0 V)) (snd (v_h0 V))) (SE h (carte P A z)))) s) i).
Definition TE (V:vol6) (t:R) := hr (fst (v_h0 V)) (snd (v_h0 V))+dur (v_hs V)+hfV V*(s0R P V+t*sg6 V).
Theorem lienE_thm : juge calcE = true -> exists B TM K0, 0<=B /\ 0<=K0 /\ forall h, inb h HB -> let Nw := NEx h in contr Nw /\ (zeros = true -> forall t i, Rabs t<=1 -> i<>F5 -> Nw o4 o4 t i = 0) /\
 (forall z t, bx z -> Rabs t<=1 -> exists y, tenu B (TE V t) (SE h (carte P A z)) y) /\ (forall z z' de, bx z -> bx z' -> (forall j, Rabs (z j-z' j)<=de) -> forall p c, Rabs (SE h (carte P A z) p c-SE h (carte P A z') p c)<=K0*de) /\
 forall z z' t, bx z -> bx z' -> Rabs t<=1 -> (forall i, Nw z z' t i = own z z' t i) -> sainE h (carte P A z) /\ TE V t<=TM /\
 exists y, tenu B (TE V t) (SE h (carte P A z)) y /\ bon y /\ vrad y<0 /\ forall i, arrE q1 q2 false y i = cib (carte P A' z') i.
Proof. intro J. unfold juge in J. destruct calcE as [[[r0 M] Ms]|] eqn:EC; [|discriminate]. rewrite !andb_true_iff in J. destruct J as [[J1 J2] J3].
 unfold calcE in EC. cbv zeta in EC. set (x0 := prepE P Sc hB HB (tab4 (fun i => ex Sc (ce A i)))) in *. set (xb := prepE P Sc hB HB (tab4 boule)) in *. destruct (_ && _ && _ && _ && _) eqn:K in EC; [|discriminate]. rewrite !andb_true_iff in K. destruct K as [[[[k1 k2] k3] k4] k5].
 assert (E0: forall j, (0<=zz (ep A j))%Z). { intro j. pose proof (et4_ok _ k3 j) as q. now apply leb_le in q. } apply leb_le in k4. apply leb_le in k5. change (zz 0%bigZ) with 0%Z in k4.
 set (D0 := tab4 (fun j => penEB P Sc hB xb (fun i => ex Sc (re A i j)))) in *. destruct (v_h0 V) as [a b] eqn:Eh0.
 destruct (etape P Sc (ep A) cz iM iD N0 n10 N n1 (alE P Sc) (a,b) (depE P Sc hB x0) D0) as [[c1 D1]|] eqn:E1; [|discriminate]. destruct (trajE P Sc cz iM iD N0 n10 N n1 (ep A) (v_hs V) c1 D1) as [[c D]|] eqn:E2; [|discriminate].
 destruct (etape_tenu P Sc HS HP cz Hcz iM iD N0 n10 m90 d60 Hn0 H90 H60 N n1 m9 d6 Hn H9 H6 (ep A) E0 a b _ D0 c1 D1 E1) as [M1 [m1 U1]]. destruct (trajE_ok P Sc HS HP cz Hcz iM iD N0 n10 m90 d60 Hn0 H90 H60 N n1 m9 d6 Hn H9 H6 (ep A) E0 (v_hs V) c1 D1 c D E2) as [M2 [m2 U2]].
 destruct (bout_ok false (ep A) A' V c D r0 M Ms EC E0 (conj k4 k5)) as [M3 [m3 U3]].
 set (KK := s4 (fun j => MB P (D0 j)*ta (ep A) j)). exists (M1+M2+M3),(hr a b+dur (v_hs V)+hfV V*(9/8)),KK. split. lra. assert (tp: forall j, 0<ta (ep A) j) by (intro j; apply Rinv_0_lt_compat,IZR_lt,Z.pow_pos_nonneg; [lia|apply E0]).
 split. { unfold KK,s4. repeat apply Rplus_le_le_0_compat; apply Rmult_le_pos; try apply MB0; apply Rlt_le,tp. } intros h Hh Nw.
 assert (HW: forall z, bx z -> forall i, inb (carte P A z i) (tab4 boule i)) by (intros z Hz i; now apply boule_ok).
 pose proof (depE_ok P Sc HS HP hB HhB HB _ k1 h (carte P A o4) Hh point_ok) as [Hc0 _]. fold x0 in Hc0.
 assert (SA: forall z, bx z -> sainE h (carte P A z)) by (intros z Hz; apply (depE_ok P Sc HS HP hB HhB HB _ k2 h (carte P A z) Hh (HW z Hz))).
 assert (HP2: forall z, bx z -> bonsE P Sc hB HB (tab4 boule) h (carte P A z)) by (intros z Hz; apply (prepE_ok P Sc HS HP hB HhB HB _ k2 h (carte P A z) Hh (HW z Hz))).
 set (y0 := fun z => SE h (carte P A z)) in *.
 assert (F0: Fam6.fam P Sc (ep A) y0 D0).
 { assert (HL: forall i j, i<>j -> lien2 P Sc (ep A) y0 D0 i j).
   { intros i j Nij z z' Hz Hz' Ez. exists (penE h (carte P A z) (carte P A z') (fun l => IZR (zz (re A l i))/un)),(penE h (carte P A z) (carte P A z') (fun l => IZR (zz (re A l j))/un)). unfold D0. rewrite !tab4_ok.
     split; [|split]. - apply (penE_ok P Sc HS HP hB HhB HB _ k2); auto. intro l. now apply ex_ok. - apply (penE_ok P Sc HS HP hB HhB HB _ k2); auto. intro l. now apply ex_ok.
     - intros p o. unfold y0. rewrite (penE_diff P Sc hB HB (tab4 boule) h _ _ (HP2 z Hz) (HP2 z' Hz')). rewrite <- penE_lin. f_equal. apply functional_extensionality. intro l. rewrite carte_diff. unfold s4.
       destruct i,j; try congruence; rewrite ?(Ez K1),?(Ez K2),?(Ez K3),?(Ez K4) by congruence; ring. }
   constructor. intros z Hz. apply bon_SE. now apply SA. apply HL. congruence. apply HL. congruence. }
 destruct (etape_ok P Sc HS HP cz Hcz iM iD N0 n10 m90 d60 Hn0 H90 H60 N n1 m9 d6 Hn H9 H6 (ep A) E0 _ _ a b _ D0 c1 D1 _ (bonal_E P Sc HS HP) E1 Hc0 F0) as [h0 [Hc1 [F1' _]]].
 destruct (U2 _ Hc1 F1') as [d0 [Hc2 [F2' A2']]]. set (y2 := fun z => iter 1 (v_hs V) (saut 1 (hr a b) (y0 z))) in *. destruct (U3 y2 Hc2 F2') as [hf0 [C0 [CX [CS CA]]]].
 destruct (contracte_gen P Sc HP A A' V kc L kb (fun z s i => arrE q1 q2 false (Y 1 (hfV V) (y2 z) s) i) r0 M Ms J1 J2 J3 E0 k4 C0 CX CS) as [CO FX].
 set (AR := fun z s i => arrE q1 q2 false (Y 1 (hfV V) (y2 z) s) i) in *. assert (EN: Nw = NwE P A' V kc AR) by (unfold Nw,NEx; rewrite Eh0; reflexivity). rewrite EN. clear EN Nw. split; auto. unfold TE. rewrite Eh0. cbn [fst snd].
 assert (TN: forall z t, bx z -> Rabs t<=1 -> let s := s0R P V+t*sg6 V in tenu (M1+M2+M3) (hr a b+dur (v_hs V)+hfV V*s) (y0 z) (Y 1 (hfV V) (y2 z) s)).
 { intros z t Hz Ht s. destruct (CA z t Hz Ht) as [s0 [_ [_ [f [d [dp [Sf [f0 [fT Kf]]]]]]]]]. fold s in s0,Sf,fT,Kf. apply tenu_app with (y2 z); auto. lra. apply (A2' z (hr a b) (y0 z) M1 Hz m1). apply (U1 y0 Hc0 F0 z Hz). split. apply Rmult_lt_0_compat; lra. exists f,d. repeat (split; auto); apply (Kf t0); auto. }
 split.
 - (* un depart equilateral exact arrive exactement equilateral *)
   intros Z0 t i Ht Hi. destruct (zeros_ok Z0) as [cA [cA' cC]]. unfold NwE. assert (AZ: forall j, j<>F5 -> AR o4 (s0R P V+t*sg6 V) j-cib (carte P A' o4) j = 0).
   { intros j Hj. destruct (TN o4 t bx0 Ht) as [T0 [f [d [dp [Sf [f0 [fT _]]]]]]]. unfold AR. rewrite <- fT. unfold arrE,nat3. assert (E4: carte P A o4 = o4) by (apply functional_extensionality; intro l; rewrite cA; reflexivity).
     unfold y0 in f0. rewrite E4 in f0. set (Tt := hr a b+dur (v_hs V)+hfV V*(s0R P V+t*sg6 V)) in *. cbv zeta in Sf,T0. fold Tt in Sf,T0. assert (I0: -d<0<Tt+d) by lra. assert (I1: -d<Tt<Tt+d) by lra. rewrite (equi_reste f _ _ h Sf I0 f0 Tt I1 j Hj). destruct j; cbn [cib]; rewrite ?cA'; try congruence; unfold Rdiv; ring. }
   unfold s5. rewrite (AZ F1),(AZ F2),(AZ F3),(AZ F4) by congruence. unfold cRE. rewrite (cC i Hi). destruct i; cbn [own]; unfold o4; try congruence; unfold Rdiv; ring.
 - split. { intros z t Hz Ht. eexists. exact (TN z t Hz Ht). }
   split. { intros z z' de Hz Hz' Hd p o. destruct (fam_diff P Sc (ep A) y0 D0 z z' F0 Hz Hz') as [d [Hd1 Ed]]. fold (y0 z) (y0 z'). rewrite (Ed p o). unfold KK,s4.
     assert (G: forall j, Rabs (d j p o*(ta (ep A) j*(z j-z' j)))<=MB P (D0 j)*ta (ep A) j*de). { intro j. replace (d j p o*(ta (ep A) j*(z j-z' j))) with ((d j p o*ta (ep A) j)*(z j-z' j)) by ring. rewrite Rabs_mult. apply Rmult_le_compat; auto using Rabs_pos. rewrite Rabs_mult,(Rabs_right (ta (ep A) j)) by (pose proof (tp j); lra). apply Rmult_le_compat_r. apply Rlt_le,tp. apply (MB_ok P Sc HP (d j) (D0 j) (Hd1 j)). }
     pose proof (G K1) as g1. pose proof (G K2) as g2. pose proof (G K3) as g3. pose proof (G K4) as g4. set (A1 := _*(_*(z K1-z' K1))) in *. set (A2 := _*(_*(z K2-z' K2))) in *. set (A3 := _*(_*(z K3-z' K3))) in *. set (A4 := _*(_*(z K4-z' K4))) in *.
     pose proof (Rabs_triang (A1+A2+A3) A4). pose proof (Rabs_triang (A1+A2) A3). pose proof (Rabs_triang A1 A2). lra. }
   intros z z' t Hz Hz' Ht Fx. split. now apply SA. destruct (CA z t Hz Ht) as [s0 [By [Vr _]]]. split. { assert (hfV V*(s0R P V+t*sg6 V)<=hfV V*(9/8)) by (apply Rmult_le_compat_l; lra). lra. }
   exists (Y 1 (hfV V) (y2 z) (s0R P V+t*sg6 V)). split. exact (TN z t Hz Ht). split. exact By. split. exact Vr. exact (FX z z' t Hz Hz' Ht Fx). Qed.
(* ---- maillon A : depart d'un alignement, puis echange des corps 1 et 2 ---- *)
Definition calcA := let x0 := centre6 P Sc A in let xb := large6 P Sc A in
 if prepok P Sc x0 && prepok P Sc xb && et4 (fun j => BigZ.leb 0 (ep A j)) && BigZ.leb 0 (v_ls V) && BigZ.leb (v_ls V) P then let iE := ipen P Sc xb in
  match etape P Sc (ep A) cz iM iD N0 n10 N n1 (al0 P Sc) (v_h0 V) (dep6 P Sc x0) (tab4 (fun j => pen6 P Sc xb iE (fun i => ex Sc (re A i j)))) with None => None | Some (c1,D1) =>
  match trajet P Sc (ep A) cz iM iD N0 n10 N n1 (v_hs V) c1 D1 with None => None | Some (c,D) => bout true (ep A) A' V c D end end else None.
Theorem lienA_thm : juge calcA = true -> exists Nw:v4->v4->R->i5->R, contr Nw /\
 forall z z' t, bx z -> bx z' -> Rabs t<=1 -> (forall i, Nw z z' t i = own z z' t i) -> sain (carte P A z) /\
 exists y, arc 1 (TE V t) (S6 (carte P A z)) y [3%nat] /\ aire y<>0 /\ bon y /\ vrad (pm 3 y)<0 /\ forall i, arrE q1 q2 true y i = cib (carte P A' z') i.
Proof. intro J. unfold juge in J. destruct calcA as [[[r0 M] Ms]|] eqn:EC; [|discriminate]. rewrite !andb_true_iff in J. destruct J as [[J1 J2] J3].
 unfold calcA in EC. cbv zeta in EC. set (x0 := centre6 P Sc A) in *. set (xb := large6 P Sc A) in *. destruct (_ && _ && _ && _ && _) eqn:K in EC; [|discriminate]. rewrite !andb_true_iff in K. destruct K as [[[[k1 k2] k3] k4] k5].
 assert (E0: forall j, (0<=zz (ep A j))%Z). { intro j. pose proof (et4_ok _ k3 j) as q. now apply leb_le in q. } apply leb_le in k4. apply leb_le in k5. change (zz 0%bigZ) with 0%Z in k4.
 set (D0 := tab4 (fun j => pen6 P Sc xb (ipen P Sc xb) (fun i => ex Sc (re A i j)))) in *. unfold TE. destruct (v_h0 V) as [a b] eqn:Eh0. cbn [fst snd].
 destruct (etape P Sc (ep A) cz iM iD N0 n10 N n1 (al0 P Sc) (a,b) (dep6 P Sc x0) D0) as [[c1 D1]|] eqn:E1; [|discriminate]. destruct (trajet P Sc (ep A) cz iM iD N0 n10 N n1 (v_hs V) c1 D1) as [[c D]|] eqn:E2; [|discriminate].
 destruct (bout_ok true (ep A) A' V c D r0 M Ms EC E0 (conj k4 k5)) as [M3 [m3 U3]].
 assert (HW: forall z, bx z -> forall i, inb (carte P A z i) (tab4 boule i)) by (intros z Hz i; now apply boule_ok).
 pose proof (dep6_ok P Sc HS HP _ k1 (carte P A o4) point_ok) as [Hc0 _]. fold x0 in Hc0.
 assert (HB3: forall z, bx z -> dans (S6 (carte P A z)) (dep6 P Sc xb) /\ bon (S6 (carte P A z)) /\ typ 3 (S6 (carte P A z))) by (intros z Hz; apply (dep6_ok P Sc HS HP _ k2 (carte P A z) (HW z Hz))).
 assert (HP2: forall z, bx z -> bons P Sc _ (carte P A z)) by (intros z Hz; apply (prep_bons P Sc HS HP _ k2 (carte P A z) (HW z Hz))).
 set (y0 := fun z => S6 (carte P A z)) in *.
 assert (F0: Fam6.fam P Sc (ep A) y0 D0).
 { assert (HL: forall i j, i<>j -> lien2 P Sc (ep A) y0 D0 i j).
   { intros i j Nij z z' Hz Hz' Ez. exists (pen (carte P A z) (carte P A z') (fun l => IZR (zz (re A l i))/un)),(pen (carte P A z) (carte P A z') (fun l => IZR (zz (re A l j))/un)). unfold D0. rewrite !tab4_ok.
     split; [|split]. - apply (pen6_ok P Sc HS HP _ k2); auto. intro l. now apply ex_ok. - apply (pen6_ok P Sc HS HP _ k2); auto. intro l. now apply ex_ok.
     - intros p o. unfold y0. rewrite (pen_diff P Sc _ _ _ (HP2 z Hz) (HP2 z' Hz')). rewrite <- pen_lin. f_equal. apply functional_extensionality. intro l. rewrite carte_diff. unfold s4.
       destruct i,j; try congruence; rewrite ?(Ez K1),?(Ez K2),?(Ez K3),?(Ez K4) by congruence; ring. }
   constructor. intros z Hz. apply (HB3 z Hz). apply HL. congruence. apply HL. congruence. }
 destruct (etape_ok P Sc HS HP cz Hcz iM iD N0 n10 m90 d60 Hn0 H90 H60 N n1 m9 d6 Hn H9 H6 (ep A) E0 _ _ a b _ D0 c1 D1 _ (bonal_0 P Sc HS HP 1) E1 Hc0 F0) as [h0 [Hc1 [F1' A1']]].
 destruct (trajet_ok P Sc HS HP cz Hcz iM iD N0 n10 m90 d60 Hn0 H90 H60 N n1 m9 d6 Hn H9 H6 (ep A) E0 (v_hs V) c1 D1 c D _ E2 Hc1 F1') as [d0 [Hc2 [F2' A2']]].
 set (y2 := fun z => iter 1 (v_hs V) (saut 1 (hr a b) (y0 z))) in *. destruct (U3 y2 Hc2 F2') as [hf0 [C0 [CX [CS CA]]]].
 destruct (contracte_gen P Sc HP A A' V kc L kb (fun z s i => arrE q1 q2 true (Y 1 (hfV V) (y2 z) s) i) r0 M Ms J1 J2 J3 E0 k4 C0 CX CS) as [CO FX].
 exists (NwE P A' V kc (fun z s i => arrE q1 q2 true (Y 1 (hfV V) (y2 z) s) i)). split; auto. intros z z' t Hz Hz' Ht Fx. split. { destruct (HP2 z Hz) as [_ p1 p2 _ _ _ _ _ _ _ _ _ c20 _ _ _]. split; auto. }
 destruct (CA z t Hz Ht) as [s0 [By [Vr [f [d [dp [Sf [f0 [fT Kf]]]]]]]]]. set (s := s0R P V+t*sg6 V) in *. assert (T0: 0<hfV V*s) by (apply Rmult_lt_0_compat; lra).
 assert (AS: forall t', 0<=t'<=hfV V*s -> aire (f t')<>0). { intros t' Ht' A0. destruct (Kf t' Ht') as [K0 _]. cbn [nat3] in K0. rewrite aire_pm in K0; [|unfold lt2; auto|apply (Sf t'); lra]. lra. }
 exists (Y 1 (hfV V) (y2 z) s). split.
 - destruct (A1' z [3%nat] Hz (ex_intro _ 3%nat (conj (proj2 (proj2 (HB3 z Hz))) eq_refl))) as [a1 a2]. destruct (A2' z (hr a b) (y0 z) [3%nat] Hz a1 a2) as [a3 a4]. change [3%nat] with ([3%nat]++[]). apply arc_app with (y2 z); auto.
   split; auto. exists f,d,[]. split; auto. split; auto. split; auto. split; auto. split; auto. split. constructor. split. intros u []. intros t' Ht' A0. exfalso. exact (AS t' Ht' A0).
 - split. rewrite <- fT. apply AS. lra. split. exact By. split. exact Vr. exact (FX z z' t Hz Hz' Ht Fx). Qed.
End V.
End Ok.
