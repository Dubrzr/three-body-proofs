(* Resultat VI : le dernier pas, puis le theoreme d'un vol entier, puis la contraction. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool FunctionalExtensionality. From Bignums Require Import BigZ. From Coquelicot Require Import Coquelicot.
Require Import Num SuiteM FlotM CodeM JetsM PenteM DJetsM MajoM ArcM ValeurM PassesM EtatM PointM BoutsM BoutsOkM FinOkM Code6M Depart6M Vol6M Fam6M.
Import ListNotations. Open Scope R_scope.
Section Ok.
Variables P Sc : BigZ.t. Hypotheses (HS:(zz Sc = zz P-24)%Z)(HP:(40<=zz P)%Z).
Notation inb := (inb P Sc). Notation dans := (dans P Sc). Notation un := (un P).
Variable mu:ms. Hypothesis M0 : pos_ms mu. Variable Ko : kon. Hypothesis HKo : konok P Sc mu Ko. Variable cz:pa->pa->BigZ.t. Hypothesis Hcz : presque mu cz.
Variables iM iD : nat.
Variables (N0:nat) (n10 m90 d60:BigZ.t). Hypotheses (Hn0:zz n10 = (3*Z.of_nat (S N0))%Z)(H90:zz m90 = (9^Z.of_nat (S N0))%Z)(H60:zz d60 = (6*Z.of_nat (S N0))%Z).
Variables (N:nat) (n1 m9 d6:BigZ.t). Hypotheses (Hn:zz n1 = (3*Z.of_nat (S N))%Z)(H9:zz m9 = (9^Z.of_nat (S N))%Z)(H6:zz d6 = (6*Z.of_nat (S N))%Z).
Section Fin.
Variable es : i4->BigZ.t. Hypothesis Hes : forall j, (0<=zz (es j))%Z.
Notation fam := (fam P Sc es). Notation ta := (ta es).
Definition s4 (f:i4->R) := f K1+f K2+f K3+f K4.
Lemma fin4_ok a b sB k st D M Ms y : fin4 P Sc cz iM iD N m9 d6 (a,b) sB k st D = Some (M,Ms) -> (forall z, bx z -> dans (y z) st) -> fam y D ->
 0<hr a b /\ (forall z z' s, bx z -> bx z' -> inb s sB -> exists T:i4->i5->R, (forall j i, inb (T j i) (M j i)) /\ forall i, arr k (Y mu (hr a b) (y z) s) i-arr k (Y mu (hr a b) (y z') s) i = s4 (fun j => T j i*(ta j*(z j-z' j)))) /\
 (forall z s s', bx z -> inb s sB -> inb s' sB -> exists Ts:i5->R, (forall i, inb (Ts i) (Ms i)) /\ forall i, arr k (Y mu (hr a b) (y z) s) i-arr k (Y mu (hr a b) (y z) s') i = Ts i*(s-s')) /\
 (forall z s, bx z -> inb s sB -> 0<s /\ bon (Y mu (hr a b) (y z) s) /\ (aire (Y mu (hr a b) (y z) s) = 0 -> arc mu (hr a b*s) (y z) (Y mu (hr a b) (y z) s) [k] /\ 0<daire (Y mu (hr a b) (y z) s)) /\ s<=9/8 /\ sol mu (fun t => Y mu (hr a b) (y z) (t/hr a b)) (-(2*hr a b)) (2*hr a b)).
Proof. unfold fin4. set (Z := maj cz iM a b (hauts P st)). set (BD := tab4 (fun j => hauts P (D j))). set (W := tab4 (fun j => majD cz iD a b Z (BD j))). destruct (_ && _ && _ && _ && _) eqn:K; [|discriminate]. rewrite !andb_true_iff in K. destruct K as [[[[k1 k2] k3] k4] k5].
 destruct (hpos a b k1 k2) as [a0 [b0 h0]]. assert (kD: forall j, okD cz a b Z (hauts P (D j)) (W j) = true). { intro j. pose proof (et4_ok _ k4 j) as q. cbv beta in q. unfold BD in q. now rewrite tab4_ok in q. }
 set (J := jets P Sc cz a b (b+1)%bigZ st N). set (yB := evalB P Sc m9 d6 sB (jc J) Z). pose proof (fun z s Hz Hs => sgn_ok P Sc HP _ _ (daire_ok P Sc HS HP _ _ (tubeF_ok P Sc HS HP mu (hr a b) (y z) Z st h0 (proj1 (okM_ok P Sc HP mu cz Hcz a b ltac:(lia) b0 (y z) st Z Hz k3)) Hz s Hs))) as KS.
 destruct (sgn (daireB P Sc (tubeF P Sc st Z))) eqn:Esg; try discriminate. destruct (typB P Sc yB) as [q|] eqn:ET; [|discriminate]. destruct (Nat.eqb q k) eqn:Eq; [|discriminate]. apply Nat.eqb_eq in Eq. subst q. intro R. injection R as <- <-. intros Hy F.
 assert (HM: forall z, bx z -> majo mu (hr a b) (y z) (fun p c => vq (Z p c)) /\ (forall p, vq (Z p CG)<=2*y z p CG)) by (intros z Hz; apply (okM_ok P Sc HP mu cz Hcz a b ltac:(lia) b0 (y z) st Z (Hy z Hz) k3)).
 assert (S0: forall s, inb s sB -> 0<s<=9/8) by (intros s Hs; apply (oks_ok P Sc HP N m9 d6 H9 H6 s sB Hs k5)).
 assert (HV: forall z s, bx z -> inb s sB -> dans (Y mu (hr a b) (y z) s) yB). { intros z s Hz Hs. destruct (HM z Hz) as [m1 m2]. apply (evalB_ok P Sc HS HP N m9 d6 H9 H6 (coef mu (hr a b) (y z)) Z); auto. intros p c. apply (bF mu (hr a b) (y z) _ (Rlt_le _ _ h0) m1). apply (jets_ok P Sc HS HP mu cz Hcz a b (b+1)%bigZ ltac:(lia) b0 (b1_ok b) (y z) st N (Hy z Hz)). }
 split; auto. split; [|split].
 - intros z z' s Hz Hz' Hs. assert (HL: forall i j zz1 zz2, lien2 P Sc es y D i j -> bx zz1 -> bx zz2 -> (forall k, k<>i -> k<>j -> zz1 k = zz2 k) -> exists T1 T2:i5->R, (forall l, inb (T1 l) (darrB P Sc k yB (evalB P Sc m9 d6 sB (dc (djets P Sc cz a b (b+1)%bigZ (direct J) (D i) N)) (W i)) l)) /\
     (forall l, inb (T2 l) (darrB P Sc k yB (evalB P Sc m9 d6 sB (dc (djets P Sc cz a b (b+1)%bigZ (direct J) (D j) N)) (W j)) l)) /\ forall l, arr k (Y mu (hr a b) (y zz1) s) l-arr k (Y mu (hr a b) (y zz2) s) l = T1 l*(ta i*(zz1 i-zz2 i))+T2 l*(ta j*(zz1 j-zz2 j))).
   { intros i j u u' L Hu Hu' Ez. destruct (L u u' Hu Hu' Ez) as [d1 [d2 [h1 [h2 E]]]]. exact (fin_gen P Sc HS HP mu cz Hcz N0 n10 m90 d60 Hn0 H90 H60 N n1 m9 d6 Hn H9 H6 a b a0 b0 h0 st Z (D i) (D j) (W i) (W j) k3 (kD i) (kD j) (y u) (y u') d1 d2 _ _ (Hy u Hu) (Hy u' Hu') h1 h2 E k s sB Hs k5). }
   destruct (HL K1 K2 z (mi z z') (f_x _ _ _ _ _ F) Hz (mi_bx _ _ Hz Hz')) as [T1 [T2 [a1 [a2 E1]]]]. { intros [| | |]; unfold mi; congruence. }
   destruct (HL K3 K4 (mi z z') z' (f_y _ _ _ _ _ F) (mi_bx _ _ Hz Hz') Hz') as [T3 [T4 [a3 [a4 E2]]]]. { intros [| | |]; unfold mi; congruence. }
   exists (fun j => match j with K1=>T1|K2=>T2|K3=>T3|K4=>T4 end). split. intros [| | |] i; rewrite tab4_ok; auto. intro i. specialize (E1 i). specialize (E2 i). unfold s4. unfold mi in E1,E2. lra.
 - intros z s s' Hz Hs Hs'. destruct (HM z Hz) as [m1 m2]. pose proof (S0 s Hs) as s0. pose proof (S0 s' Hs') as s0'.
   assert (X3: exists D3:etat, forall p c, Y mu (hr a b) (y z) s p c-Y mu (hr a b) (y z) s' p c = D3 p c*(s-s') /\ inb (D3 p c) (acc6 P Sc cz a b yB p c)).
   { apply (choix15 (fun p c d => Y mu (hr a b) (y z) s p c-Y mu (hr a b) (y z) s' p c = d*(s-s') /\ inb d (acc6 P Sc cz a b yB p c))). intros p c.
     assert (DR: forall u, Rmin s' s<=u<=Rmax s' s -> is_derive (fun u => Y mu (hr a b) (y z) u p c) u (hr a b*champ mu (Y mu (hr a b) (y z) u) p c)).
     { intros u Hu. apply (dY mu (hr a b) (y z) _ h0 m1). rewrite Rabs_right; unfold Rmin,Rmax in Hu; destruct (Rle_dec s' s); lra. }
     destruct (MVT_gen (fun u => Y mu (hr a b) (y z) u p c) s' s (fun u => hr a b*champ mu (Y mu (hr a b) (y z) u) p c)) as [xi [Hxi Exi]].
     - intros u Hu. apply DR. lra. - intros u Hu. apply continuity_pt_filterlim. apply (ex_derive_continuous (fun u => Y mu (hr a b) (y z) u p c)). eexists. now apply DR.
     - exists (hr a b*champ mu (Y mu (hr a b) (y z) xi) p c). split; [exact Exi|]. apply acc6_ok; auto. lia. apply HV; auto. now apply (inb_conv P Sc HP s' s). }
   destruct X3 as [D3 HD3]. exists (darr k (Y mu (hr a b) (y z) s) (Y mu (hr a b) (y z) s') D3). split. intro i. apply darrB_ok; auto. intros p c. apply HD3.
   intro i. pose proof (darr_ok k (Y mu (hr a b) (y z) s) (Y mu (hr a b) (y z) s') D3 (fun _ _ => 0) (s-s') 0) as Q. rewrite Q. ring. intros p c. rewrite (proj1 (HD3 p c)). ring.
 - intros z s Hz Hs. destruct (HM z Hz) as [m1 m2]. pose proof (S0 s Hs) as s0. split. lra. split. apply (reste_bon mu (hr a b) (y z) _ (Rlt_le _ _ h0) m1 (f_b _ _ _ _ _ F z Hz) m2 s). rewrite Rabs_right; lra.
   split; [|split; [lra|exact (sol_Y mu (hr a b) (y z) _ h0 m1 (f_b _ _ _ _ _ F z Hz) m2)]]. intro A. split; [|apply (KS z s (Hy z Hz)); lra]. apply (pas_fin mu (hr a b) (y z) _ h0 m1 (f_b _ _ _ _ _ F z Hz) m2 1 k s); auto. intros u Hu. pose proof (KS z u (Hy z Hz) Hu). lra. exact (typB_ok P Sc HS HP _ yB k (HV z s Hz Hs) ET A). Qed.
End Fin.
(* une carte affine : centre + somme des colonnes *)
Definition carte (A:pos) (z:v4) : v4 := fun i => IZR (zz (ce A i))/un+s4 (fun j => IZR (zz (re A i j))/un*(ta (ep A) j*z j)).
Lemma carte_diff A z z' i : carte A z i-carte A z' i = s4 (fun j => IZR (zz (re A i j))/un*(ta (ep A) j*(z j-z' j))). Proof. unfold carte,s4. ring. Qed.
Lemma carte_o A i : carte A o4 i = IZR (zz (ce A i))/un. Proof. unfold carte,s4,o4. ring. Qed.
Section V.
Variables (A A':pos) (V:vol6).
Definition s0R := IZR (zz (v_s V))/un.
Definition sg6 := /IZR (2^zz (v_ls V)).
Definition cF (i:i5) := match i with F1 => IZR (zz (ce A' K1))/un | F2 => IZR (zz (ce A' K2))/un | F3 => IZR (zz (ce A' K3))/un | F4 => IZR (zz (ce A' K4))/un | F5 => 0 end.
Theorem vol_ok r0 M Ms : vol_calc P Sc Ko cz iM iD N0 n10 m90 d60 N n1 m9 d6 A A' V = Some (r0,M,Ms) ->
 (forall j, (0<=zz (ep A j))%Z) /\ (0<=zz (v_ls V))%Z /\ exists (F:v4->R->etat) (T0 hf:R), 0<hf /\ 0<hr (fst (v_h0 V)) (snd (v_h0 V))<=T0 /\ 0<T0 /\ (forall i, inb (arr (v_k V) (F o4 s0R) i-cF i) (r0 i)) /\
 (forall z z' t, bx z -> bx z' -> Rabs t<=1 -> exists T:i4->i5->R, (forall j i, inb (T j i) (M j i)) /\ forall i, arr (v_k V) (F z (s0R+t*sg6)) i-arr (v_k V) (F z' (s0R+t*sg6)) i = s4 (fun j => T j i*(ta (ep A) j*(z j-z' j)))) /\
 (forall z t t', bx z -> Rabs t<=1 -> Rabs t'<=1 -> exists Ts:i5->R, (forall i, inb (Ts i) (Ms i)) /\ forall i, arr (v_k V) (F z (s0R+t*sg6)) i-arr (v_k V) (F z (s0R+t'*sg6)) i = Ts i*(sg6*(t-t'))) /\
 (forall z t, bx z -> Rabs t<=1 -> 0<s0R+t*sg6 /\ 0<carte A z K1 /\ 0<carte A z K2 /\ 0<gam mu (carte A z) /\ bon (F z (s0R+t*sg6)) /\ (aire (F z (s0R+t*sg6)) = 0 -> arc mu (T0+hf*(s0R+t*sg6)) (S6 mu (carte A z)) (F z (s0R+t*sg6)) [3%nat;v_k V] /\ 0<daire (F z (s0R+t*sg6)))) /\
 (forall z t, bx z -> Rabs t<=1 -> exists f d, 0<d /\ sol mu f (-d) (T0+hf*(s0R+t*sg6)+d) /\ f 0 = S6 mu (carte A z) /\ f (T0+hf*(s0R+t*sg6)) = F z (s0R+t*sg6)).
Proof. unfold vol_calc. set (x0 := centre6 P Sc Ko A). set (xb := large6 P Sc Ko A). destruct (_ && _ && _ && _ && _) eqn:K; [|discriminate]. rewrite !andb_true_iff in K. destruct K as [[[[k1 k2] k3] k4] k5].
 assert (E0: forall j, (0<=zz (ep A j))%Z). { intro j. pose proof (et4_ok _ k3 j) as q. now apply leb_le in q. } apply leb_le in k4. apply leb_le in k5. change (zz 0%bigZ) with 0%Z in k4.
 set (D0 := tab4 (fun j => pen6 P Sc Ko xb (ipen P Sc xb) (fun i => ex Sc (re A i j)))). destruct (v_h0 V) as [a b] eqn:Eh0. destruct (v_hf V) as [af bf] eqn:Ehf.
 destruct (etape P Sc (ep A) cz iM iD N0 n10 N n1 (al0 P Sc) (a,b) (dep6 P Sc Ko x0) D0) as [[c1 D1]|] eqn:E1; [|discriminate]. destruct (trajet P Sc (ep A) cz iM iD N0 n10 N n1 (v_hs V) c1 D1) as [[c D]|] eqn:E2; [|discriminate].
 set (sB := mk Sc (v_s V) (BigZ.shiftl 1 (P-v_ls V))). destruct (finc P Sc cz iM N0 m90 d60 (af,bf) (ex Sc (v_s V)) c) as [y0|] eqn:E3; [|discriminate]. destruct (fin4 P Sc cz iM iD N m9 d6 (af,bf) sB (v_k V) (boite Sc (ep A) c D) D) as [[M' Ms']|] eqn:E4; [|discriminate].
 intro R. injection R as <- <- <-. split; auto. split; auto. pose proof (un0 P HP) as U.
 (* la boite de depart *)
 assert (HW: forall z, bx z -> forall i, inb (carte A z i) (tab4 (fun i => mk Sc (ce A i) (z4 (fun j => BigZ.succ (BigZ.shiftr (BigZ.abs (re A i j)) (ep A j))))) i)).
 { intros z Hz i. rewrite tab4_ok. apply mk_ok; auto. unfold carte. rewrite Rmult_plus_distr_r. replace (IZR (zz (ce A i))/un*un) with (IZR (zz (ce A i))) by (field; lra). match goal with |- Rabs (?u+?v-?u)<=_ => replace (u+v-u) with v by ring end. rewrite z4_IZR.
   assert (G: forall j, Rabs (IZR (zz (re A i j))/un*(ta (ep A) j*z j))*un<=IZR (zz (BigZ.succ (BigZ.shiftr (BigZ.abs (re A i j)) (ep A j))))).
   { intro j. pose proof (gros_ok P Sc HP N0 n10 m90 d60 Hn0 H90 H60 N n1 m9 d6 Hn H9 H6 _ (ex Sc (re A i j)) (ep A j) (z j) (ex_ok P Sc HS HP (re A i j)) (E0 j) (Hz j)) as g. unfold gros,ex,mk in g. cbn [bm be] in g. rewrite !BigZ.spec_succ,!BigZ.spec_shiftr,!BigZ.spec_add,!BigZ.spec_abs in *. change (zz 0%bigZ) with 0%Z in g. rewrite Z.add_0_r in g. exact g. }
   pose proof (G K1) as g1. pose proof (G K2) as g2. pose proof (G K3) as g3. pose proof (G K4) as g4. unfold s4. set (A1 := _*(_*z K1)) in *. set (A2 := _*(_*z K2)) in *. set (A3 := _*(_*z K3)) in *. set (A4 := _*(_*z K4)) in *.
   rewrite <- (Rabs_right un) in g1,g2,g3,g4 by lra. rewrite <- !Rabs_mult in *. rewrite !Rmult_plus_distr_r. pose proof (Rabs_triang (A1*un+A2*un+A3*un) (A4*un)). pose proof (Rabs_triang (A1*un+A2*un) (A3*un)). pose proof (Rabs_triang (A1*un) (A2*un)). lra. }
 assert (Hc: forall i, inb (carte A o4 i) (tab4 (fun i => ex Sc (ce A i)) i)). { intro i. rewrite tab4_ok,carte_o. now apply ex_ok. }
 pose proof (dep6_ok P Sc HS HP mu Ko HKo _ k1 (carte A o4) Hc) as [Hc0 _]. fold (centre6 P Sc Ko A) in Hc0. fold x0 in Hc0.
 assert (HB: forall z, bx z -> dans (S6 mu (carte A z)) (dep6 P Sc Ko xb) /\ bon (S6 mu (carte A z)) /\ typ 3 (S6 mu (carte A z))) by (intros z Hz; apply (dep6_ok P Sc HS HP mu Ko HKo _ k2 (carte A z) (HW z Hz))).
 assert (HP2: forall z, bx z -> bons P Sc mu Ko _ (carte A z)) by (intros z Hz; apply (prep_bons P Sc HS HP mu Ko HKo _ k2 (carte A z) (HW z Hz))).
 assert (F0: Fam6M.fam P Sc (ep A) (fun z => S6 mu (carte A z)) D0).
 { assert (HL: forall i j, i<>j -> (forall k, k = i \/ k = j \/ (k<>i /\ k<>j)) -> lien2 P Sc (ep A) (fun z => S6 mu (carte A z)) D0 i j).
   { intros i j Nij _ z z' Hz Hz' Ez. exists (pen mu (carte A z) (carte A z') (fun l => IZR (zz (re A l i))/un)),(pen mu (carte A z) (carte A z') (fun l => IZR (zz (re A l j))/un)). unfold D0. rewrite !tab4_ok.
     split; [|split]. - apply (pen6_ok P Sc HS HP mu Ko HKo _ k2); auto. intro l. now apply ex_ok. - apply (pen6_ok P Sc HS HP mu Ko HKo _ k2); auto. intro l. now apply ex_ok.
     - intros p o. rewrite (pen_diff P Sc mu M0 Ko _ _ _ (HP2 z Hz) (HP2 z' Hz')). rewrite <- pen_lin. f_equal. apply functional_extensionality. intro l. rewrite carte_diff. unfold s4.
       destruct i,j; try congruence; rewrite ?(Ez K1),?(Ez K2),?(Ez K3),?(Ez K4) by congruence; ring. }
   constructor. intros z Hz. apply (HB z Hz). apply HL. congruence. intros [| | |]; intuition congruence. apply HL. congruence. intros [| | |]; intuition congruence. }
 destruct (etape_ok P Sc HS HP mu cz Hcz iM iD N0 n10 m90 d60 Hn0 H90 H60 N n1 m9 d6 Hn H9 H6 (ep A) E0 (al0 P Sc) _ a b _ D0 c1 D1 _ (bonal_0 P Sc HS HP mu) E1 Hc0 F0) as [h0 [Hc1 [F1 A1]]].
 destruct (trajet_ok P Sc HS HP mu cz Hcz iM iD N0 n10 m90 d60 Hn0 H90 H60 N n1 m9 d6 Hn H9 H6 (ep A) E0 (v_hs V) c1 D1 c D _ E2 Hc1 F1) as [d0 [Hc2 [F2 A2]]].
 set (y2 := fun z => iter mu (v_hs V) (saut mu (hr a b) (S6 mu (carte A z)))) in *.
 assert (HB2: forall z, bx z -> dans (y2 z) (boite Sc (ep A) c D)) by (intros z Hz; apply (boite_ok P Sc HS HP N0 n10 m90 d60 Hn0 H90 H60 N n1 m9 d6 Hn H9 H6 (ep A) E0 y2 D c z F2 Hc2 Hz)).
 destruct (fin4_ok (ep A) af bf sB (v_k V) _ D M' Ms' y2 E4 HB2 F2) as [hf0 [G1 [G2 G3]]].
 assert (HsB: forall t, Rabs t<=1 -> inb (s0R+t*sg6) sB). { intros t Ht. unfold sB. apply mk_ok; auto. rewrite shl; rewrite BigZ.spec_sub; [|lia]. change (zz 1%bigZ) with 1%Z. rewrite Z.mul_1_l. unfold s0R,sg6.
   assert (Q: 0<IZR (2^zz (v_ls V))) by (apply IZR_lt,Z.pow_pos_nonneg; lia). assert (EU: un = IZR (2^(zz P-zz (v_ls V)))*IZR (2^zz (v_ls V))). { unfold Num.un. rewrite <- mult_IZR,<- Z.pow_add_r by lia. do 2 f_equal. lia. }
   replace ((IZR (zz (v_s V))/un+t*/IZR (2^zz (v_ls V)))*un-IZR (zz (v_s V))) with (t*(un*/IZR (2^zz (v_ls V)))) by (field; lra). rewrite EU at 1. replace (IZR (2^(zz P-zz (v_ls V)))*IZR (2^zz (v_ls V))*/IZR (2^zz (v_ls V))) with (IZR (2^(zz P-zz (v_ls V)))) by (field; lra).
   assert (0<=IZR (2^(zz P-zz (v_ls V)))) by (apply IZR_le,Z.pow_nonneg; lia). rewrite Rabs_mult,(Rabs_right (IZR _)) by lra. rewrite <- (Rmult_1_l (IZR (2^(zz P-zz (v_ls V))))) at 2. now apply Rmult_le_compat_r. }
 exists (fun z s => Y mu (hr af bf) (y2 z) s),(hr a b+dur (v_hs V)),(hr af bf). split; auto. split. cbn [fst snd]. lra. split. lra. split; [|split; [|split; [|split]]].
 - pose proof (finc_ok P Sc HS HP mu cz Hcz iM N0 n10 m90 d60 Hn0 H90 H60 af bf _ c y0 (y2 o4) s0R E3 Hc2 (ex_ok P Sc HS HP (v_s V))) as Hy0. intro i. pose proof (fun q => arrB_ok P Sc HS HP (v_k V) _ y0 q Hy0) as Q.
   destruct i; cbn [tabF cF]; try (apply moins_ok; auto; now apply ex_ok). rewrite Rminus_0_r. apply Q.
 - intros z z' t Hz Hz' Ht. apply G1; auto.
 - intros z t t' Hz Ht Ht'. destruct (G2 z _ _ Hz (HsB t Ht) (HsB t' Ht')) as [Ts [g1 g2]]. exists Ts. split; auto. intro i. rewrite g2. ring.
 - intros z t Hz Ht. destruct (G3 z _ Hz (HsB t Ht)) as [g0 [g1 [g2 _]]]. destruct (HP2 z Hz) as [_ p1 p2 _ _ _ _ _ _ _ _ _ c20 _ _ _]. split; auto. split; auto. split; auto. split; auto. split; auto. intro A0. destruct (g2 A0) as [g3 g4]. split; auto.
   destruct (HB z Hz) as [_ [_ T3]]. destruct (A1 z [3%nat] Hz (ex_intro _ 3%nat (conj T3 eq_refl))) as [a1 a2]. destruct (A2 z (hr a b) (S6 mu (carte A z)) [3%nat] Hz a1 a2) as [a3 a4]. change [3%nat;v_k V] with ([3%nat]++[v_k V]). now apply arc_app with (y2 z).
 - intros z t Hz Ht. destruct (G3 z _ Hz (HsB t Ht)) as [g0 [g1 [_ [g98 gS]]]]. destruct (HB z Hz) as [_ [_ T3]]. destruct (A1 z [3%nat] Hz (ex_intro _ 3%nat (conj T3 eq_refl))) as [a1 a2]. destruct (A2 z (hr a b) (S6 mu (carte A z)) [3%nat] Hz a1 a2) as [[a3 [f [d [L [d1 [Sf [f0 [fT _]]]]]]]] _].
   set (T0 := hr a b+dur (v_hs V)) in *. set (h := hr af bf) in *. set (s := s0R+t*sg6) in *. assert (hs: 0<h*s) by now apply Rmult_lt_0_compat. assert (hs2: h*s<=9/8*h) by (rewrite (Rmult_comm h); apply Rmult_le_compat_r; lra). set (r := Rmin d (h/2)). assert (r0: 0<r /\ r<=d /\ r<=h/2) by (unfold r; split; [apply Rmin_pos; lra|split; [apply Rmin_l|apply Rmin_r]]).
   exists (fun u => if Rle_dec u T0 then f u else Y mu h (y2 z) ((u-T0)/h)),r. split. apply r0. split; [|split].
   + apply (colle_sol mu f (fun u => Y mu h (y2 z) ((u-T0)/h)) T0 (-r) (T0+h*s+r) r). apply r0. split; lra. eapply sol_inc; [| |exact Sf]; lra.
     pose proof (sol_dec mu _ _ _ T0 gS) as Q. eapply sol_inc; [| |exact Q]; lra. rewrite fT. replace ((T0-T0)/h) with 0 by (field; lra). symmetry. apply Y0.
   + destruct (Rle_dec 0 T0); auto. lra.
   + destruct (Rle_dec (T0+h*s) T0); [lra|]. f_equal. field. lra. Qed.
End V.
End Ok.
