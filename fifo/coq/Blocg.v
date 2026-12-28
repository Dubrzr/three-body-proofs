(* Feuille « bloc » pour les comptes (0,n2,n3), avec n2 = 0 ou 1 : toute la case est entree dans le bloc de la collision triple. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool Classical. From Bignums Require Import BigN BigZ. From Coquelicot Require Import Coquelicot.
Require Import Num Gen1 Gen2 Gen3 Gen4 Gen5 Prog Champ Poly Poly2 Pas Flot Ech Red Zeros Compte Val Point2 Repere Pasok Pasok2 Pasok3 Coupe Depart Arbre Loc Locok1 Locok2 Locok3 Bloc1 Bloc2 Bloc3 Bloc4 Bloc5 Bloc6 Bloc7 Evt Trans Exist Tub Tubok Feu Feuok Case Regles. Require Ham. Import ListNotations. Open Scope R_scope.
Definition btest (B:list (tm 2)) (V T tP:tm 2) : option bool :=
 let mu := mu DB in
 match signe (bol (nt 4 B)), invD DB V with Some t, Some iV =>
 let f := fun x => if t then x else tsc (-1) x in
 let a : t3 := (nt 0 B,mu V (nt 2 B),f (mu (mu V T) (nt 4 B))) in let b : t3 := (mu V (nt 1 B),nt 3 B,f (mu T (nt 5 B))) in
 let m := moy DB a in let bm := moy DB b in let u := @cst 2 Un in
 match signe (bol m), invD DB m with Some true, Some im =>
 let uu := m3 (fun x => tsu (mu x im) u) a in let ob := m3 (fun x => tsu x bm) b in
 let y := z3w (fun o u => cm DB qK (tsu o (cm DB qOm u))) ob uu in let z := z3w (fun o u => cm DB qK (tsu (cm DB qOp u) o)) ob uu in
 let e := mu (mu tP (mu iV iV)) (mu m m) in let '(y1,y2,y3) := y in
 if le16 y1 nRho && le16 y2 nRho && le16 y3 nRho && le16 (c3 z) nZm && le16 (red DB (prd DB) cd y z e) nZd && le16 e nE1 && BigZ.leb (10*ma (tsu bm (crat qBe))) Un && le16 (red DB (pr3 DB) c3 y z e) nZs then Some t else None
 | _,_ => None end | _,_ => None end.
Definition neg23 (B:list (tm 2)) : list (tm 2) := [nt 0 B;nt 1 B;tsc (-1) (nt 2 B);tsc (-1) (nt 3 B);nt 4 B;nt 5 B].
Definition blocN (n2 n3:nat) (s:etat 2) : bool := match regle1 s 0, regle1 s 1, regle1 s 2 with Some O, Some b, Some c => Nat.eqb b n2 && Nat.eqb c n3 && Nat.leb n2 1 && Nat.leb (n2+n3) 4 &&
 (let B := boite DB s in match btest (match n2 with O => B | _ => neg23 B end) (nth 0 (vt s) Poly.t0) (nth 1 (vt s) Poly.t0) (nt 2 (pa s)) with Some _ => true | None => false end) | _,_,_ => false end.
Definition kf2 (i:nat) := match i with 2|3 => (-1)%R | _ => 1%R end%nat.
Definition Fm (y:vec) : vec := ph kf2 (fun i => i) y.
Lemma FFm y : y 6%nat = 1 -> y 7%nat = 1 -> forall i, (i<9)%nat -> F (ph kf2 (fun i => i) y) i = kf2 i*F y i/1.
Proof. intros Y6 Y7 i Hi. rewrite !Ham.F_h; auto; try (unfold ph; cbn [kf2]; lra). unfold ph. cas i 9%nat; try lia; cbn [kf2 Ham.Fh]; Ham.hd; field. Qed.
Lemma FmFm y : eq9 (Fm (Fm y)) y. Proof. intros i Hi. unfold Fm,ph. cas i 9%nat; try lia; cbn [kf2]; ring. Qed.
Lemma kq2 q : (q<3)%nat -> kf2 (2*q)%nat<>0 /\ (2*q = 2*q)%nat /\ (q<3)%nat. Proof. intro Hq. split; auto. cas q 3%nat; try lia; cbn [Nat.mul Nat.add kf2]; lra. Qed.
Lemma Ev_Fm dec x N : x 6%nat = 1 -> x 7%nat = 1 -> Ev dec (Fm x) N -> Ev dec x N.
Proof. intros X6 X7 H. apply (Ev_eq _ _ _ _ (FmFm x)). apply (Ev_ph kf2 (fun i => i) 1 (fun q => q) 1 1) with (dec := dec) (N := N); auto; try lra. apply FFm. exact kq2. unfold Fm,ph. cbn [kf2]. lra. unfold Fm,ph. cbn [kf2]. lra. Qed.
Lemma Inf_Fm x N : x 6%nat = 1 -> x 7%nat = 1 -> Inf_ (Fm x) N -> Inf_ x N.
Proof. intros X6 X7 H. apply (Inf_eq _ _ _ (FmFm x)). apply (Inf_ph kf2 (fun i => i) 1 (fun q => q) 1 1) with (N := N); auto; try lra. apply FFm. exact kq2. unfold Fm,ph. cbn [kf2]. lra. unfold Fm,ph. cbn [kf2]. lra. Qed.
Section Uv.
Variable X:nat->R. Hypothesis HX : forall i, Rabs (X i)<=1.
Notation dans := (Poly2.dans (n:=2) X). Notation d3 := (Locok1.d3 (n:=2) X).
Let d_ad := Poly2.d_ad X (n:=2). Let d_su := Poly2.d_su X (n:=2). Let d_eq := Poly2.d_eq X (n:=2). Let d_un := Depart.d_un X (n:=2). Let d_mu := Locok1.d_mu X HX (n:=2). Let d_cm := Locok1.d_cm X HX (n:=2). Let mone := Locok2.mone X (n:=2).
Lemma btest_ok (x:vec) V T B tV tT tP t0 : (forall i, (i<6)%nat -> dans (x i) (nt i B)) -> dans V tV -> dans T tT -> dans (x 8%nat) tP -> 0<V -> 0<T -> 0<=x 8%nat -> Kx (Red V T x) = 0 -> btest B tV tT tP = Some t0 -> InB (fl t0 (Red V T x)).
Proof. intros HB HV HT HP V0 T0 X8 HK E. unfold btest in E.
destruct (signe (bol (nt 4 B))) as [t|] eqn:Es; [|discriminate]. destruct (invD DB tV) as [iV|] eqn:Ei; [|discriminate]. destruct (Locok1.invD_ok X HX _ _ _ _ HV Ei) as [_ HiV]. clear Ei.
 set (y := fl t (Red V T x)). set (rf := fun z:R => if t then z else -z).
 assert (Hf: forall v z, dans v z -> dans (rf v) (if t then z else tsc (-1) z)). { intros v z H. unfold rf. destruct t; auto. }
 assert (Y: y 0%nat = x 0%nat /\ y 1%nat = V*x 1%nat /\ y 2%nat = V*x 2%nat /\ y 3%nat = x 3%nat /\ y 4%nat = rf (V*T*x 4%nat) /\ y 5%nat = rf (T*x 5%nat) /\ y 6%nat = 1 /\ y 7%nat = 1 /\ y 8%nat = x 8%nat/V^2).
 { unfold y,fl,rf. destruct t; [repeat split; reflexivity|]. unfold Fl,ph. cbn [kf Red]. repeat split; ring. } destruct Y as [Y0 [Y1 [Y2 [Y3 [Y4 [Y5 [Y6 [Y7 Y8]]]]]]]].
 pose proof (HB 0%nat ltac:(lia)) as B0. pose proof (HB 1%nat ltac:(lia)) as B1. pose proof (HB 2%nat ltac:(lia)) as B2. pose proof (HB 3%nat ltac:(lia)) as B3. pose proof (HB 4%nat ltac:(lia)) as B4. pose proof (HB 5%nat ltac:(lia)) as B5.
 set (ta := (nt 0 B,mu DB tV (nt 2 B),if t then mu DB (mu DB tV tT) (nt 4 B) else tsc (-1) (mu DB (mu DB tV tT) (nt 4 B)))) in *. set (tb := (mu DB tV (nt 1 B),nt 3 B,if t then mu DB tT (nt 5 B) else tsc (-1) (mu DB tT (nt 5 B)))) in *.
 assert (HA: d3 (y 0%nat) (y 2%nat) (y 4%nat) ta). { rewrite Y0,Y2,Y4. unfold ta. split; [exact B0|split; [now apply d_mu|]]. apply Hf. apply d_mu; auto. }
 assert (HBb: d3 (y 1%nat) (y 3%nat) (y 5%nat) tb). { rewrite Y1,Y3,Y5. unfold tb. split; [now apply d_mu|split; [exact B3|]]. apply Hf. now apply d_mu. } clearbody ta tb.
 pose proof (Locok1.d_moy X HX DB _ _ _ _ HA) as Hm. pose proof (Locok1.d_moy X HX DB _ _ _ _ HBb) as Hbm. fold (mu_ y) in Hm. fold (bb y) in Hbm. set (m := moy DB ta) in *. set (bm := moy DB tb) in *. clearbody m bm.
 destruct (signe (bol m)) as [[|]|] eqn:Em; try discriminate. pose proof (signe_ok _ _ _ (bol_ok X _ _ HX Hm) Em) as Mp. cbn in Mp. destruct (invD DB m) as [im|] eqn:Ei; [|discriminate]. destruct (Locok1.invD_ok X HX _ _ _ _ Hm Ei) as [_ Him]. clear Ei Em.
 set (N := Nm y). assert (N1: forall k, (k<3)%nat -> N (2*k)%nat = y (2*k)%nat*/mu_ y) by (intros k Hk; unfold N,Nm; cas k 3%nat; try lia; cbn [Nat.mul Nat.add Sl]; ring). assert (N2: forall k, (k<3)%nat -> N (2*k+1)%nat = y (2*k+1)%nat) by (intros k Hk; unfold N,Nm; cas k 3%nat; try lia; reflexivity).
 assert (Eb: bb N = bb y) by (unfold bb,N,Nm; cbn [Sl]; reflexivity).
 destruct ta as [[a1 a2] a3]. destruct tb as [[b1 b2] b3]. destruct HA as [A1 [A2 A3]]. destruct HBb as [C1 [C2 C3]]. cbn [Loc.m3 z3w] in E.
 set (ty1 := cm DB qK (tsu (tsu b1 bm) (cm DB qOm (tsu (mu DB a1 im) (cst Un))))) in *. set (ty2 := cm DB qK (tsu (tsu b2 bm) (cm DB qOm (tsu (mu DB a2 im) (cst Un))))) in *. set (ty3 := cm DB qK (tsu (tsu b3 bm) (cm DB qOm (tsu (mu DB a3 im) (cst Un))))) in *.
 set (tz := (cm DB qK (tsu (cm DB qOp (tsu (mu DB a1 im) (cst Un))) (tsu b1 bm)),cm DB qK (tsu (cm DB qOp (tsu (mu DB a2 im) (cst Un))) (tsu b2 bm)),cm DB qK (tsu (cm DB qOp (tsu (mu DB a3 im) (cst Un))) (tsu b3 bm)))) in *.
 assert (Hu: forall k a, (k<3)%nat -> dans (y (2*k)%nat) a -> dans (uu N k) (tsu (mu DB a im) (cst Un))). { intros k a Hk H. unfold uu. rewrite N1 by auto. apply d_su; [now apply d_mu|exact d_un]. }
 assert (Ho: forall k b, (k<3)%nat -> dans (y (2*k+1)%nat) b -> dans (ob N k) (tsu b bm)). { intros k b Hk H. unfold ob. rewrite N2,Eb by auto. now apply d_su. }
 assert (Hy: Locok1.d3 X (yy N 0) (yy N 1) (yy N 2) (ty1,ty2,ty3)). { unfold ty1,ty2,ty3,yy. split; [|split]; (apply d_cm; [reflexivity|]; apply d_su; [apply Ho; [lia|assumption]|apply d_cm; [reflexivity|apply Hu; [lia|assumption]]]). }
 assert (Hz: Locok1.d3 X (zc N 0) (zc N 1) (zc N 2) tz). { unfold tz,zc. split; [|split]; (apply d_cm; [reflexivity|]; apply d_su; [apply d_cm; [reflexivity|apply Hu; [lia|assumption]]|apply Ho; [lia|assumption]]). } clearbody ty1 ty2 ty3 tz.
 assert (He: dans (N 8%nat) (mu DB (mu DB tP (mu DB iV iV)) (mu DB m m))). { eapply d_eq. apply d_mu; [apply d_mu; [exact HP|apply d_mu; exact HiV]|apply d_mu; exact Hm]. unfold N,Nm. cbn [Sl]. rewrite Y8. field. split; lra. }
 set (te := mu DB (mu DB tP (mu DB iV iV)) (mu DB m m)) in *. clearbody te.
 match type of E with (if ?c then _ else _) = _ => destruct c eqn:Ec; [|discriminate] end. injection E as <-. rename Ec into E. repeat (apply andb_prop in E; let K := fresh "K" in destruct E as [E K]). pose proof Hy as Hy'. destruct Hy' as [Hy1 [Hy2 Hy3]].
 fold y. split. exact Mp. assert (Mn: mu_ y<>0) by lra. split.
 - constructor.
  + pose proof (N1 0%nat ltac:(lia)) as Q0. pose proof (N1 1%nat ltac:(lia)) as Q1. pose proof (N1 2%nat ltac:(lia)) as Q2. cbn [Nat.mul Nat.add] in Q0,Q1,Q2. fold N. rewrite Q0,Q1,Q2. assert (Es3: y 0%nat+y 2%nat+y 4%nat = 3*mu_ y) by (unfold mu_; field). replace (y 0%nat*/mu_ y+y 2%nat*/mu_ y+y 4%nat*/mu_ y) with ((y 0%nat+y 2%nat+y 4%nat)*/mu_ y) by ring. rewrite Es3. field. exact Mn.
  + exact Y6. + exact Y7.
  + intros j Hj. fold N. cas j 3%nat; try lia; eapply (le16_ok X HX); eassumption.
  + fold N. eapply (le16_ok X HX); [|eassumption]. destruct tz as [[z1 z2] z3]. exact (proj2 (proj2 Hz)).
  + fold N. eapply (le16_ok X HX); [|eassumption]. exact (red_ok X HX DB pd cd_ (prd DB) cd (prd_ok X HX DB) (cd_ok X) _ _ _ _ _ _ Hy Hz He).
  + fold N. split. unfold N,Nm. cbn [Sl]. rewrite Y8. unfold Rdiv. apply Rmult_le_pos. apply Rmult_le_pos; auto. apply Rlt_le,Rinv_0_lt_compat. now apply pow_lt. apply Rlt_le,Rinv_0_lt_compat. apply pow_lt. now apply Rinv_0_lt_compat. eapply Rle_trans; [apply Rle_abs|]. eapply (le16_ok X HX); eassumption.
  + fold N. rewrite Eb. match goal with K:BigZ.leb (10*_) Un = true |- _ => apply zle in K; rewrite zmul,Un_ok in K; change (iz 10%bigZ) with 10 in K; pose proof (Pasok.ma_ok X HX _ _ (d_su _ _ _ _ Hbm (Locok1.d_crat X qBe eq_refl))) as K9 end. pose proof u1p as U. apply Rmult_le_reg_r with u1; lra.
  + unfold N,Nm. rewrite Kx_Sl by (now apply Rinv_neq_0_compat). replace (Kx y) with 0. ring. rewrite <- HK. unfold y,fl. destruct t; auto. unfold Kx,Fl,ph. cbn [kf]. Ham.hd. ring.
 - fold N. eapply (le16_ok X HX); [|eassumption]. exact (red_ok X HX DB p3 c3_ (pr3 DB) c3 (pr3_ok X HX DB) (c3_ok X) _ _ _ _ _ _ Hy Hz He). Qed.
End Uv.
Section Bl.
Variables V T : R. Hypotheses (V0:0<V)(T0:0<T).
Lemma Red_Fm x : eq9 (Red V T (Fm x)) (Fm (Red V T x)). Proof. intros i Hi. unfold Fm,ph. cas i 9%nat; try lia; cbn [Red kf2]; try ring; field; lra. Qed.
Lemma Kx_Fm x : Kx (Fm x) = Kx x. Proof. unfold Kx,Fm,ph. cbn [kf2]. Ham.hd. ring. Qed.
Lemma blocN_ok X n2 n3 s x : (forall i, Rabs (X i)<=1) -> formeE s -> point X s x -> vtok V T X s -> 0<=x 8%nat -> Kx (Red V T x) = 0 -> blocN n2 n3 s = true ->
 exists t, tot (ns s) x 0 = 0%nat /\ tot (ns s) x 1 = n2 /\ tot (ns s) x 2 = n3 /\ (n2<=1)%nat /\ (n2+n3<=4)%nat /\ InB (fl t (Red V T (match n2 with O => x | _ => Fm x end))).
Proof. intros HX F Px Hvt X8 HK E. unfold blocN in E. destruct (regle1 s 0) as [[|]|] eqn:R0; try discriminate. destruct (regle1 s 1) as [b|] eqn:R1; [|discriminate]. destruct (regle1 s 2) as [c|] eqn:R2; [|discriminate].
 apply (regle1_ok X HX s x) in R0,R1,R2; auto; try lia. cbv zeta in E. apply andb_prop in E. destruct E as [E Et]. apply andb_prop in E. destruct E as [E E4]. apply andb_prop in E. destruct E as [E E3]. apply andb_prop in E. destruct E as [E1 E2]. apply Nat.eqb_eq in E1,E2. apply Nat.leb_le in E3,E4. subst b c.
 set (B := boite DB s) in *. assert (HB: forall i, (i<6)%nat -> Poly2.dans (n:=2) X (x i) (nt i B)). { intros i Hi. destruct F as [LP [Lpa [LB [Lr Ln]]]]. destruct Px as [c0 [w [Hc [Hw [Hx Hp]]]]]. set (c9 := fun i => if Nat.ltb i 6 then c0 i else x i). unfold nt,B. apply (boite_ok X HX s c0 x w LP Lpa LB Lr Hc Hw Hx DB i Hi). }
 clearbody B. destruct Hvt as [_ [HV HT]]. assert (HP: Poly2.dans (n:=2) X (x 8%nat) (nt 2 (pa s))). { destruct Px as [c0 [w [_ [_ [_ Hp]]]]]. exact (Hp 2%nat ltac:(lia)). }
 destruct (btest _ _ _ _) as [t|] eqn:Eb; [|discriminate]. exists t. do 5 (split; [first [assumption|symmetry; assumption]|]).
 destruct n2 as [|n2]. exact (btest_ok X HX x V T B _ _ _ t HB HV HT HP V0 T0 X8 HK Eb).
 apply (btest_ok X HX (Fm x) V T (neg23 B) (nth 0 (vt s) Poly.t0) (nth 1 (vt s) Poly.t0) (nt 2 (pa s)) t); auto.
 - intros i Hi. pose proof (HB i Hi) as K. unfold Fm,ph. cas i 6%nat; try lia; cbn [kf2]; unfold neg23,nt; cbn [nth]; first [eapply (Poly2.d_eq X (n:=2)); [exact K|ring]|eapply (Poly2.d_eq X (n:=2)); [apply (Locok2.mone X (n:=2)); exact K|ring]].
 - unfold Fm,ph. cbn [kf2]. eapply (Poly2.d_eq X (n:=2)); [exact HP|ring].
 - unfold Fm,ph. cbn [kf2]. lra.
 - rewrite (Kx_ext _ _ (Red_Fm x)),Kx_Fm. exact HK. Qed.
End Bl.
