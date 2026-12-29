(* Feuille « bloc » : justesse du test, et conclusion. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool Classical. From Bignums Require Import BigN BigZ. From Coquelicot Require Import Coquelicot.
Require Import Num Gen1 Gen2 Gen3 Gen4 Gen5 Prog Champ Poly Poly2 Pas Flot Ech Red Zeros Compte Val Point2 Repere Pasok Pasok2 Pasok3 Coupe Depart Arbre Loc Locok1 Locok2 Locok3 Bloc1 Bloc2 Bloc3 Bloc4 Bloc5 Bloc6 Bloc7 Evt Trans Exist Tub Tubok Feu. Require Ham. Import ListNotations. Open Scope R_scope.
Section Uv.
Variable X:nat->R. Hypothesis HX : forall i, Rabs (X i)<=1.
Notation dans := (Poly2.dans (n:=2) X). Notation d3 := (Locok1.d3 (n:=2) X).
Let d_ad := Poly2.d_ad X (n:=2). Let d_su := Poly2.d_su X (n:=2). Let d_eq := Poly2.d_eq X (n:=2). Let d_un := Depart.d_un X (n:=2). Let d_mu := Locok1.d_mu X HX (n:=2). Let d_cm := Locok1.d_cm X HX (n:=2). Let mone := Locok2.mone X (n:=2).
Lemma le16_ok v x z : dans v x -> le16 x z = true -> Rabs v<=s16 z.
Proof. intros H E. unfold le16 in E. apply zle in E. pose proof (Pasok.ma_ok X HX _ _ H) as K. rewrite iz_u16 in E. fold (s16 z) in E. pose proof u1p. apply Rmult_le_reg_r with u1; lra. Qed.
Definition fl (t:bool) (y:vec) := if t then y else Fl y.
Lemma bloct_ok s x V T : formeE s -> point X s x -> vtok V T X s -> 0<V -> 0<T -> x 6%nat = V*V -> x 7%nat = T*T -> 0<=x 8%nat -> Kx (Red V T x) = 0 -> bloct s = true ->
 exists c t, (c<=2)%nat /\ tot (ns s) x 0 = 0%nat /\ tot (ns s) x 1 = 0%nat /\ tot (ns s) x 2 = c /\ InB (fl t (Red V T x)).
Proof. intros F Px Hvt V0 T0 X6 X7 X8 HK E. unfold bloct in E.
 destruct (regle1 s 0) as [[|]|] eqn:R0; try discriminate. destruct (regle1 s 1) as [[|]|] eqn:R1; try discriminate. destruct (regle1 s 2) as [c|] eqn:R2; [|discriminate].
 apply (regle1_ok X HX s x) in R0,R1,R2; auto; try lia. apply andb_prop in E. destruct E as [Ec E]. apply Nat.leb_le in Ec. cbv zeta in E. set (B := boite DB s) in *.
 assert (HB: forall i, (i<6)%nat -> dans (x i) (nt i B)). { intros i Hi. destruct F as [LP [Lpa [LB [Lr Ln]]]]. destruct Px as [c0 [w [Hc [Hw [Hx Hp]]]]]. set (c9 := fun i => if Nat.ltb i 6 then c0 i else x i). unfold nt,B. apply (boite_ok X HX s c0 x w LP Lpa LB Lr Hc Hw Hx DB i Hi). }
 clearbody B. destruct Hvt as [_ [HV HT]]. set (tV := nth 0 (vt s) Poly.t0) in *. set (tT := nth 1 (vt s) Poly.t0) in *. clearbody tV tT. assert (HP: dans (x 8%nat) (nt 2 (pa s))). { destruct Px as [c0 [w [_ [_ [_ Hp]]]]]. exact (Hp 2%nat ltac:(lia)). } set (tP := nt 2 (pa s)) in *. clearbody tP.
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
 repeat (apply andb_prop in E; let K := fresh "K" in destruct E as [E K]). pose proof Hy as Hy'. destruct Hy' as [Hy1 [Hy2 Hy3]].
 exists c,t. split; auto. split; auto. split; auto. split; auto. fold y. split. exact Mp. assert (Mn: mu_ y<>0) by lra. split.
 - constructor.
  + pose proof (N1 0%nat ltac:(lia)) as Q0. pose proof (N1 1%nat ltac:(lia)) as Q1. pose proof (N1 2%nat ltac:(lia)) as Q2. cbn [Nat.mul Nat.add] in Q0,Q1,Q2. fold N. rewrite Q0,Q1,Q2. assert (Es3: y 0%nat+y 2%nat+y 4%nat = 3*mu_ y) by (unfold mu_; field). replace (y 0%nat*/mu_ y+y 2%nat*/mu_ y+y 4%nat*/mu_ y) with ((y 0%nat+y 2%nat+y 4%nat)*/mu_ y) by ring. rewrite Es3. field. exact Mn.
  + exact Y6. + exact Y7.
  + intros j Hj. fold N. cas j 3%nat; try lia; eapply le16_ok; eassumption.
  + fold N. eapply le16_ok; [|eassumption]. destruct tz as [[z1 z2] z3]. exact (proj2 (proj2 Hz)).
  + fold N. eapply le16_ok; [|eassumption]. exact (red_ok X HX DB pd cd_ (prd DB) cd (prd_ok X HX DB) (cd_ok X) _ _ _ _ _ _ Hy Hz He).
  + fold N. split. unfold N,Nm. cbn [Sl]. rewrite Y8. unfold Rdiv. apply Rmult_le_pos. apply Rmult_le_pos; auto. apply Rlt_le,Rinv_0_lt_compat. now apply pow_lt. apply Rlt_le,Rinv_0_lt_compat. apply pow_lt. now apply Rinv_0_lt_compat. eapply Rle_trans; [apply Rle_abs|]. eapply le16_ok; eassumption.
  + fold N. rewrite Eb. match goal with K:BigZ.leb (10*_) Un = true |- _ => apply zle in K; rewrite zmul,Un_ok in K; change (iz 10%bigZ) with 10 in K; pose proof (Pasok.ma_ok X HX _ _ (d_su _ _ _ _ Hbm (Locok1.d_crat X qBe eq_refl))) as K9 end. pose proof u1p as U. apply Rmult_le_reg_r with u1; lra.
  + unfold N,Nm. rewrite Kx_Sl by (now apply Rinv_neq_0_compat). replace (Kx y) with 0. ring. rewrite <- HK. unfold y,fl. destruct t; auto. unfold Kx,Fl,ph. cbn [kf]. Ham.hd. ring.
 - fold N. eapply le16_ok; [|eassumption]. exact (red_ok X HX DB p3 c3_ (pr3 DB) c3 (pr3_ok X HX DB) (c3_ok X) _ _ _ _ _ _ Hy Hz He). Qed.
End Uv.
