(* Le meme mouvement, au temps physique : une equation polynomiale en huit variables. Positions et vitesses sont analytiques en les parametres du depart. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool. From Coquelicot Require Import Coquelicot.
Require Import Gen1 Gen2 Gen5 Flot Outils Topo1 Phy Loin Orb Depart Passage Fen Chemin3 Horloge Fates Final20 Rat Machine Arc Serie Ana Flotana. Import ListNotations.
Open Scope Z_scope.
Definition pt : list op := [Mu 6 6; Mu 0 7; Mu 9 9; Mu 0 10; Fa (2) 2; Ad 0 1; Mu 6 0; Fa (-1) 0; Mu 9 2; Fa (-1) 0; Mu 14 6; Fa (-3) 0; Mu 12 14; Mu 14 16; Ad 1 0; Mu 13 0; Fa (-4) 0; Mu 21 22; Ad 3 0; Mu 15 0; Fa (-1) 0].
Definition ot : list nat := [23; 24; 13; 11; 26; 9; 4; 0]%nat.
Open Scope R_scope.
Definition ou := fun i => nth i ot 0%nat.
Lemma ok_t : okpb 8 pt = true /\ forallb (fun o => Nat.ltb o (length pt+8)) ot = true /\ length ot = 8%nat /\ forallb puro pt = true. Proof. repeat split; vm_compute; reflexivity. Qed.
Lemma Opt : okp 8 pt. Proof. apply okpb_ok,ok_t. Qed. Lemma Put : forallb puro pt = true. Proof. apply ok_t. Qed.
Lemma Oot i : (i<8)%nat -> (ou i<length pt+8)%nat. Proof. intro Hi. destruct ok_t as [_ [Oo [Lo _]]]. rewrite forallb_forall in Oo. apply Nat.ltb_lt,Oo,nth_In. lia. Qed.
Definition k3t (x:vec) := x 7%nat*x 7%nat*x 7%nat. Definition u3t (x:vec) := x 6%nat*x 6%nat*x 6%nat. Definition mm (x:vec) := x 0%nat*x 2%nat+x 1%nat*x 3%nat.
Definition Ft (x:vec) (i:nat) : R := match i with
 | 0%nat => x 2%nat | 1%nat => x 3%nat | 2%nat => facR (-1) (x 0%nat*(facR 2 (u3t x)+k3t x)) | 3%nat => facR (-1) (x 1%nat*(facR 2 (u3t x)+k3t x)) | 4%nat => x 5%nat
 | 5%nat => facR (-3) (x 4%nat*k3t x) | 6%nat => facR (-4) (u3t x*mm x) | 7%nat => facR (-1) (k3t x*(mm x+x 4%nat*x 5%nat)) | _ => 0 end.
Lemma ch_F x i : (i<8)%nat -> ch pt ou x i = Ft x i. Proof. revert i. apply c8; reflexivity. Qed.
Section P.
Variable x : vec. Hypothesis I : Inv x. Hypothesis X7 : x 7%nat = 0.
Definition ph (t:R) : vec := let E := ec x t in fun i => match i with
 | 0%nat => cr x E*cos (cth x E) | 1%nat => cr x E*sin (cth x E) | 2%nat => (cp_ x E*cos (cth x E)-cu x E*sin (cth x E))/2 | 3%nat => (cp_ x E*sin (cth x E)+cu x E*cos (cth x E))/2
 | 4%nat => cz x E | 5%nat => cw x E/2 | 6%nat => cu x E/2 | 7%nat => ck x E | _ => 0 end.
Notation dt := (dt_ x I X7).
Lemma ph_sv A B : sv 8 pt ou ph A B.
Proof. intros t _ i Hi. rewrite ch_F by auto. set (E := ec x t). destruct (Iv_ x I E) as [Eu [r0 [k0 _]]]. assert (Uu: cu x E = /cr x E) by (apply Rmult_eq_reg_l with (cr x E); [rewrite Rinv_r by lra; exact Eu|lra]). pose proof (cs1 (cth x E)) as C.
 assert (Mm: mm (ph t) = cr x E*cp_ x E/2). { unfold mm,ph. fold E. cbv zeta. transitivity (cr x E*cp_ x E/2*(cos (cth x E)*cos (cth x E)+sin (cth x E)*sin (cth x E))). field. rewrite C. ring. }
 pose proof (dt (fun E => cr x E*cos (cth x E)) (fun E => 2*cr x E*cp_ x E*cos (cth x E)-cr x E*sin (cth x E)*(2*cu x E)) t) as A0. pose proof (dt (fun E => cr x E*sin (cth x E)) (fun E => 2*cr x E*cp_ x E*sin (cth x E)+cr x E*cos (cth x E)*(2*cu x E)) t) as A1.
 pose proof (dt (cz x) (fun E => 2*cr x E*cw x E) t (Dcz x I)) as A2. pose proof (dt (fun E => cw x E/2) (fun E => -12*cr x E*cz x E*ck x E^3) t) as A3. pose proof (dt (fun E => cu x E/2) (fun E => -cp_ x E*cu x E) t) as A6. pose proof (dt (ck x) (fun E => -2*cr x E*ck x E^3*(cr x E*cp_ x E+cz x E*cw x E)) t (Dck x I)) as A7.
 pose proof (dt (fun E => (cp_ x E*cos (cth x E)-cu x E*sin (cth x E))/2) (fun E => -(cu x E+4*cr x E^2*ck x E^3)*cos (cth x E)) t) as A4. pose proof (dt (fun E => (cp_ x E*sin (cth x E)+cu x E*cos (cth x E))/2) (fun E => -(cu x E+4*cr x E^2*ck x E^3)*sin (cth x E)) t) as A5.
 specialize (A0 ltac:(intro s; pose proof (Dcr x I s) as D1; pose proof (Dcth x I s) as D2; dv; ring)). specialize (A1 ltac:(intro s; pose proof (Dcr x I s) as D1; pose proof (Dcth x I s) as D2; dv; ring)). specialize (A3 ltac:(intro s; pose proof (Dcw x I s) as D1; dv; field)). specialize (A6 ltac:(intro s; pose proof (Dcu x I s) as D1; dv; field)).
 specialize (A4 ltac:(intro s; pose proof (Dcp x I s) as D1; pose proof (Dcth x I s) as D2; pose proof (Dcu x I s) as D3; dv; field)). specialize (A5 ltac:(intro s; pose proof (Dcp x I s) as D1; pose proof (Dcth x I s) as D2; pose proof (Dcu x I s) as D3; dv; field)).
 cbv beta in A0,A1,A2,A3,A4,A5,A6,A7. fold E in A0,A1,A2,A3,A4,A5,A6,A7. revert i Hi. apply c8; unfold Ft; rewrite ?Mm; unfold ph,u3t,k3t,facR; cbv zeta; fold E.
 - evar_last. exact A0. field. lra. - evar_last. exact A1. field. lra. - evar_last. exact A4. rewrite Uu. field. lra. - evar_last. exact A5. rewrite Uu. field. lra. - evar_last. exact A2. field. lra. - evar_last. exact A3. field. lra. - evar_last. exact A6. rewrite Uu. field. lra. - evar_last. exact A7. field. lra. Qed.
Lemma ph_b T : exists A, forall t i, Rabs t<=T -> (i<8)%nat -> Rabs (ph t i)<=A.
Proof. exists (100+Rabs (x 2%nat)+1800*Rabs T). intros t i Ht Hi. set (E := ec x t). destruct (Bn_ x I E) as [B1 [B2 [B3 [B4 B5]]]]. pose proof (COS_bound (cth x E)) as C1. pose proof (SIN_bound (cth x E)) as C2. pose proof (Rabs_pos (x 2%nat)). pose proof (Rle_abs T). pose proof (Rabs_pos T).
 assert (Z: Rabs (cz x E)<=Rabs (x 2%nat)+1800*Rabs T). { assert (Z0: cz x 0 = x 2%nat) by (exact (mv_0 x I 2%nat ltac:(lia))). assert (Eb: Rabs E<=5/2*Rabs T). { unfold E. pose proof (ec_0 x I X7) as E0. pose proof (Rabs_pos t). destruct (Rle_dec 0 t). pose proof (ec_mon x I X7 0 t ltac:(lra)) as Q. rewrite E0 in Q. rewrite (Rabs_right t) in Ht by lra. apply Rabs_le. lra. pose proof (ec_mon x I X7 t 0 ltac:(lra)) as Q. rewrite E0 in Q. rewrite (Rabs_left t) in Ht by lra. apply Rabs_le. lra. }
   assert (L: Rabs (cz x E-cz x 0)<=720*Rabs E). { destruct (Rle_dec 0 E). pose proof (Absence.z_lip x 0 E I ltac:(lra)). rewrite (Rabs_right E) by lra. apply Rabs_le. lra. pose proof (Absence.z_lip x E 0 I ltac:(lra)). rewrite (Rabs_left E) by lra. apply Rabs_le. lra. }
   rewrite <- Z0. replace (cz x E) with (cz x 0+(cz x E-cz x 0)) by ring. eapply Rle_trans; [apply Rabs_triang|]. lra. }
 assert (Pr: forall a b M, 0<=M -> -M<=a<=M -> -1<=b<=1 -> -M<=a*b<=M) by (intros a b M M0 Ha Hb; split; nra).
 pose proof (Pr (cr x E) (cos (cth x E)) 40 ltac:(lra) ltac:(lra) C1). pose proof (Pr (cr x E) (sin (cth x E)) 40 ltac:(lra) ltac:(lra) C2). pose proof (Pr (cp_ x E) (cos (cth x E)) 5 ltac:(lra) ltac:(lra) C1). pose proof (Pr (cp_ x E) (sin (cth x E)) 5 ltac:(lra) ltac:(lra) C2). pose proof (Pr (cu x E) (cos (cth x E)) 10 ltac:(lra) ltac:(lra) C1). pose proof (Pr (cu x E) (sin (cth x E)) 10 ltac:(lra) ltac:(lra) C2).
 revert i Hi. apply c8; unfold ph; cbv zeta; fold E; try (apply Rabs_le; lra). lra. Qed.
Lemma ph_0 : ph 0 0%nat = x 0%nat*cos (x 6%nat) /\ ph 0 1%nat = x 0%nat*sin (x 6%nat) /\ ph 0 2%nat = (x 1%nat*cos (x 6%nat)-x 4%nat*sin (x 6%nat))/2 /\ ph 0 3%nat = (x 1%nat*sin (x 6%nat)+x 4%nat*cos (x 6%nat))/2 /\ ph 0 4%nat = x 2%nat /\ ph 0 5%nat = x 3%nat/2 /\ ph 0 6%nat = x 4%nat/2 /\ ph 0 7%nat = x 5%nat.
Proof. unfold ph. rewrite (ec_0 x I X7). cbv zeta. assert (V: forall i, (i<8)%nat -> mv x 0 i = x i) by (intros i Hi; now apply mv_0). unfold cr,cp_,cz,cw,cu,ck,cth. rewrite !V by lia. repeat split. Qed.
End P.
Lemma pe_ana P x y s0 : x<=s0<=y -> Ana (pe P) x y s0.
Proof. intro Hs. induction P as [|a P IH]; cbn [pe]. apply ana_c. apply (ana_p (fun _ => a) (fun s => s*pe P s)); auto. apply ana_c. apply (ana_m (fun s => s) (pe P)); auto. apply ana_id. Qed.
Lemma rat_ana f x y s0 : x<=s0<=y -> Rat f x y -> Ana f x y s0.
Proof. intros Hs [P [Q E]]. apply (ana_ext (fun s => pe P s*/pe Q s)). intros s Hx. now apply E. apply (ana_m (pe P) (fun s => /pe Q s)); auto. now apply pe_ana. apply ana_inv; auto. now apply E. now apply pe_ana. Qed.
Notation xs s := (Dep r0 (gp1 s)).
Theorem ph_ana x y s0 tau : 0<=x -> y<=1 -> x<=s0<=y -> Ana tau x y s0 -> forall i, (i<8)%nat -> Ana (fun s => ph (xs s) (tau s) i) x y s0.
Proof. intros X0 Y1 Hs At. assert (Is: forall s, Inv (xs s)) by (intro s; apply Inv_Dep,chem1). apply (flot_ana 8 pt ou Opt Oot Put (fun s => ph (xs s)) x y s0 Hs); auto.
 - intros s _ A B. apply ph_sv; auto. - assert (Sc: forall c f, Ana f x y s0 -> Ana (fun s => c*f s) x y s0) by (intros c f H; apply (ana_m (fun _ => c) f); auto; apply ana_c). assert (Rg: Ana gp1 x y s0) by (apply rat_ana; auto; apply (rat_inc _ 0 1); auto; apply rat_gp). assert (Rw: Ana (fun s => sqrt (6*Hw r0 (gp1 s))) x y s0) by (apply rat_ana; auto; apply (rat_inc _ 0 1); auto; apply rat_w).
   assert (P0: forall s, _) by (intro s; exact (ph_0 (xs s) (Is s) eq_refl)). cbn [Dep] in P0. rewrite cos_0,sin_0 in P0 || idtac.
   apply c8; [apply (ana_ext (fun _ => r0))|apply (ana_ext (fun _ => 0))|apply (ana_ext (fun s => /2*gp1 s))|apply (ana_ext (fun _ => /r0/2))|apply (ana_ext (fun _ => -142))|apply (ana_ext (fun s => /2*sqrt (6*Hw r0 (gp1 s))))|apply (ana_ext (fun _ => /r0/2))|apply (ana_ext (fun _ => /sqrt (r0^2+142^2)))]; try apply ana_c; try (apply Sc; assumption); intros s _; destruct (P0 s) as [Q0 [Q1 [Q2 [Q3 [Q4 [Q5 [Q6 Q7]]]]]]]; rewrite ?Q0,?Q1,?Q2,?Q3,?Q4,?Q5,?Q6,?Q7,?cos_0,?sin_0; unfold Rdiv; ring.
 - intro T. exact (ph_b (xs s0) (Is s0) eq_refl T). Qed.
Theorem obs_ana x y s0 tau i j : 0<=x -> y<=1 -> x<=s0<=y -> Ana tau x y s0 -> Ana (fun s => pos (mvt s) i (tau s) j) x y s0 /\ Ana (fun s => vel (mvt s) i (tau s) j) x y s0.
Proof. intros X0 Y1 Hs At. pose proof (ph_ana x y s0 tau X0 Y1 Hs At) as H. assert (Sc: forall c f, Ana f x y s0 -> Ana (fun s => c*f s) x y s0) by (intros c f K; apply (ana_m (fun _ => c) f); auto; apply ana_c).
 assert (Go: forall c k f, (k<8)%nat -> (forall s, f s = c*ph (xs s) (tau s) k) -> Ana f x y s0) by (intros c k f Hk E; apply (ana_ext (fun s => c*ph (xs s) (tau s) k)); auto). assert (Z: forall f:R->R, (forall s, f s = 0) -> Ana f x y s0) by (intros f E; apply (ana_ext (fun _ => 0)); auto; apply ana_c).
 split; (destruct i as [|[|[|i]]]; destruct j as [|[|[|j]]]; try (apply Z; reflexivity)).
 - apply (Go 1 0%nat); [lia|]. intro s. cbn. ring. - apply (Go 1 1%nat); [lia|]. intro s. cbn. ring. - apply (Go (-1/3) 4%nat); [lia|]. intro s. cbn. field.
 - apply (Go (-1) 0%nat); [lia|]. intro s. cbn. ring. - apply (Go (-1) 1%nat); [lia|]. intro s. cbn. ring. - apply (Go (-1/3) 4%nat); [lia|]. intro s. cbn. field. - apply (Go (2/3) 4%nat); [lia|]. intro s. cbn. field.
 - apply (Go 1 2%nat); [lia|]. intro s. cbn. field. - apply (Go 1 3%nat); [lia|]. intro s. cbn. field. - apply (Go (-1/3) 5%nat); [lia|]. intro s. cbn. field.
 - apply (Go (-1) 2%nat); [lia|]. intro s. cbn. field. - apply (Go (-1) 3%nat); [lia|]. intro s. cbn. field. - apply (Go (-1/3) 5%nat); [lia|]. intro s. cbn. field. - apply (Go (2/3) 5%nat); [lia|]. intro s. cbn. field. Qed.
