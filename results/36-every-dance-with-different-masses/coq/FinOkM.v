(* Justesse du dernier pas et du critere de Newton ; theoreme du certificat. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool. From Bignums Require Import BigZ. From Coquelicot Require Import Coquelicot.
Require Import Num SuiteM FlotM CodeM JetsM PenteM DJetsM MajoM ArcM ValeurM PassesM EtatM PointM BoutsM BoutsOkM.
Import ListNotations. Open Scope R_scope.
Lemma hornR_ok f s : forall n acc, hornR (Rv f n) s acc = acc*s^n+match n with O => 0 | S m => sum_f_R0 (fun k => f k*s^k) m end.
Proof. induction n as [|n IH]; intro acc; cbn [Rv hornR]. simpl. ring. rewrite IH. destruct n as [|n]. simpl. ring. rewrite tech5. simpl. ring. Qed.
Lemma choix3 (Q:pa->R->Prop) : (forall p, exists d, Q p d) -> exists f, forall p, Q p (f p).
Proof. intro H. destruct (H A3) as [a Ha]. destruct (H A2) as [b Hb]. destruct (H A1) as [c Hc]. exists (fun p => match p with A3=>a|A2=>b|A1=>c end). intros [| |]; auto. Qed.
Lemma choix15 (Q:pa->co->R->Prop) : (forall p c, exists d, Q p c d) -> exists D:etat, forall p c, Q p c (D p c).
Proof. intro H. destruct (choix3 (fun p => Q p CX) (fun p => H p CX)) as [a Ha]. destruct (choix3 (fun p => Q p CY) (fun p => H p CY)) as [b Hb]. destruct (choix3 (fun p => Q p CU) (fun p => H p CU)) as [c Hc]. destruct (choix3 (fun p => Q p CV) (fun p => H p CV)) as [d Hd]. destruct (choix3 (fun p => Q p CG) (fun p => H p CG)) as [e He].
 exists (fun p o => match o with CX=>a p|CY=>b p|CU=>c p|CV=>d p|CG=>e p end). intros p [| | | |]; auto. Qed.
(* variation des conditions d'arrivee *)
Definition dphi (y y' D:etat) (k:tr) : R := match k with
 | I1 => (D A3 CX*y A2 CY+y' A3 CX*D A2 CY)-(D A3 CY*y A2 CX+y' A3 CY*D A2 CX)
 | I2 => (D A3 CX*y A3 CU+y' A3 CX*D A3 CU)+(D A3 CY*y A3 CV+y' A3 CY*D A3 CV)
 | I3 => (D A2 CX*y A2 CU+y' A2 CX*D A2 CU)+(D A2 CY*y A2 CV+y' A2 CY*D A2 CV) end.
Lemma dphi_ok y y' D1 D2 D3 t1 t2 t3 : (forall p c, c<>CG -> y p c-y' p c = D1 p c*t1+D2 p c*t2+D3 p c*t3) -> forall k, phi y k-phi y' k = dphi y y' D1 k*t1+dphi y y' D2 k*t2+dphi y y' D3 k*t3.
Proof. intros H k. assert (E: forall p c, c<>CG -> y p c = y' p c+(D1 p c*t1+D2 p c*t2+D3 p c*t3)) by (intros p c N; pose proof (H p c N); lra).
 destruct k; unfold phi,dphi,rv; rewrite ?(E A3 CX),?(E A3 CY),?(E A3 CU),?(E A3 CV),?(E A2 CX),?(E A2 CY),?(E A2 CU),?(E A2 CV) by congruence; ring. Qed.
Section Ok.
Variables P Sc : BigZ.t. Hypotheses (HS:(zz Sc = zz P-24)%Z)(HP:(40<=zz P)%Z).
Notation inb := (inb P Sc). Notation dans := (dans P Sc). Notation un := (un P).
Lemma inb_conv x x' z B : inb x B -> inb x' B -> Rmin x x'<=z<=Rmax x x' -> inb z B.
Proof. intros [H K] [H' _] Hz. split; auto. pose proof (un0 P HP) as U. apply Rabs_le_between in H. apply Rabs_le_between in H'. apply Rabs_le_between.
 assert (x*un<=z*un<=x'*un \/ x'*un<=z*un<=x*un). { unfold Rmin,Rmax in Hz. destruct (Rle_dec x x'); [left|right]; split; apply Rmult_le_compat_r; lra. } lra. Qed.
Variable mu:ms. Variable cz:pa->pa->BigZ.t. Hypothesis Hcz : presque mu cz.
Variable N:nat. Variables m9 d6:BigZ.t. Hypotheses (H9:zz m9 = (9^Z.of_nat (S N))%Z)(H6:zz d6 = (6*Z.of_nat (S N))%Z).
Lemma oks_ok s B : inb s B -> oks P B = true -> 0<s<=9/8.
Proof. intros H. unfold oks. rewrite andb_true_iff. intros [h1 h2]. split. exact (posb_ok P Sc HP s B H h1).
 destruct H as [H _]. pose proof (un0 P HP) as U. apply leb_le in h2. rewrite BigZ.spec_mul,BigZ.spec_add,shl in h2 by lia. bz. apply IZR_le in h2. rewrite !mult_IZR,plus_IZR in h2. fold un in h2. apply Rabs_le_between in H.
 apply Rmult_le_reg_r with un; auto. lra. Qed.
Lemma evalB_ok (F:pa->co->nat->R) Z L s sB : (forall p c, borne (F p c) (vq (Z p c))) -> (forall p c, Forall2 inb (Rv (F p c) (S N)) (L p c)) -> inb s sB -> 0<s<=9/8 -> dans (fun p c => PSeries (F p c) s) (evalB P Sc m9 d6 sB L Z).
Proof. intros B H Hs s0 p c. unfold evalB. rewrite tab_ok. specialize (H p c). specialize (B p c). set (f := F p c) in *. pose proof (tete_ok P Sc f N _ H) as T0. assert (T: Forall2 inb (Rv f N) (tl (L p c))) by (inversion H; subst; simpl; assumption).
 pose proof (un0 P HP) as U. apply elarg_ok with (x := hornR (Rv f N) s (f N)); auto. apply horn_ok; auto.
 assert (E: hornR (Rv f N) s (f N) = sum_f_R0 (fun k => f k*s^k) N). { rewrite hornR_ok. destruct N as [|n]. simpl. ring. rewrite tech5. simpl. ring. } rewrite E.
 pose proof (reste f _ s N B ltac:(rewrite Rabs_right; lra)) as K. rewrite (Rabs_right s) in K by lra. rewrite BigZ.spec_succ,BigZ.spec_shiftr,BigZ.spec_mul,(shlP P HP),H9,H6.
 assert (Vp: 0<=vq (Z p c)) by (eapply Rle_trans; [apply (Nf_pos f 0)|apply B]). eapply Rle_trans; [apply Rmult_le_compat_r; [lra|exact K]|].
 pose proof (succ_div (zz (Z p c)*2^(zz P-40)*9^Z.of_nat (S N)) (6*Z.of_nat (S N)) ltac:(lia)) as D. eapply Rle_trans; [|exact D]. rewrite mult_IZR,<- (vq_un P HP).
 replace (2^(6*Z.of_nat (S N)))%Z with (64^Z.of_nat (S N))%Z by (rewrite Z.pow_mul_r by lia; reflexivity). rewrite <- !pow_IZR.
 replace (vq (Z p c)*un*9^S N/64^S N) with ((9/64)^S N*vq (Z p c)*un) by (unfold Rdiv; rewrite Rpow_mult_distr,pow_inv; ring).
 apply Rmult_le_compat_r. lra. apply Rmult_le_compat_r; auto. apply pow_incr. lra. Qed.
Lemma rvB_ok y st p : dans y st -> inb (rv y p) (rvB P Sc st p). Proof. intro H. unfold rv,rvB. apply plus_ok; auto; apply mul_ok; auto; apply H. Qed.
Lemma phiB_ok y st k : dans y st -> inb (phi y k) (phiB P Sc st k). Proof. intro H. destruct k; unfold phi,phiB. now apply aire_ok. now apply rvB_ok. now apply rvB_ok. Qed.
Lemma dphiB_ok y y' D st DB k : dans y st -> dans y' st -> (forall p c, c<>CG -> inb (D p c) (DB p c)) -> inb (dphi y y' D k) (dphiB P Sc st DB k).
Proof. intros H H' K. destruct k; unfold dphi,dphiB,drB; [apply moins_ok; auto|apply plus_ok; auto|apply plus_ok; auto]; apply plus_ok; auto; apply mul_ok; auto; first [apply H|apply H'|apply K; congruence]. Qed.
Lemma accB_ok a b z st p c : (0<=zz a)%Z -> (0<=zz b)%Z -> dans z st -> c<>CG -> inb (hr a b*champ mu z p c) (accB P Sc cz a b st p c).
Proof. intros a0 b0 H Hc. unfold accB. cbv zeta. rewrite tab_ok. assert (k1: zz 1%bigZ = Z.of_nat 1) by reflexivity.
 assert (C: forall q, inb (z q CG^3) (tab3 (fun p => mul P Sc (mul P Sc (st p CG) (st p CG)) (st p CG)) q)). { intro q. rewrite tab3_ok. replace (z q CG^3) with (z q CG*z q CG*z q CG) by ring. repeat apply mul_ok; auto; apply H. }
 destruct c; unfold champ; try congruence.
 - replace (hr a b*z p CU) with (hr a b*z p CU/INR 1) by (simpl; field). apply (lin1_ok P Sc HS HP a b a0 b0 (z p CU) _ 1%bigZ 0 k1). apply H.
 - replace (hr a b*z p CV) with (hr a b*z p CV/INR 1) by (simpl; field). apply (lin1_ok P Sc HS HP a b a0 b0 (z p CV) _ 1%bigZ 0 k1). apply H.
 - replace (hr a b*(sg (fun q => cr mu p q*(z q CX*z q CG^3))/2)) with (hr a b*(sg (fun q => cr mu p q*(z q CX*z q CG^3))/2)/INR 1) by (simpl; field). apply (cmb_ok P Sc HS HP mu cz Hcz a b (b+1)%bigZ a0 b0 (b1_ok b) p (fun q => z q CX*z q CG^3) _ 1%bigZ 0 k1). intro q. rewrite tab3_ok. apply mul_ok; auto; first [apply C|apply H].
 - replace (hr a b*(sg (fun q => cr mu p q*(z q CY*z q CG^3))/2)) with (hr a b*(sg (fun q => cr mu p q*(z q CY*z q CG^3))/2)/INR 1) by (simpl; field). apply (cmb_ok P Sc HS HP mu cz Hcz a b (b+1)%bigZ a0 b0 (b1_ok b) p (fun q => z q CY*z q CG^3) _ 1%bigZ 0 k1). intro q. rewrite tab3_ok. apply mul_ok; auto; first [apply C|apply H]. Qed.
Lemma finC_ok a b sB st f y s : finC P Sc cz N m9 d6 (a,b) sB st = Some f -> dans y st -> inb s sB -> dans (Y mu (hr a b) y s) f.
Proof. unfold finC. set (Z := major cz a b (hauts P st)). destruct (_ && _ && _ && _) eqn:E; [|discriminate]. rewrite !andb_true_iff in E. destruct E as [[[E1 E2] E3] E4]. intro R. injection R as <-. intros H Hs. destruct (hpos a b E1 E2) as [a0 [b0 h0]].
 destruct (okM_ok P Sc HP mu cz Hcz a b ltac:(lia) b0 y st Z H E3) as [HM Hg]. apply (evalB_ok (coef mu (hr a b) y) Z); auto. intros p c. apply (bF mu (hr a b) y _ (Rlt_le _ _ h0) HM). apply (jets_ok P Sc HS HP mu cz Hcz a b (b+1)%bigZ ltac:(lia) b0 (b1_ok b) y st N H). now apply oks_ok with sB. Qed.
Theorem finB_ok a b sB E M k t1 t2 y y' s s' : finB P Sc cz N m9 d6 (a,b) sB E = Some (M,k) -> paire P Sc E t1 t2 y y' -> inb s sB -> inb s' sB ->
  (exists T:tr->tr->R, (forall i j, inb (T i j) (M i j)) /\ forall i, phi (Y mu (hr a b) y s) i-phi (Y mu (hr a b) y' s') i = T i I1*t1+T i I2*t2+T i I3*(s-s')) /\
  (aire (Y mu (hr a b) y s) = 0 -> arc mu (hr a b*s) y (Y mu (hr a b) y s) [k]).
Proof. unfold finB. set (st := CodeM.ev E). set (Z := major cz a b (hauts P st)). set (W1 := majorD cz a b Z (hauts P (e1 E))). set (W2 := majorD cz a b Z (hauts P (e2 E))).
 destruct (_ && _ && _ && _ && _ && _) eqn:K; [|discriminate]. rewrite !andb_true_iff in K. destruct K as [[[[[K1 K2] K3] K4] K5] K6]. destruct (hpos a b K1 K2) as [a0 [b0 h0]].
 set (J := jets P Sc cz a b (b+1)%bigZ st N). set (yB := evalB P Sc m9 d6 sB (jc J) Z). set (D1 := evalB P Sc m9 d6 sB _ W1). set (D2 := evalB P Sc m9 d6 sB _ W2). cbv zeta. intros Req [Hy [Hy' [By [By' [d1 [d2 [H1 [H2 HD]]]]]]]] Hs Hs'. fold st in Hy,Hy'.
 pose proof (oks_ok s sB Hs K6) as s0. pose proof (oks_ok s' sB Hs' K6) as s0'.
 destruct (okM_ok P Sc HP mu cz Hcz a b ltac:(lia) b0 y st Z Hy K3) as [HM Hg]. destruct (okM_ok P Sc HP mu cz Hcz a b ltac:(lia) b0 y' st Z Hy' K3) as [HM' Hg'].
 assert (Zp: forall p c, 0<=vq (Z p c)) by (intros; apply HM).
 pose proof (okD_ok P Sc HP mu cz Hcz a b ltac:(lia) b0 d1 (e1 E) Z W1 H1 Zp K4) as HW1. pose proof (okD_ok P Sc HP mu cz Hcz a b ltac:(lia) b0 d2 (e2 E) Z W2 H2 Zp K5) as HW2.
 pose proof (jets_ok P Sc HS HP mu cz Hcz a b (b+1)%bigZ ltac:(lia) b0 (b1_ok b) y st N Hy) as RJ. pose proof (jets_ok P Sc HS HP mu cz Hcz a b (b+1)%bigZ ltac:(lia) b0 (b1_ok b) y' st N Hy') as RJ'. fold J in RJ,RJ'.
 pose proof (djets_ok P Sc HS HP mu cz Hcz a b (b+1)%bigZ ltac:(lia) b0 (b1_ok b) y y' d1 J N RJ RJ' (e1 E) H1) as RD1. pose proof (djets_ok P Sc HS HP mu cz Hcz a b (b+1)%bigZ ltac:(lia) b0 (b1_ok b) y y' d2 J N RJ RJ' (e2 E) H2) as RD2.
 assert (V: dans (Y mu (hr a b) y s) yB). { apply (evalB_ok (coef mu (hr a b) y) Z); auto. intros p c. apply (bF mu (hr a b) y _ (Rlt_le _ _ h0) HM). apply RJ. }
 assert (V': forall z, inb z sB -> dans (Y mu (hr a b) y' z) yB). { intros z Hz. apply (evalB_ok (coef mu (hr a b) y') Z); auto. intros p c. apply (bF mu (hr a b) y' _ (Rlt_le _ _ h0) HM'). apply RJ'. now apply oks_ok with sB. }
 assert (X3: exists D3:etat, forall p c, Y mu (hr a b) y' s p c-Y mu (hr a b) y' s' p c = D3 p c*(s-s') /\ (c<>CG -> inb (D3 p c) (accB P Sc cz a b yB p c))).
 { apply (choix15 (fun p c d => Y mu (hr a b) y' s p c-Y mu (hr a b) y' s' p c = d*(s-s') /\ (c<>CG -> inb d (accB P Sc cz a b yB p c)))). intros p c.
   assert (DR: forall z, Rmin s' s<=z<=Rmax s' s -> is_derive (fun z => Y mu (hr a b) y' z p c) z (hr a b*champ mu (Y mu (hr a b) y' z) p c)).
   { intros z Hz. apply (dY mu (hr a b) y' _ h0 HM'). rewrite Rabs_right; unfold Rmin,Rmax in Hz; destruct (Rle_dec s' s); lra. }
   destruct (MVT_gen (fun z => Y mu (hr a b) y' z p c) s' s (fun z => hr a b*champ mu (Y mu (hr a b) y' z) p c)) as [xi [Hxi Exi]].
   - intros z Hz. apply DR. lra. - intros z Hz. apply continuity_pt_filterlim. apply (ex_derive_continuous (fun z => Y mu (hr a b) y' z p c)). eexists. now apply DR.
   - exists (hr a b*champ mu (Y mu (hr a b) y' xi) p c). split; [exact Exi|]. intro Hc. apply accB_ok; auto. lia. apply V'. now apply (inb_conv s' s). }
 assert (XT: exists T:tr->tr->R, (forall i j, inb (T i j) (match j with I1 => dphiB P Sc yB D1 i | I2 => dphiB P Sc yB D2 i | I3 => dphiB P Sc yB (accB P Sc cz a b yB) i end)) /\ forall i, phi (Y mu (hr a b) y s) i-phi (Y mu (hr a b) y' s') i = T i I1*t1+T i I2*t2+T i I3*(s-s')).
 { destruct X3 as [D3 HD3]. set (G1 := fun p c => PSeries (dcoef mu (hr a b) (coef mu (hr a b) y) (coef mu (hr a b) y') d1 p c) s). set (G2 := fun p c => PSeries (dcoef mu (hr a b) (coef mu (hr a b) y) (coef mu (hr a b) y') d2 p c) s).
   assert (HG1: dans G1 D1). { apply (evalB_ok (dcoef mu (hr a b) (coef mu (hr a b) y) (coef mu (hr a b) y') d1) W1); auto. intros p c n. apply (majoreD mu (hr a b) (Rlt_le _ _ h0) y y' d1 _ _ HM HM' HW1). apply RD1. }
   assert (HG2: dans G2 D2). { apply (evalB_ok (dcoef mu (hr a b) (coef mu (hr a b) y) (coef mu (hr a b) y') d2) W2); auto. intros p c n. apply (majoreD mu (hr a b) (Rlt_le _ _ h0) y y' d2 _ _ HM HM' HW2). apply RD2. }
   exists (fun i j => match j with I1 => dphi (Y mu (hr a b) y s) (Y mu (hr a b) y' s') G1 i | I2 => dphi (Y mu (hr a b) y s) (Y mu (hr a b) y' s') G2 i | I3 => dphi (Y mu (hr a b) y s) (Y mu (hr a b) y' s') D3 i end). split.
   - intros i j; destruct j; apply dphiB_ok; auto. intros p c Hc. now apply HD3.
   - intro i. apply dphi_ok. intros p c Hc. pose proof (pente_s mu (hr a b) y y' d1 d2 t1 t2 _ _ _ s (Rlt_le _ _ h0) HM HM' HW1 HW2 HD ltac:(rewrite Rabs_right; lra) p c) as Q. fold (G1 p c) (G2 p c) in Q. pose proof (proj1 (HD3 p c)). lra. }
 pose proof (fun z Hz => sgn_ok P Sc HP _ _ (daire_ok P Sc HS HP _ _ (tubeF_ok P Sc HS HP mu (hr a b) y Z st h0 HM Hy z Hz))) as KS.
 pose proof (fun k0 (ET: typB P Sc yB = Some k0) A => typB_ok P Sc HS HP _ yB k0 V ET A) as KT.
 destruct (sgn (daireB P Sc (tubeF P Sc st Z))); [discriminate| |]; (destruct (typB P Sc yB) as [k0|]; [|discriminate]); injection Req as <- <-; (split; [exact XT|intro A]).
 - apply (pas_fin mu (hr a b) y _ h0 HM By Hg (-1) k0 s); auto. intros z Hz. pose proof (KS z Hz). lra.
 - apply (pas_fin mu (hr a b) y _ h0 HM By Hg 1 k0 s); auto. intros z Hz. pose proof (KS z Hz). lra. Qed.
End Ok.
