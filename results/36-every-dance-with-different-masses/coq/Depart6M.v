(* (d'apres Depart6.v du resultat X) L'etat au moment d'un alignement (corps 3 au milieu, energie -1, moment nul) dans la carte (g13, g23, s13, s23), pour des poids quelconques, et ses pentes. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool FunctionalExtensionality. From Bignums Require Import BigZ. From Coquelicot Require Import Coquelicot.
Require Import Num SuiteM FlotM CodeM JetsM PenteM DJetsM MajoM ArcM ValeurM PassesM EtatM PointM BoutsM BoutsOkM FinOkM Code6M.
Import ListNotations. Open Scope R_scope.
Definition v4 := i4->R.
Definition p12 (mu:ms) := m1 mu*m2 mu. Definition p13 (mu:ms) := m1 mu*m3 mu. Definition p23 (mu:ms) := m2 mu*m3 mu.
Definition pq (mu:ms) := p12 mu+p23 mu. Definition ps_ (mu:ms) := p12 mu+p13 mu.
Definition ph (mu:ms) := /(2*tot mu). Definition pe (mu:ms) := 2/(m1 mu*m2 mu*m3 mu).
Definition dD (mu:ms) (r1 r2:R) := ps_ mu*(r1*r1)+(p12 mu*(r1*r2+r1*r2)+pq mu*(r2*r2)).
Definition ra (w:v4) := w K3*w K1. Definition rb (w:v4) := w K4*w K2.
Definition g12 (w:v4) := /(/w K1+/w K2).
Definition nu6 (mu:ms) (w:v4) := (p13 mu*w K1+(p23 mu*w K2+p12 mu*g12 w))-(1+ph mu*(p13 mu*(ra w*ra w)+(p23 mu*(rb w*rb w)+p12 mu*((ra w+rb w)*(ra w+rb w))))).
Definition gam (mu:ms) (w:v4) := pe mu*(nu6 mu w*/dD mu (/w K1) (/w K2)).
Definition cc (mu:ms) (w:v4) := sqrt (gam mu w).
Definition S6 (mu:ms) (w:v4) : etat := fun p o => let r1 := /w K1 in let r2 := /w K2 in let v13 := cc mu w*(p12 mu*r1+pq mu*r2) in let v23 := cc mu w*(ps_ mu*r1+p12 mu*r2) in match p,o with
 | A3,CX => -r1 | A3,CU => -ra w | A3,CV => v13 | A3,CG => w K1
 | A2,CX => r1+r2 | A2,CU => rb w+ra w | A2,CV => v23-v13 | A2,CG => g12 w
 | A1,CX => r2 | A1,CU => rb w | A1,CV => v23 | A1,CG => w K2
 | _,CY => 0 end.
Lemma pp0 mu : pos_ms mu -> 0<p12 mu /\ 0<p13 mu /\ 0<p23 mu /\ 0<pq mu /\ 0<ps_ mu /\ 0<ph mu /\ 0<pe mu.
Proof. intros [a [b c]]. pose proof (Rmult_lt_0_compat _ _ a b) as h1. pose proof (Rmult_lt_0_compat _ _ a c) as h2. pose proof (Rmult_lt_0_compat _ _ b c) as h3. unfold pq,ps_,p12,p13,p23. repeat split; try lra. unfold ph,tot. apply Rinv_0_lt_compat; lra. unfold pe. apply Rmult_lt_0_compat. lra. apply Rinv_0_lt_compat. apply Rmult_lt_0_compat; auto. Qed.
Lemma dD0 mu r1 r2 : pos_ms mu -> 0<r1 -> 0<r2 -> 0<dD mu r1 r2.
Proof. intros M H H0. destruct (pp0 mu M) as [a [_ [_ [b [c _]]]]]. unfold dD. pose proof (Rmult_lt_0_compat _ _ c (Rmult_lt_0_compat _ _ H H)). pose proof (Rmult_lt_0_compat _ _ H H0). pose proof (Rmult_lt_0_compat _ _ a H2). pose proof (Rmult_lt_0_compat _ _ b (Rmult_lt_0_compat _ _ H0 H0)). lra. Qed.
Lemma bon_S6 mu w : 0<w K1 -> 0<w K2 -> bon (S6 mu w).
Proof. intros H1 H2. pose proof (Rinv_0_lt_compat _ H1) as r1. pose proof (Rinv_0_lt_compat _ H2) as r2. split.
 - intros [| |]; cbn [S6]; split; auto; try (field; lra). unfold g12. apply Rinv_0_lt_compat. lra. unfold g12. assert (/w K1+/w K2<>0) by lra. field. split; [|split]; lra.
 - cbn [S6]. repeat split; ring. Qed.
Lemma typ_S6 mu w : 0<w K1 -> 0<w K2 -> typ 3 (S6 mu w).
Proof. intros H1 H2. pose proof (Rinv_0_lt_compat _ H1) as r1. pose proof (Rinv_0_lt_compat _ H2) as r2. split. unfold aire; cbn. ring. unfold ps; cbn. pose proof (Rmult_lt_0_compat _ _ r1 r2). lra. Qed.
Section B.
Variables P Sc : BigZ.t. Hypotheses (HS:(zz Sc = zz P-24)%Z)(HP:(40<=zz P)%Z).
Notation inb := (inb P Sc). Notation dans := (dans P Sc). Notation un := (un P).
Lemma ex_ok m : inb (IZR (zz m)/un) (ex Sc m).
Proof. pose proof (un0 P HP). unfold ex. apply mk_ok; auto. replace (IZR (zz m)/un*un-IZR (zz m)) with 0 by (field; lra). rewrite Rabs_R0. bz. lra. Qed.
Lemma tiers_ok x B : inb x B -> inb (x/3) (tiers Sc B).
Proof. intro H. unfold tiers. eapply lin0; [exact HS|exact HP|exact H|bz; lia|]. bz. field. Qed.
Lemma deux_ok x y B : inb x B -> inb y B -> inb (x+y) (deux Sc B). Proof. intros. apply plus_ok; auto. Qed.
Lemma racb_ok x B : inb x B -> posb B = true -> inb (sqrt x) (racb P Sc B).
Proof. intros H E. pose proof (e_pos _ _ _ _ H) as e0. pose proof (posb_ok P Sc HP x B H E) as X0. destruct H as [H _]. unfold posb in E. rewrite BigZ.spec_ltb in E. apply Z.ltb_lt in E. pose proof (un0 P HP) as U. unfold racb. cbv zeta. apply mk_ok; auto.
 rewrite BigZ.spec_add,BigZ.spec_div,!BigZ.spec_sqrt,!shl by lia. bz. set (m := zz (bm B)) in *. set (e := zz (be B)) in *. set (r := Z.sqrt (m*2^zz P)). assert (ez: (0<=e)%Z) by (apply le_IZR; exact e0). assert (m0: (0<m)%Z) by lia.
 assert (Q: (0<2^zz P)%Z) by (apply Z.pow_pos_nonneg; lia). assert (mq: (1<=m*2^zz P)%Z) by nia. pose proof (Z.sqrt_spec (m*2^zz P) ltac:(lia)) as [S1 S2]. fold r in S1,S2. assert (r0: (1<=r)%Z). { unfold r. rewrite <- Z.sqrt_1. apply Z.sqrt_le_mono. lia. }
 pose proof (div_bas (e*2^zz P) r ltac:(lia)) as [D1 D2]. set (f := (e*2^zz P/r)%Z) in *. rewrite plus_IZR. rewrite mult_IZR in D2. fold un in D2.
 assert (R1: 1<=IZR r) by (apply IZR_le; exact r0). apply IZR_le in S1. apply IZR_lt in S2. rewrite !mult_IZR in S1. unfold Z.succ in S2. rewrite !mult_IZR,!plus_IZR in S2. fold un in S1,S2.
 set (A := sqrt x*un). assert (A0: 0<=A) by (apply Rmult_le_pos; [apply sqrt_pos|lra]). assert (A2: A*A = x*un*un). { unfold A. replace (sqrt x*un*(sqrt x*un)) with ((sqrt x*sqrt x)*(un*un)) by ring. rewrite sqrt_sqrt by lra. ring. }
 set (M := sqrt (IZR m*un)). assert (mr: 0<IZR m) by now apply IZR_lt. assert (Mp: 0<IZR m*un) by now apply Rmult_lt_0_compat. assert (M2: M*M = IZR m*un) by (apply sqrt_sqrt; lra). assert (M0: 0<M) by now apply sqrt_lt_R0.
 assert (B1: IZR r<=M) by nra. assert (B2: M<IZR r+1) by nra.
 assert (K: Rabs (A-M)<=IZR e*un/IZR r). { apply Rmult_le_reg_r with (IZR r). lra. replace (IZR e*un/IZR r*IZR r) with (IZR e*un) by (field; lra). apply Rle_trans with (Rabs (A-M)*(A+M)). apply Rmult_le_compat_l; [apply Rabs_pos|lra].
   rewrite <- (Rabs_right (A+M)) by lra. rewrite <- Rabs_mult. replace ((A-M)*(A+M)) with ((x*un-IZR m)*un) by (transitivity (A*A-M*M); [rewrite A2,M2; ring|ring]). rewrite Rabs_mult,(Rabs_right un) by lra. apply Rmult_le_compat_r; lra. }
 apply Rabs_le_between in K. apply Rabs_le_between. lra. Qed.
(* les constantes des poids *)
Variable mu : ms. Hypothesis M0 : pos_ms mu.
Variable K : kon.
Record konok := { ko_p : inb (p12 mu) (kp K); ko_u : inb (p13 mu) (ku K); ko_v : inb (p23 mu) (kv K); ko_q : inb (pq mu) (kq K); ko_s : inb (ps_ mu) (ks K); ko_h : inb (ph mu) (kh K); ko_e : inb (pe mu) (ke K) }.
Hypothesis HK : konok.
(* l'etat de depart en boules *)
Section Dep.
Variable W : i4->bo.
Notation x := (prep P Sc K W).
Hypothesis Hok : prepok P Sc x = true.
Lemma pk : posb (W K1) = true /\ posb (W K2) = true /\ posb (pr3 x) = true /\ posb (pD x) = true /\ posb (pc2 x) = true /\ posb (pc x) = true /\ posb (mul P Sc (pD x) (deux Sc (pc x))) = true.
Proof. unfold prepok in Hok. rewrite !andb_true_iff in Hok. tauto. Qed.
Record bons (w:v4) := { b_w : forall i, inb (w i) (W i); b1 : 0<w K1; b2 : 0<w K2; b_r1 : inb (/w K1) (pr1 x); b_r2 : inb (/w K2) (pr2 x); b_r3 : inb (/w K1+/w K2) (pr3 x); b_g3 : inb (g12 w) (pg3 x); b_a : inb (ra w) (pa' x); b_b : inb (rb w) (pb x);
 b_D : inb (dD mu (/w K1) (/w K2)) (pD x); b_D0 : 0<dD mu (/w K1) (/w K2); b_c2 : inb (gam mu w) (pc2 x); b_c20 : 0<gam mu w; b_c : inb (cc mu w) (pc x); b_c0 : 0<cc mu w; b_e : cc mu w*cc mu w = gam mu w }.
Lemma prep_bons w : (forall i, inb (w i) (W i)) -> bons w.
Proof. destruct HK as [k_p k_u k_v k_q k_s k_h k_e]. intro H. destruct pk as [k1 [k2 [k3 [k4 [k5 [k6 _]]]]]]. pose proof (posb_ok P Sc HP _ _ (H K1) k1) as p1. pose proof (posb_ok P Sc HP _ _ (H K2) k2) as p2.
 assert (r1: inb (/w K1) (pr1 x)) by (apply invb_ok; auto). assert (r2: inb (/w K2) (pr2 x)) by (apply invb_ok; auto). assert (r3: inb (/w K1+/w K2) (pr3 x)) by (apply plus_ok; auto). assert (g3: inb (g12 w) (pg3 x)) by (apply invb_ok; auto).
 assert (a: inb (ra w) (pa' x)) by (apply mul_ok; auto). assert (b: inb (rb w) (pb x)) by (apply mul_ok; auto). assert (ab: inb (ra w+rb w) (plus Sc (pa' x) (pb x))) by (apply plus_ok; auto).
 assert (r12: inb (/w K1*/w K2) (mul P Sc (pr1 x) (pr2 x))) by (apply mul_ok; auto). assert (r11: inb (/w K1*/w K1) (mul P Sc (pr1 x) (pr1 x))) by (apply mul_ok; auto). assert (r22: inb (/w K2*/w K2) (mul P Sc (pr2 x) (pr2 x))) by (apply mul_ok; auto).
 assert (D: inb (dD mu (/w K1) (/w K2)) (pD x)). { unfold dD. apply plus_ok; auto. apply mul_ok; auto. apply plus_ok; auto; apply mul_ok; auto. apply deux_ok; auto. }
 pose proof (posb_ok P Sc HP _ _ D k4) as D0.
 assert (N: inb (nu6 mu w) (moins Sc (plus Sc (mul P Sc (ku K) (W K1)) (plus Sc (mul P Sc (kv K) (W K2)) (mul P Sc (kp K) (pg3 x)))) (plus Sc (un1 P Sc) (mul P Sc (kh K) (plus Sc (mul P Sc (ku K) (mul P Sc (pa' x) (pa' x))) (plus Sc (mul P Sc (kv K) (mul P Sc (pb x) (pb x))) (mul P Sc (kp K) (mul P Sc (plus Sc (pa' x) (pb x)) (plus Sc (pa' x) (pb x)))))))))).
 { unfold nu6. apply moins_ok; auto. apply plus_ok; auto. apply mul_ok; auto. apply plus_ok; auto; apply mul_ok; auto. apply plus_ok; auto. apply un1_ok; auto. apply mul_ok; auto. apply plus_ok; auto. apply mul_ok; auto. apply mul_ok; auto. apply plus_ok; auto; (apply mul_ok; [exact HS|exact HP| |]); auto; apply mul_ok; auto. }
 assert (c2: inb (gam mu w) (pc2 x)) by (apply mul_ok; auto; apply mul_ok; auto; apply invb_ok; auto). pose proof (posb_ok P Sc HP _ _ c2 k5) as c20. assert (c: inb (cc mu w) (pc x)) by (apply racb_ok; auto).
 constructor; auto. now apply sqrt_lt_R0. apply sqrt_sqrt. lra. Qed.
Theorem dep6_ok w : (forall i, inb (w i) (W i)) -> dans (S6 mu w) (dep6 P Sc K x) /\ bon (S6 mu w) /\ typ 3 (S6 mu w).
Proof. intro H. pose proof (prep_bons w H) as [bw p1 p2 r1 r2 r3 g3 a b D D0 c2 c20 c c0 E]. destruct HK as [k_p k_u k_v k_q k_s k_h k_e]. split; [|split; [now apply bon_S6|now apply typ_S6]].
 assert (v13: inb (cc mu w*(p12 mu*/w K1+pq mu*/w K2)) (mul P Sc (pc x) (plus Sc (mul P Sc (kp K) (pr1 x)) (mul P Sc (kq K) (pr2 x))))) by (apply mul_ok; auto; apply plus_ok; auto; apply mul_ok; auto).
 assert (v23: inb (cc mu w*(ps_ mu*/w K1+p12 mu*/w K2)) (mul P Sc (pc x) (plus Sc (mul P Sc (ks K) (pr1 x)) (mul P Sc (kp K) (pr2 x))))) by (apply mul_ok; auto; apply plus_ok; auto; apply mul_ok; auto).
 pose proof (z0_ok P Sc HS HP) as z00. intros p o. unfold dep6. cbv zeta. rewrite tab_ok. destruct p,o; cbn [S6]; auto; try (first [apply moins_ok; auto; fail|apply opp_ok; auto; fail|apply plus_ok; auto; fail]). Qed.
(* pentes *)
Definition pen (w w' d:v4) : etat := let r1 := /w K1 in let r1' := /w' K1 in let r2 := /w K2 in let r2' := /w' K2 in let a := ra w in let a' := ra w' in let b := rb w in let b' := rb w' in let c := cc mu w in let c' := cc mu w' in
 let R1 := -(r1*r1'*d K1) in let R2 := -(r2*r2'*d K2) in let R3 := R1+R2 in let G3 := -(g12 w*g12 w'*R3) in let A := w K3*d K1+w' K1*d K3 in let B := w K4*d K2+w' K2*d K4 in
 let dDD := (ps_ mu*((r1+r1')*R1)+p12 mu*((r1*R2+r2'*R1)+(r1*R2+r2'*R1)))+pq mu*((r2+r2')*R2) in let dK := p13 mu*((a+a')*A)+(p23 mu*((b+b')*B)+p12 mu*(((a+b)+(a'+b'))*(A+B))) in let dN := (p13 mu*d K1+(p23 mu*d K2+p12 mu*G3))-ph mu*dK in
 let C := (pe mu*dN-gam mu w*dDD)*/(dD mu r1' r2'*(c+c')) in let V13 := C*(p12 mu*r1+pq mu*r2)+c'*(p12 mu*R1+pq mu*R2) in let V23 := C*(ps_ mu*r1+p12 mu*r2)+c'*(ps_ mu*R1+p12 mu*R2) in
 fun p o => match p,o with A3,CX => -R1 | A3,CU => -A | A3,CV => V13 | A3,CG => d K1
  | A2,CX => R3 | A2,CU => B+A | A2,CV => V23-V13 | A2,CG => G3
  | A1,CX => R2 | A1,CU => B | A1,CV => V23 | A1,CG => d K2 | _,CY => 0 end.
Lemma pen6_ok w w' d DB : (forall i, inb (w i) (W i)) -> (forall i, inb (w' i) (W i)) -> (forall i, inb (d i) (DB i)) -> dans (pen w w' d) (pen6 P Sc K x (ipen P Sc x) DB).
Proof. intros H H' Hd. pose proof (prep_bons w H) as [bw p1 p2 r1 r2 r3 g3 a b D D0 c2 c20 c c0 E]. pose proof (prep_bons w' H') as [bw' p1' p2' r1' r2' r3' g3' a' b' D' D0' c2' c20' c' c0' E']. destruct pk as [_ [_ [_ [_ [_ [_ k7]]]]]]. destruct HK as [k_p k_u k_v k_q k_s k_h k_e].
 pose proof (z0_ok P Sc HS HP) as z00. unfold pen,pen6. cbv zeta.
 assert (HR1: inb (-(/w K1*/w' K1*d K1)) (opp (mul P Sc (mul P Sc (pr1 x) (pr1 x)) (DB K1)))) by (apply opp_ok; auto; apply mul_ok; auto; apply mul_ok; auto).
 assert (HR2: inb (-(/w K2*/w' K2*d K2)) (opp (mul P Sc (mul P Sc (pr2 x) (pr2 x)) (DB K2)))) by (apply opp_ok; auto; apply mul_ok; auto; apply mul_ok; auto).
 set (R1 := -(/w K1*/w' K1*d K1)) in *. set (R2 := -(/w K2*/w' K2*d K2)) in *. set (BR1 := opp (mul P Sc (mul P Sc (pr1 x) (pr1 x)) (DB K1))) in *. set (BR2 := opp (mul P Sc (mul P Sc (pr2 x) (pr2 x)) (DB K2))) in *.
 assert (HR3: inb (R1+R2) (plus Sc BR1 BR2)) by (apply plus_ok; auto). assert (HG3: inb (-(g12 w*g12 w'*(R1+R2))) (opp (mul P Sc (mul P Sc (pg3 x) (pg3 x)) (plus Sc BR1 BR2)))) by (apply opp_ok; auto; apply mul_ok; auto; apply mul_ok; auto).
 assert (HA: inb (w K3*d K1+w' K1*d K3) (plus Sc (mul P Sc (pw x K3) (DB K1)) (mul P Sc (pw x K1) (DB K3)))) by (apply plus_ok; auto; apply mul_ok; auto; first [apply bw|apply bw']).
 assert (HB: inb (w K4*d K2+w' K2*d K4) (plus Sc (mul P Sc (pw x K4) (DB K2)) (mul P Sc (pw x K2) (DB K4)))) by (apply plus_ok; auto; apply mul_ok; auto; first [apply bw|apply bw']).
 set (A := w K3*d K1+w' K1*d K3) in *. set (B := w K4*d K2+w' K2*d K4) in *. set (BA := plus Sc (mul P Sc (pw x K3) (DB K1)) (mul P Sc (pw x K1) (DB K3))) in *. set (BB := plus Sc (mul P Sc (pw x K4) (DB K2)) (mul P Sc (pw x K2) (DB K4))) in *.
 set (G3 := -(g12 w*g12 w'*(R1+R2))) in *. set (BG3 := opp (mul P Sc (mul P Sc (pg3 x) (pg3 x)) (plus Sc BR1 BR2))) in *.
 assert (d1: inb (/w K1+/w' K1) (deux Sc (pr1 x))) by (apply deux_ok; auto). assert (d2: inb (/w K2+/w' K2) (deux Sc (pr2 x))) by (apply deux_ok; auto). assert (d3: inb (ra w+ra w') (deux Sc (pa' x))) by (apply deux_ok; auto). assert (d4: inb (rb w+rb w') (deux Sc (pb x))) by (apply deux_ok; auto).
 assert (d5: inb ((ra w+rb w)+(ra w'+rb w')) (deux Sc (plus Sc (pa' x) (pb x)))) by (apply deux_ok; auto; apply plus_ok; auto).
 assert (cr1: inb (/w K1*R2+/w' K2*R1) (plus Sc (mul P Sc (pr1 x) BR2) (mul P Sc (pr2 x) BR1))) by (apply plus_ok; auto; apply mul_ok; auto).
 assert (HD: inb ((ps_ mu*((/w K1+/w' K1)*R1)+p12 mu*((/w K1*R2+/w' K2*R1)+(/w K1*R2+/w' K2*R1)))+pq mu*((/w K2+/w' K2)*R2)) (plus Sc (plus Sc (mul P Sc (ks K) (mul P Sc (deux Sc (pr1 x)) BR1)) (mul P Sc (kp K) (deux Sc (plus Sc (mul P Sc (pr1 x) BR2) (mul P Sc (pr2 x) BR1))))) (mul P Sc (kq K) (mul P Sc (deux Sc (pr2 x)) BR2)))).
 { apply plus_ok; auto; [apply plus_ok; auto; (apply mul_ok; [exact HS|exact HP| |]); auto; [apply mul_ok; auto|apply deux_ok; auto]|apply mul_ok; auto; apply mul_ok; auto]. }
 assert (HKK: inb (p13 mu*((ra w+ra w')*A)+(p23 mu*((rb w+rb w')*B)+p12 mu*(((ra w+rb w)+(ra w'+rb w'))*(A+B)))) (plus Sc (mul P Sc (ku K) (mul P Sc (deux Sc (pa' x)) BA)) (plus Sc (mul P Sc (kv K) (mul P Sc (deux Sc (pb x)) BB)) (mul P Sc (kp K) (mul P Sc (deux Sc (plus Sc (pa' x) (pb x))) (plus Sc BA BB)))))).
 { assert (BAB: inb (A+B) (plus Sc BA BB)) by (apply plus_ok; auto). apply plus_ok; auto; [|apply plus_ok; auto]; (apply mul_ok; [exact HS|exact HP|auto|apply mul_ok; auto]). }
 assert (IE: inb (/(dD mu (/w' K1) (/w' K2)*(cc mu w+cc mu w'))) (ipen P Sc x)). { unfold ipen. apply invb_ok; auto. apply mul_ok; auto. apply deux_ok; auto. }
 set (dDD := (ps_ mu*((/w K1+/w' K1)*R1)+_)+pq mu*_) in *. set (dK := p13 mu*((ra w+ra w')*A)+_) in *.
 match goal with |- context [moins Sc (mul P Sc (ke K) (moins Sc ?n (mul P Sc (kh K) ?k))) (mul P Sc (pc2 x) ?dd)] => set (BK := k) in *; set (BDD := dd) in *; set (BN := n) in * end.
 assert (HN: inb (p13 mu*d K1+(p23 mu*d K2+p12 mu*G3)) BN) by (unfold BN; apply plus_ok; auto; [apply mul_ok; auto|apply plus_ok; auto; apply mul_ok; auto]).
 assert (HC: inb ((pe mu*((p13 mu*d K1+(p23 mu*d K2+p12 mu*G3))-ph mu*dK)-gam mu w*dDD)*/(dD mu (/w' K1) (/w' K2)*(cc mu w+cc mu w'))) (mul P Sc (moins Sc (mul P Sc (ke K) (moins Sc BN (mul P Sc (kh K) BK))) (mul P Sc (pc2 x) BDD)) (ipen P Sc x))).
 { apply mul_ok; auto. apply moins_ok; auto; apply mul_ok; auto. apply moins_ok; auto. apply mul_ok; auto. }
 set (C := (pe mu*_-gam mu w*dDD)*/(dD mu (/w' K1) (/w' K2)*(cc mu w+cc mu w'))) in *. set (BC := mul P Sc _ (ipen P Sc x)) in *.
 assert (V13: inb (C*(p12 mu*/w K1+pq mu*/w K2)+cc mu w'*(p12 mu*R1+pq mu*R2)) (plus Sc (mul P Sc BC (plus Sc (mul P Sc (kp K) (pr1 x)) (mul P Sc (kq K) (pr2 x)))) (mul P Sc (pc x) (plus Sc (mul P Sc (kp K) BR1) (mul P Sc (kq K) BR2))))).
 { apply plus_ok; auto; (apply mul_ok; [exact HS|exact HP|auto|]); apply plus_ok; auto; apply mul_ok; auto. }
 assert (V23: inb (C*(ps_ mu*/w K1+p12 mu*/w K2)+cc mu w'*(ps_ mu*R1+p12 mu*R2)) (plus Sc (mul P Sc BC (plus Sc (mul P Sc (ks K) (pr1 x)) (mul P Sc (kp K) (pr2 x)))) (mul P Sc (pc x) (plus Sc (mul P Sc (ks K) BR1) (mul P Sc (kp K) BR2))))).
 { apply plus_ok; auto; (apply mul_ok; [exact HS|exact HP|auto|]); apply plus_ok; auto; apply mul_ok; auto. }
 intros p o. rewrite tab_ok. destruct p,o; auto; try (first [apply moins_ok; auto; fail|apply opp_ok; auto; fail|apply plus_ok; auto; fail]). Qed.
Lemma pen_lin w w' d1 d2 t1 t2 : forall p o, pen w w' (fun i => d1 i*t1+d2 i*t2) p o = pen w w' d1 p o*t1+pen w w' d2 p o*t2.
Proof. intros p o. unfold pen. cbv zeta. unfold Rdiv. destruct p,o; ring. Qed.
Lemma pen_diff w w' : bons w -> bons w' -> forall p o, S6 mu w p o-S6 mu w' p o = pen w w' (fun i => w i-w' i) p o.
Proof. intros [bw p1 p2 _ _ _ _ _ _ _ D0 _ c20 _ c0 E] [bw' p1' p2' _ _ _ _ _ _ _ D0' _ c20' _ c0' E'].
 pose proof (Rinv_0_lt_compat _ p1) as r1. pose proof (Rinv_0_lt_compat _ p2) as r2. pose proof (Rinv_0_lt_compat _ p1') as r1'. pose proof (Rinv_0_lt_compat _ p2') as r2'. destruct (pp0 mu M0) as [q1 [q2 [q3 [q4 [q5 [q6 q7]]]]]].
 set (R1 := -(/w K1*/w' K1*(w K1-w' K1))). set (R2 := -(/w K2*/w' K2*(w K2-w' K2))).
 assert (e1: /w K1-/w' K1 = R1) by (unfold R1; field; lra). assert (e2: /w K2-/w' K2 = R2) by (unfold R2; field; lra).
 assert (e3: g12 w-g12 w' = -(g12 w*g12 w'*(R1+R2))). { rewrite <- e1,<- e2. unfold g12. field. lra. }
 set (A := w K3*(w K1-w' K1)+w' K1*(w K3-w' K3)). set (B := w K4*(w K2-w' K2)+w' K2*(w K4-w' K4)).
 assert (e4: ra w-ra w' = A) by (unfold ra,A; ring). assert (e5: rb w-rb w' = B) by (unfold rb,B; ring).
 set (DD := (ps_ mu*((/w K1+/w' K1)*R1)+p12 mu*((/w K1*R2+/w' K2*R1)+(/w K1*R2+/w' K2*R1)))+pq mu*((/w K2+/w' K2)*R2)). assert (e6: dD mu (/w K1) (/w K2)-dD mu (/w' K1) (/w' K2) = DD) by (unfold DD; rewrite <- e1,<- e2; unfold dD; ring).
 set (KK := p13 mu*((ra w+ra w')*A)+(p23 mu*((rb w+rb w')*B)+p12 mu*(((ra w+rb w)+(ra w'+rb w'))*(A+B)))). set (NN := (p13 mu*(w K1-w' K1)+(p23 mu*(w K2-w' K2)+p12 mu*-(g12 w*g12 w'*(R1+R2))))-ph mu*KK).
 assert (e7: nu6 mu w-nu6 mu w' = NN). { unfold NN,KK. rewrite <- e3,<- e4,<- e5. unfold nu6. ring. }
 set (D1 := dD mu (/w K1) (/w K2)) in *. set (D2 := dD mu (/w' K1) (/w' K2)) in *.
 assert (n1: pe mu*nu6 mu w = gam mu w*D1) by (unfold gam; fold D1; field; lra). assert (n2: pe mu*nu6 mu w' = gam mu w'*D2) by (unfold gam; fold D2; field; lra).
 set (C := (pe mu*NN-gam mu w*DD)*/(D2*(cc mu w+cc mu w'))).
 assert (e8: cc mu w-cc mu w' = C). { unfold C. rewrite <- e6,<- e7,Rmult_minus_distr_l,n1,n2,<- E,<- E'. field. split; lra. }
 intros p o. unfold pen. cbv zeta. fold R1 R2 A B DD KK D1 D2. fold NN. fold C. destruct p,o; cbn [S6]; auto; try ring.
 - rewrite <- e1. ring. - rewrite <- e4. ring. - rewrite <- e8,<- e1,<- e2. ring. - rewrite <- e1,<- e2. ring. - rewrite <- e4,<- e5. ring. - rewrite <- e8,<- e1,<- e2. ring. - rewrite <- e8,<- e1,<- e2. ring. Qed.
End Dep.
End B.
