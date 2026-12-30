(* Une suite de pas de calcul pendant laquelle l'aire reste positive, avec une borne qui ne depend que des boites ; puis le dernier pas, a temps libre. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool FunctionalExtensionality. From Bignums Require Import BigZ. From Coquelicot Require Import Coquelicot.
Require Import Num Suite Flot Code Jets Pente DJets Majo Arc Valeur Passes Etat Point Bouts BoutsOk FinOk Code6 Depart6 Vol6 Fam6 Lien6 Norm6 Forme6 Unic6 DepE ArrE.
Import ListNotations. Open Scope R_scope.
Definition tenu (M T:R) (y y':etat) := 0<T /\ exists f d, 0<d /\ sol 1 f (-d) (T+d) /\ f 0 = y /\ f T = y' /\ forall t, 0<=t<=T -> 0<aire (f t) /\ forall p c, Rabs (f t p c)<=M.
Lemma tenu_app M1 M2 T1 T2 x y z : 0<=M1 -> 0<=M2 -> tenu M1 T1 x y -> tenu M2 T2 y z -> tenu (M1+M2) (T1+T2) x z.
Proof. intros m1 m2 [P1 [f [d1 [D1 [S1 [F0 [F1 I1]]]]]]] [P2 [g [d2 [D2 [S2 [G0 [G1 I2]]]]]]]. split. lra.
 set (d := Rmin d1 d2). assert (Hd: 0<d<=d1 /\ d<=d2) by (unfold d; split; [split; [apply Rmin_pos; auto|apply Rmin_l]|apply Rmin_r]).
 exists (fun t => if Rle_dec t T1 then f t else g (t-T1)),d. split. lra. split; [|split; [|split]].
 - apply (colle_sol 1 f (fun t => g (t-T1)) T1 (-d) (T1+T2+d) d); try lra. eapply sol_inc; [| |exact S1]; lra. eapply sol_inc; [| |apply (sol_dec 1 g _ _ T1 S2)]; lra. rewrite F1. replace (T1-T1) with 0 by ring. now rewrite G0.
 - destruct (Rle_dec 0 T1); [auto|lra]. - destruct (Rle_dec (T1+T2) T1); [lra|]. replace (T1+T2-T1) with T2 by ring. auto.
 - intros t Ht. destruct (Rle_dec t T1). destruct (I1 t ltac:(lra)) as [a b]. split; auto. intros p c. pose proof (b p c). lra. destruct (I2 (t-T1) ltac:(lra)) as [a b]. split; auto. intros p c. pose proof (b p c). lra. Qed.
Section Ok.
Variables P Sc : BigZ.t. Hypotheses (HS:(zz Sc = zz P-24)%Z)(HP:(40<=zz P)%Z).
Notation inb := (inb P Sc). Notation dans := (dans P Sc). Notation un := (un P).
Variable cz:pa->pa->BigZ.t. Hypothesis Hcz : forall p q, IZR (zz (cz p q)) = cr 1 p q.
Variables iM iD : nat.
Variables (N0:nat) (n10 m90 d60:BigZ.t). Hypotheses (Hn0:zz n10 = (3*Z.of_nat (S N0))%Z)(H90:zz m90 = (9^Z.of_nat (S N0))%Z)(H60:zz d60 = (6*Z.of_nat (S N0))%Z).
Variables (N:nat) (n1 m9 d6:BigZ.t). Hypotheses (Hn:zz n1 = (3*Z.of_nat (S N))%Z)(H9:zz m9 = (9^Z.of_nat (S N))%Z)(H6:zz d6 = (6*Z.of_nat (S N))%Z).
Variable es : i4->BigZ.t. Hypothesis Hes : forall j, (0<=zz (es j))%Z.
Notation fam := (fam P Sc es). Notation ta := (ta es).
Definition alE (st st1 T:eb) : option (list nat) := match sgn (aireB P Sc T) with Gt => Some [] | _ => None end.
Lemma bonal_E : bonal P Sc 1 alE (fun _ l l' => l' = l).
Proof. intros h y M st st1 T l h0 HM By Hg H0 H1 HT E. apply (bonal_B P Sc HS HP 1 h y M st st1 T l h0 HM By Hg H0 H1 HT). unfold alE in E. unfold alB. destruct (sgn (aireB P Sc T)); try discriminate. exact E. Qed.
Lemma pas_tenu a b (y:etat) st Z : 0<hr a b -> dans y st -> bon y -> majo 1 (hr a b) y (fun p c => vq (Z p c)) -> (forall p, vq (Z p CG)<=2*y p CG) -> alE st st (tube P Sc st Z) = Some [] -> tenu (MB P (tube P Sc st Z)) (hr a b) y (saut 1 (hr a b) y).
Proof. intros h0 Hy By HM Hg EA. split; auto. exists (fun t => Y 1 (hr a b) y (t/hr a b)),(hr a b). split; auto. split; [|split; [|split]].
 - eapply sol_inc; [| |apply (sol_Y 1 (hr a b) y _ h0 HM By Hg)]; lra. - unfold Rdiv. rewrite Rmult_0_l. apply Y0. - unfold saut. f_equal. field. lra.
 - intros t Ht. assert (S: 0<=t/hr a b<=1). { split. apply Rmult_le_reg_r with (hr a b); auto. unfold Rdiv. rewrite Rmult_assoc,Rinv_l by lra. lra. apply Rmult_le_reg_r with (hr a b); auto. unfold Rdiv. rewrite Rmult_assoc,Rinv_l by lra. lra. }
   pose proof (tube_ok P Sc HS HP 1 (hr a b) y Z st h0 HM Hy _ S) as T. split. pose proof (sgn_ok P Sc HP _ _ (aire_ok P Sc HS HP _ _ T)) as K. unfold alE in EA. destruct (sgn (aireB P Sc (tube P Sc st Z))); try discriminate. exact K. now apply MB_ok with (Sc := Sc). Qed.
Lemma etape_tenu a b c D c1 D1 : etape P Sc es cz iM iD N0 n10 N n1 alE (a,b) c D = Some (c1,D1) ->
 exists M, 0<=M /\ forall y, dans (y o4) c -> fam y D -> forall z, bx z -> tenu M (hr a b) (y z) (saut 1 (hr a b) (y z)).
Proof. unfold etape. destruct (pasc P Sc cz iM N0 n10 (a,b) c) as [c'|]; [|discriminate]. set (st := boite Sc es c D). destruct (pas4 P Sc cz iM iD N n1 alE (a,b) st D) as [D'|] eqn:E2; [|discriminate]. intros _.
 unfold pas4 in E2. set (Z := maj cz iM a b (hauts P st)) in *. destruct (_ && _ && _ && _) eqn:K in E2; [|discriminate]. rewrite !andb_true_iff in K. destruct K as [[[k1 k2] k3] _]. destruct (hpos a b k1 k2) as [a0 [b0 h0]].
 exists (MB P (tube P Sc st Z)). split. apply MB0. intros y Hc F z Hz. assert (Hy: dans (y z) st) by (apply (boite_ok P Sc HS HP N0 n10 m90 d60 Hn0 H90 H60 N n1 m9 d6 Hn H9 H6 es Hes y D c z F Hc Hz)).
 destruct (okM_ok P Sc HP 1 cz Hcz a b ltac:(lia) b0 (y z) st Z Hy k3) as [m1 m2]. apply pas_tenu; auto. apply (f_b _ _ _ _ _ F z Hz). unfold alE in *. destruct (sgn (aireB P Sc (tube P Sc st Z))); try discriminate. reflexivity. Qed.
Fixpoint trajE (hs:list (BigZ.t*BigZ.t)) (c:eb) (D:i4->eb) := match hs with [] => Some (c,D) | h::hs => match etape P Sc es cz iM iD N0 n10 N n1 alE h c D with Some (c1,D1) => trajE hs c1 D1 | None => None end end.
Lemma trajE_ok hs : forall c D c1 D1, trajE hs c D = Some (c1,D1) -> exists M, 0<=M /\ forall y, dans (y o4) c -> fam y D ->
 0<=dur hs /\ dans (iter 1 hs (y o4)) c1 /\ fam (fun z => iter 1 hs (y z)) D1 /\ forall z T0 x M0, bx z -> 0<=M0 -> tenu M0 T0 x (y z) -> tenu (M0+M) (T0+dur hs) x (iter 1 hs (y z)).
Proof. induction hs as [|[a b] hs IH]; intros c D c1 D1; cbn [trajE iter dur fold_right].
 - intro R. injection R as <- <-. exists 0. split. lra. intros y Hc F. split. lra. split; auto. split; auto. intros z T0 x M0 _ _ A. now rewrite !Rplus_0_r.
 - destruct (etape P Sc es cz iM iD N0 n10 N n1 alE (a,b) c D) as [[c' D']|] eqn:E; [|discriminate]. intro R. destruct (etape_tenu a b c D c' D' E) as [M1 [m1 A1]]. destruct (IH c' D' c1 D1 R) as [M2 [m2 A2]]. exists (M1+M2). split. lra. intros y Hc F.
   destruct (etape_ok P Sc HS HP cz Hcz iM iD N0 n10 m90 d60 Hn0 H90 H60 N n1 m9 d6 Hn H9 H6 es Hes _ _ a b c D c' D' y bonal_E E Hc F) as [h0 [Hc' [F' _]]]. destruct (A2 (fun z => saut 1 (hr a b) (y z)) Hc' F') as [d0 [q1 [q2 q3]]]. fold (dur hs). cbn [fst snd]. split. lra. split; auto. split; auto.
   intros z T0 x M0 Hz m0 T. replace (M0+(M1+M2)) with ((M0+M1)+M2) by ring. replace (T0+(hr a b+dur hs)) with ((T0+hr a b)+dur hs) by ring. apply q3; auto. lra. apply tenu_app with (y z); auto. Qed.
(* dernier pas *)
Lemma fin_base a b (h0:0<hr a b) (b0:(0<=zz b)%Z) (a0:(0<zz a)%Z) st Z D1 D2 W1 W2 (y y' d1 d2:etat) t1 t2 s sB : okM P cz a b st (hauts P st) Z = true -> okD cz a b Z (hauts P D1) W1 = true -> okD cz a b Z (hauts P D2) W2 = true ->
 dans y st -> dans y' st -> dans d1 D1 -> dans d2 D2 -> (forall p c, y p c-y' p c = d1 p c*t1+d2 p c*t2) -> inb s sB -> oks P sB = true ->
 let J := jets P Sc cz a b (b+1)%bigZ st N in let Dj := fun D => dc (djets P Sc cz a b (b+1)%bigZ (direct J) D N) in
 dans (Y 1 (hr a b) y s) (evalB P Sc m9 d6 sB (jc J) Z) /\ dans (Y 1 (hr a b) y' s) (evalB P Sc m9 d6 sB (jc J) Z) /\
 exists G1 G2, dans G1 (evalB P Sc m9 d6 sB (Dj D1) W1) /\ dans G2 (evalB P Sc m9 d6 sB (Dj D2) W2) /\ forall p c, Y 1 (hr a b) y s p c-Y 1 (hr a b) y' s p c = G1 p c*t1+G2 p c*t2.
Proof. intros K3 K4 K5 Hy Hy' H1 H2 HD Hs Ks J Dj. pose proof (oks_ok P Sc HP N m9 d6 H9 H6 s sB Hs Ks) as s0. destruct (okM_ok P Sc HP 1 cz Hcz a b ltac:(lia) b0 y st Z Hy K3) as [HM Hg]. destruct (okM_ok P Sc HP 1 cz Hcz a b ltac:(lia) b0 y' st Z Hy' K3) as [HM' Hg'].
 assert (Zp: forall p c, 0<=vq (Z p c)) by (intros; apply HM).
 pose proof (okD_ok P Sc HP 1 cz Hcz a b ltac:(lia) b0 d1 D1 Z W1 H1 Zp K4) as HW1. pose proof (okD_ok P Sc HP 1 cz Hcz a b ltac:(lia) b0 d2 D2 Z W2 H2 Zp K5) as HW2.
 pose proof (jets_ok P Sc HS HP 1 cz Hcz a b (b+1)%bigZ ltac:(lia) b0 (b1_ok b) y st N Hy) as RJ. pose proof (jets_ok P Sc HS HP 1 cz Hcz a b (b+1)%bigZ ltac:(lia) b0 (b1_ok b) y' st N Hy') as RJ'.
 pose proof (djets_ok P Sc HS HP 1 cz Hcz a b (b+1)%bigZ ltac:(lia) b0 (b1_ok b) y y' d1 J N RJ RJ' D1 H1) as RD1. pose proof (djets_ok P Sc HS HP 1 cz Hcz a b (b+1)%bigZ ltac:(lia) b0 (b1_ok b) y y' d2 J N RJ RJ' D2 H2) as RD2.
 split. { apply (evalB_ok P Sc HS HP N m9 d6 H9 H6 (coef 1 (hr a b) y) Z); auto. intros p c. apply (bF 1 (hr a b) y _ (Rlt_le _ _ h0) HM). apply RJ. }
 split. { apply (evalB_ok P Sc HS HP N m9 d6 H9 H6 (coef 1 (hr a b) y') Z); auto. intros p c. apply (bF 1 (hr a b) y' _ (Rlt_le _ _ h0) HM'). apply RJ'. }
 exists (fun p c => PSeries (dcoef 1 (hr a b) (coef 1 (hr a b) y) (coef 1 (hr a b) y') d1 p c) s),(fun p c => PSeries (dcoef 1 (hr a b) (coef 1 (hr a b) y) (coef 1 (hr a b) y') d2 p c) s).
 split. { apply (evalB_ok P Sc HS HP N m9 d6 H9 H6 (dcoef 1 (hr a b) (coef 1 (hr a b) y) (coef 1 (hr a b) y') d1) W1); auto. intros p c n. apply (majoreD 1 (hr a b) (Rlt_le _ _ h0) y y' d1 _ _ HM HM' HW1). apply RD1. }
 split. { apply (evalB_ok P Sc HS HP N m9 d6 H9 H6 (dcoef 1 (hr a b) (coef 1 (hr a b) y) (coef 1 (hr a b) y') d2) W2); auto. intros p c n. apply (majoreD 1 (hr a b) (Rlt_le _ _ h0) y y' d2 _ _ HM HM' HW2). apply RD2. }
 intros p c. apply (pente_s 1 (hr a b) y y' d1 d2 t1 t2 _ _ _ s (Rlt_le _ _ h0) HM HM' HW1 HW2 HD). rewrite Rabs_right; lra. Qed.
Variables q1 q2 : BigZ.t. Hypotheses (Q1:(0<=zz q1)%Z)(Q2:(0<=zz q2)%Z).
Variable hB:bo. Hypothesis HhB : inb hs hB.
Variable b3:bool.
Definition fin4E (h:BigZ.t*BigZ.t) (s:bo) (st:eb) (D:i4->eb) : option ((i4->i5->bo)*(i5->bo)) := let (a,b) := h in let B := hauts P st in let Z := maj cz iM a b B in
  let BD := tab4 (fun j => hauts P (D j)) in let W := tab4 (fun j => majD cz iD a b Z (BD j)) in
  if BigZ.ltb 0 a && BigZ.leb 0 b && okM P cz a b st B Z && et4 (fun j => okD cz a b Z (BD j) (W j)) && oks P s then
    let J := jets P Sc cz a b (b+1) st N in let F := direct J in let y := evalB P Sc m9 d6 s (jc J) Z in
    match sgn (aireB P Sc (pmB b3 (tubeF P Sc st Z))),sgn (vradB P Sc hB (pmB b3 y)) with Gt,Lt =>
      Some (tab4 (fun j => darrEB q1 q2 P Sc hB b3 y (evalB P Sc m9 d6 s (dc (djets P Sc cz a b (b+1) F (D j) N)) (W j))),darrEB q1 q2 P Sc hB b3 y (acc6 P Sc cz a b y)) | _,_ => None end
  else None.
Notation arrE := (arrE q1 q2 b3).
Lemma fin4E_ok a b sB st D M Ms : fin4E (a,b) sB st D = Some (M,Ms) -> exists B, 0<=B /\ forall y, (forall z, bx z -> dans (y z) st) -> fam y D ->
 0<hr a b /\ (forall z z' s, bx z -> bx z' -> inb s sB -> exists T:i4->i5->R, (forall j i, inb (T j i) (M j i)) /\ forall i, arrE (Y 1 (hr a b) (y z) s) i-arrE (Y 1 (hr a b) (y z') s) i = s4 (fun j => T j i*(ta j*(z j-z' j)))) /\
 (forall z s s', bx z -> inb s sB -> inb s' sB -> exists Ts:i5->R, (forall i, inb (Ts i) (Ms i)) /\ forall i, arrE (Y 1 (hr a b) (y z) s) i-arrE (Y 1 (hr a b) (y z) s') i = Ts i*(s-s')) /\
 (forall z s, bx z -> inb s sB -> 0<s<=9/8 /\ bon (Y 1 (hr a b) (y z) s) /\ vrad (nat3 b3 (Y 1 (hr a b) (y z) s))<0 /\ exists f d, 0<d /\ sol 1 f (-d) (hr a b*s+d) /\ f 0 = y z /\ f (hr a b*s) = Y 1 (hr a b) (y z) s /\ forall t, 0<=t<=hr a b*s -> 0<aire (nat3 b3 (f t)) /\ forall p c, Rabs (f t p c)<=B).
Proof. unfold fin4E. set (Z := maj cz iM a b (hauts P st)). set (BD := tab4 (fun j => hauts P (D j))). set (W := tab4 (fun j => majD cz iD a b Z (BD j))). destruct (_ && _ && _ && _ && _) eqn:K; [|discriminate]. rewrite !andb_true_iff in K. destruct K as [[[[k1 k2] k3] k4] k5].
 destruct (hpos a b k1 k2) as [a0 [b0 h0]]. assert (kD: forall j, okD cz a b Z (hauts P (D j)) (W j) = true). { intro j. pose proof (et4_ok _ k4 j) as q. cbv beta in q. unfold BD in q. now rewrite tab4_ok in q. }
 set (J := jets P Sc cz a b (b+1)%bigZ st N). set (yB := evalB P Sc m9 d6 sB (jc J) Z). destruct (sgn (aireB P Sc (pmB b3 (tubeF P Sc st Z)))) eqn:Esg; try discriminate. destruct (sgn (vradB P Sc hB (pmB b3 yB))) eqn:Ev; try discriminate.
 intro R. injection R as <- <-. exists (MB P (tubeF P Sc st Z)). split. apply MB0. intros y Hy F.
 assert (HM: forall z, bx z -> majo 1 (hr a b) (y z) (fun p c => vq (Z p c)) /\ (forall p, vq (Z p CG)<=2*y z p CG)) by (intros z Hz; apply (okM_ok P Sc HP 1 cz Hcz a b ltac:(lia) b0 (y z) st Z (Hy z Hz) k3)).
 assert (S0: forall s, inb s sB -> 0<s<=9/8) by (intros s Hs; apply (oks_ok P Sc HP N m9 d6 H9 H6 s sB Hs k5)).
 assert (HV: forall z s, bx z -> inb s sB -> dans (Y 1 (hr a b) (y z) s) yB). { intros z s Hz Hs. destruct (HM z Hz) as [m1 m2]. apply (evalB_ok P Sc HS HP N m9 d6 H9 H6 (coef 1 (hr a b) (y z)) Z); auto. intros p c. apply (bF 1 (hr a b) (y z) _ (Rlt_le _ _ h0) m1). apply (jets_ok P Sc HS HP 1 cz Hcz a b (b+1)%bigZ ltac:(lia) b0 (b1_ok b) (y z) st N (Hy z Hz)). }
 split; auto. split; [|split].
 - intros z z' s Hz Hz' Hs. assert (HL: forall i j zz1 zz2, lien2 P Sc es y D i j -> bx zz1 -> bx zz2 -> (forall k, k<>i -> k<>j -> zz1 k = zz2 k) -> exists T1 T2:i5->R, (forall l, inb (T1 l) (darrEB q1 q2 P Sc hB b3 yB (evalB P Sc m9 d6 sB (dc (djets P Sc cz a b (b+1)%bigZ (direct J) (D i) N)) (W i)) l)) /\
     (forall l, inb (T2 l) (darrEB q1 q2 P Sc hB b3 yB (evalB P Sc m9 d6 sB (dc (djets P Sc cz a b (b+1)%bigZ (direct J) (D j) N)) (W j)) l)) /\ forall l, arrE (Y 1 (hr a b) (y zz1) s) l-arrE (Y 1 (hr a b) (y zz2) s) l = T1 l*(ta i*(zz1 i-zz2 i))+T2 l*(ta j*(zz1 j-zz2 j))).
   { intros i j u u' L Hu Hu' Ez. destruct (L u u' Hu Hu' Ez) as [d1 [d2 [h1 [h2 E]]]]. destruct (fin_base a b h0 b0 a0 st Z (D i) (D j) (W i) (W j) (y u) (y u') d1 d2 _ _ s sB k3 (kD i) (kD j) (Hy u Hu) (Hy u' Hu') h1 h2 E Hs k5) as [v1 [v2 [G1 [G2 [g1 [g2 EG]]]]]].
     exists (darrE q1 q2 b3 (Y 1 (hr a b) (y u) s) (Y 1 (hr a b) (y u') s) G1),(darrE q1 q2 b3 (Y 1 (hr a b) (y u) s) (Y 1 (hr a b) (y u') s) G2). split; [|split]. intro l. now apply darrEB_ok. intro l. now apply darrEB_ok. apply darrE_ok. exact EG. }
   destruct (HL K1 K2 z (mi z z') (f_x _ _ _ _ _ F) Hz (mi_bx _ _ Hz Hz')) as [T1 [T2 [a1 [a2 E1]]]]. { intros [| | |]; unfold mi; congruence. }
   destruct (HL K3 K4 (mi z z') z' (f_y _ _ _ _ _ F) (mi_bx _ _ Hz Hz') Hz') as [T3 [T4 [a3 [a4 E2]]]]. { intros [| | |]; unfold mi; congruence. }
   exists (fun j => match j with K1=>T1|K2=>T2|K3=>T3|K4=>T4 end). split. intros [| | |] i; rewrite tab4_ok; auto. intro i. specialize (E1 i). specialize (E2 i). unfold s4. unfold mi in E1,E2. lra.
 - intros z s s' Hz Hs Hs'. destruct (HM z Hz) as [m1 m2]. pose proof (S0 s Hs) as s0. pose proof (S0 s' Hs') as s0'.
   assert (X3: exists D3:etat, forall p c, Y 1 (hr a b) (y z) s p c-Y 1 (hr a b) (y z) s' p c = D3 p c*(s-s') /\ inb (D3 p c) (acc6 P Sc cz a b yB p c)).
   { apply (choix15 (fun p c d => Y 1 (hr a b) (y z) s p c-Y 1 (hr a b) (y z) s' p c = d*(s-s') /\ inb d (acc6 P Sc cz a b yB p c))). intros p c.
     assert (DR: forall u, Rmin s' s<=u<=Rmax s' s -> is_derive (fun u => Y 1 (hr a b) (y z) u p c) u (hr a b*champ 1 (Y 1 (hr a b) (y z) u) p c)).
     { intros u Hu. apply (dY 1 (hr a b) (y z) _ h0 m1). rewrite Rabs_right; unfold Rmin,Rmax in Hu; destruct (Rle_dec s' s); lra. }
     destruct (MVT_gen (fun u => Y 1 (hr a b) (y z) u p c) s' s (fun u => hr a b*champ 1 (Y 1 (hr a b) (y z) u) p c)) as [xi [Hxi Exi]].
     - intros u Hu. apply DR. lra. - intros u Hu. apply continuity_pt_filterlim. apply (ex_derive_continuous (fun u => Y 1 (hr a b) (y z) u p c)). eexists. now apply DR.
     - exists (hr a b*champ 1 (Y 1 (hr a b) (y z) xi) p c). split; [exact Exi|]. apply acc6_ok; auto. lia. apply HV; auto. now apply (inb_conv P Sc HP s' s). }
   destruct X3 as [D3 HD3]. exists (darrE q1 q2 b3 (Y 1 (hr a b) (y z) s) (Y 1 (hr a b) (y z) s') D3). split. intro i. apply darrEB_ok; auto. intros p c. apply HD3.
   intro i. pose proof (darrE_ok q1 q2 b3 (Y 1 (hr a b) (y z) s) (Y 1 (hr a b) (y z) s') D3 (fun _ _ => 0) (s-s') 0) as Q. rewrite Q. ring. intros p c. rewrite (proj1 (HD3 p c)). ring.
 - intros z s Hz Hs. destruct (HM z Hz) as [m1 m2]. pose proof (S0 s Hs) as s0. split; auto. split. apply (reste_bon 1 (hr a b) (y z) _ (Rlt_le _ _ h0) m1 (f_b _ _ _ _ _ F z Hz) m2 s). rewrite Rabs_right; lra.
   split. { pose proof (sgn_ok P Sc HP _ _ (vradB_ok P Sc HS HP hB HhB _ _ (pmB_ok P Sc b3 _ _ (HV z s Hz Hs)))) as K. rewrite Ev in K. exact K. }
   exists (fun t => Y 1 (hr a b) (y z) (t/hr a b)),(hr a b/2). split. lra. assert (hr a b*s<=hr a b*(9/8)) by (apply Rmult_le_compat_l; lra). split; [|split; [|split]].
   + eapply sol_inc; [| |apply (sol_Y 1 (hr a b) (y z) _ h0 m1 (f_b _ _ _ _ _ F z Hz) m2)]; lra. + unfold Rdiv. rewrite Rmult_0_l. apply Y0. + f_equal. field. lra.
   + intros t Ht. assert (S: 0<=t/hr a b<=9/8). { split; apply Rmult_le_reg_r with (hr a b); auto; unfold Rdiv; rewrite ?(Rmult_assoc t),?Rinv_l by lra; lra. }
     pose proof (tubeF_ok P Sc HS HP 1 (hr a b) (y z) Z st h0 m1 (Hy z Hz) _ S) as T. split. pose proof (sgn_ok P Sc HP _ _ (aire_ok P Sc HS HP _ _ (pmB_ok P Sc b3 _ _ T))) as K. rewrite Esg in K. exact K. now apply MB_ok with (Sc := Sc). Qed.
End Ok.
