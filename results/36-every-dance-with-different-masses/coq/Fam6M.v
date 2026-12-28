(* Resultat VI : la famille des trajectoires issues d'une boite, pas a pas ; theoreme d'un vol. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool FunctionalExtensionality. From Bignums Require Import BigZ. From Coquelicot Require Import Coquelicot.
Require Import Num SuiteM FlotM CodeM JetsM PenteM DJetsM MajoM ArcM ValeurM PassesM EtatM PointM BoutsM BoutsOkM FinOkM Code6M Depart6M Vol6M.
Import ListNotations. Open Scope R_scope.
Definition dur (hs:list (BigZ.t*BigZ.t)) := fold_right (fun h t => hr (fst h) (snd h)+t) 0 hs.
Section Ok.
Variables P Sc : BigZ.t. Hypotheses (HS:(zz Sc = zz P-24)%Z)(HP:(40<=zz P)%Z).
Notation inb := (inb P Sc). Notation dans := (dans P Sc). Notation un := (un P).
Variable mu:ms. Variable cz:pa->pa->BigZ.t. Hypothesis Hcz : presque mu cz.
Variables iM iD : nat.
Variables (N0:nat) (n10 m90 d60:BigZ.t). Hypotheses (Hn0:zz n10 = (3*Z.of_nat (S N0))%Z)(H90:zz m90 = (9^Z.of_nat (S N0))%Z)(H60:zz d60 = (6*Z.of_nat (S N0))%Z).
Variables (N:nat) (n1 m9 d6:BigZ.t). Hypotheses (Hn:zz n1 = (3*Z.of_nat (S N))%Z)(H9:zz m9 = (9^Z.of_nat (S N))%Z)(H6:zz d6 = (6*Z.of_nat (S N))%Z).
Variable es : i4->BigZ.t. Hypothesis Hes : forall j, (0<=zz (es j))%Z.
Definition ta (j:i4) := /IZR (2^zz (es j)).
Lemma ta0 j : 0<ta j. Proof. apply Rinv_0_lt_compat,IZR_lt,Z.pow_pos_nonneg; [lia|apply Hes]. Qed.
(* deux points qui ne different que par les coordonnees i et j *)
Definition lien2 (y:v4->etat) (D:i4->eb) i j := forall z z', bx z -> bx z' -> (forall k, k<>i -> k<>j -> z k = z' k) ->
  exists d1 d2, dans d1 (D i) /\ dans d2 (D j) /\ forall p c, y z p c-y z' p c = d1 p c*(ta i*(z i-z' i))+d2 p c*(ta j*(z j-z' j)).
Record fam (y:v4->etat) (D:i4->eb) := { f_b : forall z, bx z -> bon (y z); f_x : lien2 y D K1 K2; f_y : lien2 y D K3 K4 }.
Definition mi (z z':v4) : v4 := fun i => match i with K1|K2 => z' i | _ => z i end.
Lemma mi_bx z z' : bx z -> bx z' -> bx (mi z z'). Proof. intros H H' [| | |]; unfold mi; auto. Qed.
Lemma fam_diff y D z z' : fam y D -> bx z -> bx z' -> exists d:i4->etat, (forall j, dans (d j) (D j)) /\ forall p c, y z p c-y z' p c = d K1 p c*(ta K1*(z K1-z' K1))+d K2 p c*(ta K2*(z K2-z' K2))+d K3 p c*(ta K3*(z K3-z' K3))+d K4 p c*(ta K4*(z K4-z' K4)).
Proof. intros F H H'. destruct (f_x _ _ F z (mi z z') H (mi_bx _ _ H H')) as [d1 [d2 [a1 [a2 E1]]]]. { intros [| | |]; unfold mi; congruence. }
 destruct (f_y _ _ F (mi z z') z' (mi_bx _ _ H H') H') as [d3 [d4 [a3 [a4 E2]]]]. { intros [| | |]; unfold mi; congruence. }
 exists (fun j => match j with K1 => d1|K2 => d2|K3 => d3|K4 => d4 end). split. intros [| | |]; auto. intros p c. specialize (E1 p c). specialize (E2 p c). unfold mi in E1,E2. lra. Qed.
Lemma gros_ok d D e t : inb d D -> (0<=zz e)%Z -> Rabs t<=1 -> Rabs (d*(/IZR (2^zz e)*t))*un<=IZR (zz (gros e D)).
Proof. intros [H _] He Ht. pose proof (un0 P HP) as U. unfold gros. rewrite BigZ.spec_succ,BigZ.spec_shiftr,BigZ.spec_add,BigZ.spec_abs. eapply Rle_trans; [|apply succ_div; exact He]. rewrite plus_IZR,abs_IZR. assert (Q: 0<IZR (2^zz e)) by (apply IZR_lt,Z.pow_pos_nonneg; lia).
 replace (d*(/IZR (2^zz e)*t)) with ((d*t)/IZR (2^zz e)) by (field; lra). unfold Rdiv. rewrite Rabs_mult,(Rabs_right (/IZR (2^zz e))) by (apply Rle_ge,Rlt_le,Rinv_0_lt_compat; auto). rewrite (Rmult_comm (Rabs (d*t))),Rmult_assoc,(Rmult_comm _ (/IZR (2^zz e))). apply Rmult_le_compat_l. apply Rlt_le,Rinv_0_lt_compat; auto.
 rewrite Rabs_mult. assert (A: Rabs d*un<=Rabs (IZR (zz (bm D)))+IZR (zz (be D))). { rewrite <- (Rabs_right un) at 1 by lra. rewrite <- Rabs_mult. replace (d*un) with ((d*un-IZR (zz (bm D)))+IZR (zz (bm D))) by ring. eapply Rle_trans; [apply Rabs_triang|]. lra. }
 pose proof (Rabs_pos d). assert (0<=Rabs d*un) by (apply Rmult_le_pos; lra). replace (Rabs d*Rabs t*un) with (Rabs d*un*Rabs t) by ring. rewrite <- (Rmult_1_r (_+_)). apply Rmult_le_compat; auto. apply Rabs_pos. Qed.
Lemma z4_IZR f : IZR (zz (z4 f)) = IZR (zz (f K1))+IZR (zz (f K2))+IZR (zz (f K3))+IZR (zz (f K4)). Proof. unfold z4. rewrite !BigZ.spec_add,!plus_IZR. reflexivity. Qed.
Lemma boite_ok y D c z : fam y D -> dans (y o4) c -> bx z -> dans (y z) (boite Sc es c D).
Proof. intros F H Hz p o. unfold boite. rewrite tab_ok. apply elarg_ok with (x := y o4 p o); auto. pose proof (un0 P HP) as U. destruct (fam_diff y D z o4 F Hz bx0) as [d [Hd E]]. rewrite E,z4_IZR. unfold o4. rewrite !Rminus_0_r.
 pose proof (gros_ok _ _ _ _ (Hd K1 p o) (Hes K1) (Hz K1)) as g1. pose proof (gros_ok _ _ _ _ (Hd K2 p o) (Hes K2) (Hz K2)) as g2. pose proof (gros_ok _ _ _ _ (Hd K3 p o) (Hes K3) (Hz K3)) as g3. pose proof (gros_ok _ _ _ _ (Hd K4 p o) (Hes K4) (Hz K4)) as g4. fold (ta K1) in g1. fold (ta K2) in g2. fold (ta K3) in g3. fold (ta K4) in g4.
 set (A1 := d K1 p o*(ta K1*z K1)) in *. set (A2 := d K2 p o*(ta K2*z K2)) in *. set (A3 := d K3 p o*(ta K3*z K3)) in *. set (A4 := d K4 p o*(ta K4*z K4)) in *.
 pose proof (Rabs_triang (A1+A2+A3) A4) as t1. pose proof (Rabs_triang (A1+A2) A3) as t2. pose proof (Rabs_triang A1 A2) as t3. assert (T: Rabs (A1+A2+A3+A4)<=Rabs A1+Rabs A2+Rabs A3+Rabs A4) by lra. apply (Rmult_le_compat_r un) in T; [|lra]. lra. Qed.
(* pente de G recalculee *)
Lemma gpen_ok y y' d1 d2 t1 t2 B D1 D2 : dans y B -> dans y' B -> bon y -> bon y' -> dans d1 D1 -> dans d2 D2 -> (forall p c, y p c-y' p c = d1 p c*t1+d2 p c*t2) ->
 exists e1 e2, dans e1 (gpen P Sc B D1) /\ dans e2 (gpen P Sc B D2) /\ forall p c, y p c-y' p c = e1 p c*t1+e2 p c*t2.
Proof. intros H H' By By' H1 H2 E.
 set (gm := fun p => 2*(y p CG*y' p CG)*/(y p CG+y' p CG)). set (m := fun p c => (y p c+y' p c)/2).
 set (e := fun (d:etat) p c => match c with CG => -(y p CG*y' p CG*gm p*(m p CX*d p CX+m p CY*d p CY)) | _ => d p c end).
 assert (G: forall p, inb (gm p) (B p CG)). { intro p. apply (inb_conv P Sc HP (y p CG) (y' p CG)); auto. destruct (proj1 By p) as [g0 _]. destruct (proj1 By' p) as [g0' _]. unfold gm. set (a := y p CG) in *. set (b := y' p CG) in *. unfold Rmin,Rmax. destruct (Rle_dec a b).
   split; apply Rmult_le_reg_r with (a+b); try lra; rewrite Rmult_assoc,Rinv_l by lra; nra. split; apply Rmult_le_reg_r with (a+b); try lra; rewrite Rmult_assoc,Rinv_l by lra; nra. }
 assert (M: forall p c, inb (m p c) (B p c)). { intros p c. apply (inb_conv P Sc HP (y p c) (y' p c)); auto. unfold m,Rmin,Rmax. destruct (Rle_dec (y p c) (y' p c)); lra. }
 assert (K: forall d D, dans d D -> dans (e d) (gpen P Sc B D)). { intros d D Hd p c. unfold gpen. rewrite tab_ok. unfold e. destruct c; try apply Hd. apply opp_ok; auto. apply mul_ok; auto. apply mul_ok; auto. apply mul_ok; auto. apply plus_ok; auto; apply mul_ok; auto. }
 exists (e d1),(e d2). split; [now apply K|]. split; [now apply K|]. intros p c. destruct c; unfold e; try apply E.
 destruct (proj1 By p) as [g0 g1]. destruct (proj1 By' p) as [g0' g1']. pose proof (E p CX) as X. pose proof (E p CY) as Yy.
 replace (-(y p CG*y' p CG*gm p*(m p CX*d1 p CX+m p CY*d1 p CY))*t1+-(y p CG*y' p CG*gm p*(m p CX*d2 p CX+m p CY*d2 p CY))*t2) with (-(y p CG*y' p CG*gm p*(m p CX*(d1 p CX*t1+d2 p CX*t2)+m p CY*(d1 p CY*t1+d2 p CY*t2)))) by ring.
 rewrite <- X,<- Yy. unfold gm,m. set (a := y p CG) in *. set (b := y' p CG) in *. set (x := y p CX) in *. set (u := y p CY) in *. set (x' := y' p CX) in *. set (u' := y' p CY) in *.
 replace (-(a*b*(2*(a*b)*/(a+b))*((x+x')/2*(x-x')+(u+u')/2*(u-u')))) with (-((b^2*(a^2*(x^2+u^2))-a^2*(b^2*(x'^2+u'^2)))*/(a+b))) by (field; lra). rewrite g1,g1'. field. lra. Qed.
(* un pas *)
Lemma et4_ok f : et4 f = true -> forall j, f j = true. Proof. unfold et4. rewrite !andb_true_iff. intros [[[a b] c] d] [| | |]; auto. Qed.
Lemma tab4_ok {T} (f:i4->T) j : tab4 f j = f j. Proof. destruct j; reflexivity. Qed.
Lemma pas4_ok al Q a b st D D' y : bonal P Sc mu al Q -> pas4 P Sc cz iM iD N n1 al (a,b) st D = Some D' -> (forall z, bx z -> dans (y z) st) -> fam y D ->
 0<hr a b /\ fam (fun z => saut mu (hr a b) (y z)) D' /\ forall z l', bx z -> Q (y z) [] l' -> arc mu (hr a b) (y z) (saut mu (hr a b) (y z)) l' /\ aire (saut mu (hr a b) (y z))<>0.
Proof. intros Hal. unfold pas4. set (Z := maj cz iM a b (hauts P st)). set (BD := tab4 (fun j => hauts P (D j))). set (W := tab4 (fun j => majD cz iD a b Z (BD j))). destruct (_ && _ && _ && _) eqn:K; [|discriminate]. rewrite !andb_true_iff in K. destruct K as [[[k1 k2] k3] k4].
 destruct (hpos a b k1 k2) as [a0 [b0 h0]]. assert (kD: forall j, okD cz a b Z (hauts P (D j)) (W j) = true). { intro j. pose proof (et4_ok _ k4 j) as q. cbv beta in q. unfold BD in q. now rewrite tab4_ok in q. }
 set (J := jets P Sc cz a b (b+1)%bigZ st N). destruct (al st (fin1 P Sc n1 (jc J) Z) (tube P Sc st Z)) as [[|]|] eqn:EA; try discriminate. intro R. injection R as <-. intros Hy F.
 assert (HM: forall z, bx z -> majo mu (hr a b) (y z) (fun p c => vq (Z p c)) /\ (forall p, vq (Z p CG)<=2*y z p CG)) by (intros z Hz; apply (okM_ok P Sc HP mu cz Hcz a b ltac:(lia) b0 (y z) st Z (Hy z Hz) k3)).
 assert (HB: forall z, bx z -> bon (saut mu (hr a b) (y z))). { intros z Hz. destruct (HM z Hz) as [m1 m2]. apply (reste_bon mu (hr a b) (y z) _ (Rlt_le _ _ h0) m1 (f_b _ _ F z Hz) m2 1). rewrite Rabs_R1. lra. }
 assert (HL: forall i j, lien2 y D i j -> lien2 (fun z => saut mu (hr a b) (y z)) (tab4 (fun j => fin1 P Sc n1 (dc (djets P Sc cz a b (b+1)%bigZ (direct J) (D j) N)) (W j))) i j).
 { intros i j L z z' Hz Hz' Ez. destruct (L z z' Hz Hz' Ez) as [d1 [d2 [h1 [h2 E]]]]. destruct (pas_gen P Sc HS HP mu cz Hcz N0 n10 m90 d60 Hn0 H90 H60 N n1 m9 d6 Hn H9 H6 a b a0 b0 h0 st Z (D i) (D j) (W i) (W j) k3 (kD i) (kD j) (y z) (y z') d1 d2 _ _ (Hy z Hz) (Hy z' Hz') h1 h2 E) as [e1 [e2 [g1 [g2 E']]]].
   exists e1,e2. rewrite !tab4_ok. auto. }
 split; auto. split. constructor; auto; apply HL; apply F.
 intros z l' Hz HQ. destruct (HM z Hz) as [m1 m2]. apply (Hal (hr a b) (y z) _ st (fin1 P Sc n1 (jc J) Z) (tube P Sc st Z) [] h0 m1 (f_b _ _ F z Hz) m2 (Hy z Hz)); auto.
 - apply (fin1_ok P Sc HS HP (coef mu (hr a b) (y z)) Z _ N n1); auto. intros p c. apply (bF mu (hr a b) (y z) _ (Rlt_le _ _ h0) m1). apply (jets_ok P Sc HS HP mu cz Hcz a b (b+1)%bigZ ltac:(lia) b0 (b1_ok b) (y z) st N (Hy z Hz)).
 - intros s Hs. apply (tube_ok P Sc HS HP mu (hr a b) (y z) Z st h0 m1 (Hy z Hz) s Hs). Qed.
Lemma etape_ok al Q a b c D c1 D1 y : bonal P Sc mu al Q -> etape P Sc es cz iM iD N0 n10 N n1 al (a,b) c D = Some (c1,D1) -> dans (y o4) c -> fam y D ->
 0<hr a b /\ dans (saut mu (hr a b) (y o4)) c1 /\ fam (fun z => saut mu (hr a b) (y z)) D1 /\ forall z l', bx z -> Q (y z) [] l' -> arc mu (hr a b) (y z) (saut mu (hr a b) (y z)) l' /\ aire (saut mu (hr a b) (y z))<>0.
Proof. intros Hal. unfold etape. destruct (pasc P Sc cz iM N0 n10 (a,b) c) as [c'|] eqn:E1; [|discriminate]. destruct (pas4 P Sc cz iM iD N n1 al (a,b) (boite Sc es c D) D) as [D'|] eqn:E2; [|discriminate]. intro R. injection R as <- <-. intros Hc F.
 destruct (pasc_ok P Sc HS HP mu cz Hcz iM N0 n10 m90 d60 Hn0 H90 H60 a b c c' (y o4) E1 Hc (f_b _ _ F _ bx0)) as [Hc' B0]. destruct (pas4_ok al Q a b _ D D' y Hal E2 (fun z Hz => boite_ok y D c z F Hc Hz) F) as [h0 [F' A]]. split; auto. split; auto. split; auto.
 set (y1 := fun z => saut mu (hr a b) (y z)) in *. assert (HB: forall z, bx z -> dans (y1 z) (boite Sc es c' D')) by (intros z Hz; now apply boite_ok).
 constructor. apply F'.
 - intros z z' Hz Hz' Ez. destruct (f_x _ _ F' z z' Hz Hz' Ez) as [d1 [d2 [h1 [h2 E]]]]. rewrite !tab4_ok. eapply gpen_ok; eauto; apply F'; auto.
 - intros z z' Hz Hz' Ez. destruct (f_y _ _ F' z z' Hz Hz' Ez) as [d1 [d2 [h1 [h2 E]]]]. rewrite !tab4_ok. eapply gpen_ok; eauto; apply F'; auto. Qed.
Lemma trajet_ok hs : forall c D c1 D1 y, trajet P Sc es cz iM iD N0 n10 N n1 hs c D = Some (c1,D1) -> dans (y o4) c -> fam y D ->
 0<=dur hs /\ dans (iter mu hs (y o4)) c1 /\ fam (fun z => iter mu hs (y z)) D1 /\ forall z T0 x k, bx z -> arc mu T0 x (y z) k -> aire (y z)<>0 -> arc mu (T0+dur hs) x (iter mu hs (y z)) k /\ aire (iter mu hs (y z))<>0.
Proof. induction hs as [|[a b] hs IH]; intros c D c1 D1 y; cbn [trajet iter dur fold_right].
 - intro R. injection R as <- <-. intros Hc F. split. lra. split; auto. split; auto. intros z T0 x k _ A NZ. rewrite Rplus_0_r. auto.
 - destruct (etape P Sc es cz iM iD N0 n10 N n1 (alB P Sc) (a,b) c D) as [[c' D']|] eqn:E; [|discriminate]. intros R Hc F. destruct (etape_ok _ _ a b c D c' D' y (bonal_B P Sc HS HP mu) E Hc F) as [h0 [Hc' [F' A]]].
   destruct (IH c' D' c1 D1 _ R Hc' F') as [d0 [q1 [q2 q3]]]. fold (dur hs). cbn [fst snd]. split. lra. split; auto. split; auto. intros z T0 x k Hz A0 NZ. destruct (A z [] Hz eq_refl) as [A1 NZ1]. rewrite <- Rplus_assoc. apply (q3 z (T0+hr a b) x k Hz); auto.
   rewrite <- (app_nil_r k). now apply arc_app with (y z). Qed.
End Ok.
