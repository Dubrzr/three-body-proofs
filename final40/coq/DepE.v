(* Un etat voisin du triangle equilateral qui tombe : la carte SE, ses barres d'erreur et ses pentes.
   Les cotes : e3 = 1+z, e2 = o+o'z avec o = -1/2+i r, r = sqrt(3)/2, z = w1+i w2. Les vitesses : a = v+i w0, eta = w3+i w4, e3' = a+eta, e2' = o a+o' eta.
   w0 est choisi pour que le moment cinetique soit nul, et v<0 pour que l'energie soit h. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool FunctionalExtensionality. From Bignums Require Import BigZ. From Coquelicot Require Import Coquelicot.
Require Import Num Suite Flot Code Jets Pente DJets Majo Arc Valeur Passes Etat Point Bouts BoutsOk FinOk Code6 Depart6 Vol6 Fam6.
Import ListNotations. Open Scope R_scope.
Definition hs := sqrt (3/4).
Lemma hs2 : hs*hs = 3/4. Proof. apply sqrt_sqrt. lra. Qed.
Lemma hs0 : 0<hs. Proof. apply sqrt_lt_R0. lra. Qed.
(* la forme lineaire (o a + o' b pour A2, a+b pour A3) appliquee a deux nombres complexes *)
Definition cotx (a1 a2 b1 b2:R) (p:pa) := match p with A3 => a1+b1 | A2 => -((a1+b1)/2)+hs*(b2-a2) | A1 => (a1+b1)/2+hs*(b2-a2) end.
Definition coty (a1 a2 b1 b2:R) (p:pa) := match p with A3 => a2+b2 | A2 => -((a2+b2)/2)+hs*(a1-b1) | A1 => (a2+b2)/2+hs*(a1-b1) end.
Definition xE (w:v4) p := cotx 1 0 (w K1) (w K2) p. Definition yE (w:v4) p := coty 1 0 (w K1) (w K2) p.
Definition r2E (w:v4) p := xE w p*xE w p+yE w p*yE w p.
Definition gE (w:v4) p := /sqrt (r2E w p).
Definition w0E (w:v4) := w K2*w K3-w K1*w K4.
Definition GE (w:v4) := gE w A3+(gE w A2+gE w A1).
Definition nE (h:R) (w:v4) := 2*(h+GE w)-(w K3*w K3+(w K4*w K4+w0E w*w0E w)).
Definition vE (h:R) (w:v4) := -sqrt (nE h w).
Definition SE (h:R) (w:v4) : etat := fun p o => match o with CX => xE w p | CY => yE w p | CG => gE w p
 | CU => cotx (vE h w) (w0E w) (w K3) (w K4) p | CV => coty (vE h w) (w0E w) (w K3) (w K4) p end.
Definition sainE (h:R) (w:v4) := (forall p, 0<r2E w p) /\ 0<nE h w.
Lemma bon_SE h w : sainE h w -> bon (SE h w).
Proof. intros [H _]. split. - intro p. cbn [SE]. pose proof (sqrt_lt_R0 _ (H p)) as s0. split. now apply Rinv_0_lt_compat. pose proof (sqrt_sqrt _ (Rlt_le _ _ (H p))) as q. replace (xE w p^2+yE w p^2) with (r2E w p) by (unfold r2E; ring). rewrite <- q. unfold gE. field. lra.
 - cbn [SE]. unfold xE,yE,cotx,coty. repeat split; field. Qed.
Lemma mom_cot v w0 e1 e2 x1 x2 : w0 = x2*e1-x1*e2 ->
 (cotx 1 0 x1 x2 A3*coty v w0 e1 e2 A3-coty 1 0 x1 x2 A3*cotx v w0 e1 e2 A3)+(cotx 1 0 x1 x2 A2*coty v w0 e1 e2 A2-coty 1 0 x1 x2 A2*cotx v w0 e1 e2 A2)+(cotx 1 0 x1 x2 A1*coty v w0 e1 e2 A1-coty 1 0 x1 x2 A1*cotx v w0 e1 e2 A1) = 0.
Proof. intros ->. unfold cotx,coty. transitivity (3/2*((1+x1)*((x2*e1-x1*e2)+e2)-x2*(v+e1))+2*(hs*hs)*(x2*(v-e1)-(1-x1)*(e2-(x2*e1-x1*e2)))). field. rewrite hs2. field. Qed.
Lemma nrm_cot a1 a2 b1 b2 : (cotx a1 a2 b1 b2 A3*cotx a1 a2 b1 b2 A3+coty a1 a2 b1 b2 A3*coty a1 a2 b1 b2 A3)+(cotx a1 a2 b1 b2 A2*cotx a1 a2 b1 b2 A2+coty a1 a2 b1 b2 A2*coty a1 a2 b1 b2 A2)+(cotx a1 a2 b1 b2 A1*cotx a1 a2 b1 b2 A1+coty a1 a2 b1 b2 A1*coty a1 a2 b1 b2 A1) = 3*(a1*a1+a2*a2+(b1*b1+b2*b2)).
Proof. unfold cotx,coty. pose proof hs2 as H. transitivity (3/2*((a1+b1)*(a1+b1)+(a2+b2)*(a2+b2))+2*(hs*hs)*((b2-a2)*(b2-a2)+(a1-b1)*(a1-b1))). field. rewrite H. field. Qed.
Section B.
Variables P Sc : BigZ.t. Hypotheses (HS:(zz Sc = zz P-24)%Z)(HP:(40<=zz P)%Z).
Notation inb := (inb P Sc). Notation dans := (dans P Sc). Notation un := (un P).
Notation mul := (mul P Sc). Notation plus := (plus Sc). Notation moins := (moins Sc).
Definition hsB : bo := racb P Sc (ex Sc (3*BigZ.shiftl 1 (P-2))%bigZ).
Lemma hsB_ok : inb hs hsB.
Proof. unfold hs,hsB. assert (E: IZR (zz (3*BigZ.shiftl 1 (P-2))%bigZ)/un = 3/4). { rewrite BigZ.spec_mul,shl by (rewrite BigZ.spec_sub; bz; lia). rewrite BigZ.spec_sub. bz. unfold Num.un. replace (zz P) with ((zz P-2)+2)%Z at 2 by lia. rewrite Z.pow_add_r by lia. rewrite !mult_IZR. assert (0<IZR (2^(zz P-2))) by (apply IZR_lt,Z.pow_pos_nonneg; lia). change (2^2)%Z with 4%Z. field. lra. }
 rewrite <- E. apply racb_ok; auto. now apply ex_ok. unfold posb,ex,mk. cbn [bm be]. rewrite BigZ.spec_ltb. apply Z.ltb_lt. rewrite BigZ.spec_mul,shl by (rewrite BigZ.spec_sub; bz; lia). bz. assert (0<2^zz (P-2)%bigZ)%Z by (apply Z.pow_pos_nonneg; rewrite ?BigZ.spec_sub; bz; lia). lia. Qed.
Definition demiB (B:bo) := lin Sc 1 0 1 B 2.
Lemma demi_ok x B : inb x B -> inb (x/2) (demiB B). Proof. intro H. unfold demiB. eapply lin0; [exact HS|exact HP|exact H|bz; lia|]. bz. field. Qed.
Variable hB:bo. (* la boule de sqrt(3)/2, calculee une fois *)
Hypothesis HhB : inb hs hB.
Definition cotxB (a1 a2 b1 b2:bo) (p:pa) := match p with A3 => plus a1 b1 | A2 => plus (opp (demiB (plus a1 b1))) (mul hB (moins b2 a2)) | A1 => plus (demiB (plus a1 b1)) (mul hB (moins b2 a2)) end.
Definition cotyB (a1 a2 b1 b2:bo) (p:pa) := match p with A3 => plus a2 b2 | A2 => plus (opp (demiB (plus a2 b2))) (mul hB (moins a1 b1)) | A1 => plus (demiB (plus a2 b2)) (mul hB (moins a1 b1)) end.
Lemma cotx_ok a1 a2 b1 b2 A1' A2' B1 B2 p : inb a1 A1' -> inb a2 A2' -> inb b1 B1 -> inb b2 B2 -> inb (cotx a1 a2 b1 b2 p) (cotxB A1' A2' B1 B2 p).
Proof. intros. assert (M: inb (hs*(b2-a2)) (mul hB (moins B2 A2'))) by (apply mul_ok; auto; apply moins_ok; auto). destruct p; cbn [cotx cotxB]; repeat (apply plus_ok; auto); try (apply opp_ok; auto); apply demi_ok; apply plus_ok; auto. Qed.
Lemma coty_ok a1 a2 b1 b2 A1' A2' B1 B2 p : inb a1 A1' -> inb a2 A2' -> inb b1 B1 -> inb b2 B2 -> inb (coty a1 a2 b1 b2 p) (cotyB A1' A2' B1 B2 p).
Proof. intros. assert (M: inb (hs*(a1-b1)) (mul hB (moins A1' B1))) by (apply mul_ok; auto; apply moins_ok; auto). destruct p; cbn [coty cotyB]; repeat (apply plus_ok; auto); try (apply opp_ok; auto); apply demi_ok; apply plus_ok; auto. Qed.
Record preE := PreE { eW:i4->bo; eX:pa->bo; eY:pa->bo; eR:pa->bo; eG:pa->bo; e0:bo; eN:bo; eC:bo }.
Definition prepE (HB:bo) (W:i4->bo) : preE := let X := tab3 (cotxB (un1 P Sc) z0 (W K1) (W K2)) in let Yy := tab3 (cotyB (un1 P Sc) z0 (W K1) (W K2)) in
  let R2 := tab3 (fun p => plus (mul (X p) (X p)) (mul (Yy p) (Yy p))) in let G := tab3 (fun p => invb P Sc (racb P Sc (R2 p))) in let w0 := moins (mul (W K2) (W K3)) (mul (W K1) (W K4)) in
  let N := moins (deux Sc (plus HB (plus (G A3) (plus (G A2) (G A1))))) (plus (mul (W K3) (W K3)) (plus (mul (W K4) (W K4)) (mul w0 w0))) in PreE W X Yy R2 G w0 N (racb P Sc N).
Definition prepEok (x:preE) := (posb (eR x A3) && posb (eR x A2) && posb (eR x A1)) && (posb (racb P Sc (eR x A3)) && posb (racb P Sc (eR x A2)) && posb (racb P Sc (eR x A1))) && posb (eN x) && posb (eC x) && (posb (deux Sc (eG x A3)) && posb (deux Sc (eG x A2)) && posb (deux Sc (eG x A1))) && posb (deux Sc (eC x)).
Definition depE (x:preE) : eb := let v := opp (eC x) in tab (fun p o => match o with CX => eX x p | CY => eY x p | CG => eG x p | CU => cotxB v (e0 x) (eW x K3) (eW x K4) p | CV => cotyB v (e0 x) (eW x K3) (eW x K4) p end).
Section Dep.
Variables (HB:bo) (W:i4->bo). Notation x := (prepE HB W). Hypothesis Hok : prepEok x = true.
Record bonsE (h:R) (w:v4) := { bE_w : forall i, inb (w i) (W i); bE_x : forall p, inb (xE w p) (eX x p); bE_y : forall p, inb (yE w p) (eY x p); bE_r : forall p, inb (r2E w p) (eR x p); bE_r0 : forall p, 0<r2E w p;
  bE_g : forall p, inb (gE w p) (eG x p); bE_g0 : forall p, 0<gE w p; bE_0 : inb (w0E w) (e0 x); bE_n : inb (nE h w) (eN x); bE_n0 : 0<nE h w; bE_c : inb (sqrt (nE h w)) (eC x); bE_c0 : 0<sqrt (nE h w) }.
Lemma z00 : inb 0 z0. Proof. now apply z0_ok. Qed.
Lemma prepE_ok h w : inb h HB -> (forall i, inb (w i) (W i)) -> bonsE h w.
Proof. intros Hh H. pose proof Hok as K. unfold prepEok in K. rewrite !andb_true_iff in K. destruct K as [[[[[[[k1 k2] k3] [[l1 l2] l3]] k4] k5] _] _].
 assert (X: forall p, inb (xE w p) (eX x p)) by (intro p; cbn [eX prepE]; rewrite tab3_ok; apply cotx_ok; auto using z00; now apply un1_ok). assert (Yy: forall p, inb (yE w p) (eY x p)) by (intro p; cbn [eY prepE]; rewrite tab3_ok; apply coty_ok; auto using z00; now apply un1_ok).
 assert (R2: forall p, inb (r2E w p) (eR x p)) by (intro p; cbn [eR prepE]; rewrite tab3_ok; apply plus_ok; auto; apply mul_ok; auto; first [apply X|apply Yy]). assert (R0: forall p, 0<r2E w p) by (intros [| |]; eapply posb_ok; eauto; first [exact k1|exact k2|exact k3]).
 assert (G: forall p, inb (gE w p) (eG x p)). { intro p. cbn [eG prepE]. rewrite tab3_ok. unfold gE. apply invb_ok; auto; [apply racb_ok; auto; destruct p; assumption|destruct p; assumption]. }
 assert (G0: forall p, 0<gE w p) by (intro p; apply Rinv_0_lt_compat,sqrt_lt_R0,R0). assert (W0: inb (w0E w) (e0 x)) by (cbn [e0 prepE]; apply moins_ok; auto; apply mul_ok; auto).
 assert (N: inb (nE h w) (eN x)). { cbn [eN prepE]. unfold nE. apply moins_ok; auto. - replace (2*(h+GE w)) with ((h+GE w)+(h+GE w)) by ring. assert (inb (h+GE w) (plus HB (plus (eG x A3) (plus (eG x A2) (eG x A1))))) by (unfold GE; repeat (apply plus_ok; auto)). now apply deux_ok. - repeat (apply plus_ok; auto); apply mul_ok; auto. }
 pose proof (posb_ok P Sc HP _ _ N k4) as N0. constructor; auto. apply racb_ok; auto. now apply sqrt_lt_R0. Qed.
Lemma depE_ok h w : inb h HB -> (forall i, inb (w i) (W i)) -> dans (SE h w) (depE x) /\ sainE h w.
Proof. intros Hh H. destruct (prepE_ok h w Hh H) as [bw bX bY bR bR0 bG bG0 b0 bN bN0 bC bC0]. split; [|split; auto]. intros p o. unfold depE. cbv zeta. rewrite tab_ok. destruct o; cbn [SE]; auto; [apply cotx_ok|apply coty_ok]; auto; unfold vE; apply opp_ok; auto. Qed.
(* pentes *)
Definition dgE (w w' d:v4) (p:pa) := -((cotx 0 0 (d K1) (d K2) p*(xE w p+xE w' p)+coty 0 0 (d K1) (d K2) p*(yE w p+yE w' p))*((gE w p*gE w' p)*(gE w p*gE w' p)*/(gE w p+gE w' p))).
Definition d0E (w w' d:v4) := (d K2*w K3+w' K2*d K3)-(d K1*w K4+w' K1*d K4).
Definition dnE (w w' d:v4) := ((dgE w w' d A3+(dgE w w' d A2+dgE w w' d A1))+(dgE w w' d A3+(dgE w w' d A2+dgE w w' d A1)))-(d K3*(w K3+w' K3)+(d K4*(w K4+w' K4)+d0E w w' d*(w0E w+w0E w'))).
Definition dvE (h:R) (w w' d:v4) := -(dnE w w' d*/(sqrt (nE h w)+sqrt (nE h w'))).
Definition penE (h:R) (w w' d:v4) : etat := fun p o => match o with CX => cotx 0 0 (d K1) (d K2) p | CY => coty 0 0 (d K1) (d K2) p | CG => dgE w w' d p
 | CU => cotx (dvE h w w' d) (d0E w w' d) (d K3) (d K4) p | CV => coty (dvE h w w' d) (d0E w w' d) (d K3) (d K4) p end.
Definition penEB (x:preE) (DB:i4->bo) : eb := let dX := tab3 (cotxB z0 z0 (DB K1) (DB K2)) in let dY := tab3 (cotyB z0 z0 (DB K1) (DB K2)) in
 let dG := tab3 (fun p => let g2 := mul (eG x p) (eG x p) in opp (mul (plus (mul (dX p) (deux Sc (eX x p))) (mul (dY p) (deux Sc (eY x p)))) (mul (mul g2 g2) (invb P Sc (deux Sc (eG x p)))))) in
 let d0 := moins (plus (mul (DB K2) (eW x K3)) (mul (eW x K2) (DB K3))) (plus (mul (DB K1) (eW x K4)) (mul (eW x K1) (DB K4))) in
 let dN := moins (deux Sc (plus (dG A3) (plus (dG A2) (dG A1)))) (plus (mul (DB K3) (deux Sc (eW x K3))) (plus (mul (DB K4) (deux Sc (eW x K4))) (mul d0 (deux Sc (e0 x))))) in
 let dv := opp (mul dN (invb P Sc (deux Sc (eC x)))) in
 tab (fun p o => match o with CX => dX p | CY => dY p | CG => dG p | CU => cotxB dv d0 (DB K3) (DB K4) p | CV => cotyB dv d0 (DB K3) (DB K4) p end).
Lemma penE_ok h w w' d DB : inb h HB -> (forall i, inb (w i) (W i)) -> (forall i, inb (w' i) (W i)) -> (forall i, inb (d i) (DB i)) -> dans (penE h w w' d) (penEB x DB).
Proof. intros Hh H H' Hd. destruct (prepE_ok h w Hh H) as [bw bX bY bR bR0 bG bG0 b0 bN bN0 bC bC0]. destruct (prepE_ok h w' Hh H') as [bw' bX' bY' bR' bR0' bG' bG0' b0' bN' bN0' bC' bC0'].
 pose proof Hok as K. unfold prepEok in K. rewrite !andb_true_iff in K. destruct K as [[_ [[k1 k2] k3]] k4].
 assert (DX: forall p, inb (cotx 0 0 (d K1) (d K2) p) (cotxB z0 z0 (DB K1) (DB K2) p)) by (intro p; apply cotx_ok; auto using z00). assert (DY: forall p, inb (coty 0 0 (d K1) (d K2) p) (cotyB z0 z0 (DB K1) (DB K2) p)) by (intro p; apply coty_ok; auto using z00).
 assert (DG: forall p, inb (dgE w w' d p) (opp (mul (plus (mul (cotxB z0 z0 (DB K1) (DB K2) p) (deux Sc (eX x p))) (mul (cotyB z0 z0 (DB K1) (DB K2) p) (deux Sc (eY x p)))) (mul (mul (mul (eG x p) (eG x p)) (mul (eG x p) (eG x p))) (invb P Sc (deux Sc (eG x p))))))).
 { intro p. unfold dgE. apply opp_ok; auto. apply mul_ok; auto. apply plus_ok; auto; apply mul_ok; auto; apply deux_ok; auto. apply mul_ok; auto. apply mul_ok; auto; apply mul_ok; auto. apply invb_ok; auto. apply deux_ok; auto. destruct p; assumption. }
 assert (D0: inb (d0E w w' d) (moins (plus (mul (DB K2) (eW x K3)) (mul (eW x K2) (DB K3))) (plus (mul (DB K1) (eW x K4)) (mul (eW x K1) (DB K4))))) by (unfold d0E; apply moins_ok; auto; apply plus_ok; auto; apply mul_ok; auto; first [apply bw|apply bw']).
 set (d0 := moins (plus (mul (DB K2) (eW x K3)) (mul (eW x K2) (DB K3))) _) in *. set (dG := fun p => opp (mul (plus (mul (cotxB z0 z0 (DB K1) (DB K2) p) (deux Sc (eX x p))) (mul (cotyB z0 z0 (DB K1) (DB K2) p) (deux Sc (eY x p)))) (mul (mul (mul (eG x p) (eG x p)) (mul (eG x p) (eG x p))) (invb P Sc (deux Sc (eG x p)))))) in *.
 assert (DN: inb (dnE w w' d) (moins (deux Sc (plus (dG A3) (plus (dG A2) (dG A1)))) (plus (mul (DB K3) (deux Sc (eW x K3))) (plus (mul (DB K4) (deux Sc (eW x K4))) (mul d0 (deux Sc (e0 x))))))).
 { unfold dnE. apply moins_ok; auto. assert (inb (dgE w w' d A3+(dgE w w' d A2+dgE w w' d A1)) (plus (dG A3) (plus (dG A2) (dG A1)))) by (repeat (apply plus_ok; auto)). now apply deux_ok. repeat (apply plus_ok; auto); apply mul_ok; auto; apply deux_ok; auto; first [apply bw|apply bw']. }
 set (dN := moins (deux Sc _) _) in *. assert (DV: inb (dvE h w w' d) (opp (mul dN (invb P Sc (deux Sc (eC x)))))). { unfold dvE. apply opp_ok; auto. apply mul_ok; auto. apply invb_ok; auto. apply deux_ok; auto. }
 intros p o. unfold penEB. cbv zeta. rewrite tab_ok. destruct o; cbn [penE]; rewrite ?tab3_ok; auto; [apply cotx_ok|apply coty_ok]; auto. Qed.
Lemma penE_lin h w w' d1 d2 t1 t2 : forall p o, penE h w w' (fun i => d1 i*t1+d2 i*t2) p o = penE h w w' d1 p o*t1+penE h w w' d2 p o*t2.
Proof. intros p o. destruct p,o; unfold penE,dvE,dnE,d0E,dgE,cotx,coty; unfold Rdiv; ring. Qed.
Lemma penE_diff h w w' : bonsE h w -> bonsE h w' -> forall p o, SE h w p o-SE h w' p o = penE h w w' (fun i => w i-w' i) p o.
Proof. intros [_ _ _ _ bR0 _ bG0 _ _ bN0 _ bC0] [_ _ _ _ bR0' _ bG0' _ _ bN0' _ bC0'].
 assert (eX: forall p, xE w p-xE w' p = cotx 0 0 (w K1-w' K1) (w K2-w' K2) p) by (intros [| |]; unfold xE,cotx; field). assert (eY: forall p, yE w p-yE w' p = coty 0 0 (w K1-w' K1) (w K2-w' K2) p) by (intros [| |]; unfold yE,coty; field).
 assert (eG: forall p, gE w p-gE w' p = dgE w w' (fun i => w i-w' i) p).
 { intro p. unfold dgE. rewrite <- eX,<- eY. pose proof (bR0 p) as r0. pose proof (bR0' p) as r0'. pose proof (sqrt_lt_R0 _ r0) as s0. pose proof (sqrt_lt_R0 _ r0') as s0'. pose proof (sqrt_sqrt _ (Rlt_le _ _ r0)) as q. pose proof (sqrt_sqrt _ (Rlt_le _ _ r0')) as q'.
   replace ((xE w p-xE w' p)*(xE w p+xE w' p)+(yE w p-yE w' p)*(yE w p+yE w' p)) with (r2E w p-r2E w' p) by (unfold r2E; ring). rewrite <- q,<- q'. unfold gE. set (a := sqrt (r2E w p)) in *. set (b := sqrt (r2E w' p)) in *. field. split; [|split]; lra. }
 assert (e0': w0E w-w0E w' = d0E w w' (fun i => w i-w' i)) by (unfold w0E,d0E; ring).
 assert (eN: nE h w-nE h w' = dnE w w' (fun i => w i-w' i)) by (unfold dnE; rewrite <- !eG,<- e0'; unfold nE,GE; ring).
 assert (eV: vE h w-vE h w' = dvE h w w' (fun i => w i-w' i)). { unfold dvE. rewrite <- eN. pose proof (sqrt_sqrt _ (Rlt_le _ _ bN0)) as q. pose proof (sqrt_sqrt _ (Rlt_le _ _ bN0')) as q'. rewrite <- q at 1. rewrite <- q' at 1. unfold vE. field. lra. }
 intros p o. destruct o; cbn [SE penE]; auto; rewrite <- eV,<- e0'; destruct p; unfold cotx,coty; field. Qed.
End Dep.
End B.
