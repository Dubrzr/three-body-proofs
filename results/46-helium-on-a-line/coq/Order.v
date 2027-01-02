(* The order of the next hits along an increasing curve. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Classical Bool. From Coquelicot Require Import Coquelicot.
Require Import Ode Diff Field Stop Arc Alt Five Ineq2 Bar Bar2 Rev Open Alg Var Grow Deriv Curve. Open Scope R_scope.

Section Order.
Variable e : R.
Hypothesis He : 0 < e <= 1/2.
Notation D := (D e). Notation Tr := (Tr e). Notation e1 := (e1 e). Notation N0 := (N0 e). Notation M0 := (M0 e). Notation fl := (fl e). Notation lv := (lv e). Notation nx := (nx e). Notation inc := (inc e).
Notation hh := (hh e).

Definition C (s : bool) x := (exists x', fl s x x') \/ lv s x.
Lemma C_open s y : D y -> C s y -> exists d, 0 < d /\ forall x, near x y d -> D x /\ C s x.
Proof.
intros Dy [(y' & H)|H].
- destruct (open_fl e He s y y' Dy H 1 ltac:(lra)) as (d & dp & Hd). exists d. split; [exact dp|]. intros x Hx. destruct (Hd x Hx) as (Dx & x' & Hx' & _). split; [exact Dx|]. left. now exists x'.
- destruct (open_lv e He s y Dy H) as (d & dp & Hd). exists d. split; [exact dp|]. intros x Hx. destruct (Hd x Hx) as (Dx & [Hx'|(x' & Hx' & _)]); split; auto; [now right|left; now exists x'].
Qed.
Lemma C_neg s x : D x -> C s x -> C (negb s) x -> False.
Proof. intros Dx [(a & A)|A] [(b & B)|B]; [exact (fl_neg e He s x a b Dx A B)|exact (fl_lv e s (negb s) x a Dx A B)|exact (fl_lv e (negb s) s x b Dx B A)|exact (lv_neg e He s x Dx A B)]. Qed.
Lemma C_Tr s x : D x -> C s x -> Tr x -> False. Proof. intros Dx [(a & A)|A]; [exact (fl_Tr e s x a Dx A)|exact (lv_Tr e s x Dx A)]. Qed.
Lemma C_or s x : D x -> C s x \/ C (negb s) x \/ Tr x. Proof. intros Dx. unfold C. destruct (five' e He s x Dx) as [H|[H|[H|[H|H]]]]; tauto. Qed.
Lemma speed x eta : D x -> snd x < 0 -> fst x < eta -> eta <= 1/2 -> vv x < -/(2*eta).
Proof.
intros (D1 & D2 & D3) W F H. unfold Alt.e1, e2 in D2. assert (S1 : 1/4 < snd x^2) by nra. assert (S2 : snd x < -1/2) by nra. unfold vv.
apply Rmult_lt_reg_r with (fst x); [exact D1|]. replace (snd x/fst x*fst x) with (snd x) by (field; lra). apply Rlt_trans with (-1/2); [exact S2|].
apply Rmult_lt_reg_r with (2*eta); [lra|]. replace (-/(2*eta)*fst x*(2*eta)) with (- fst x) by (field; lra). lra.
Qed.
Lemma near_r o g a b t d : inc o g a b -> a <= t <= b -> 0 < d -> exists d', 0 < d' /\ forall u, Rabs (u-t) < d' -> near (g u) (g t) d. Proof. apply inc_near. Qed.

(* the first failure, in the direction of the parameter or in the other one (q = 1 or -1) *)
Lemma scan (Q : state -> Prop) o g a b q c T : inc o g a b -> (q = 1 \/ q = -1) -> 0 < T -> (forall u, 0 <= u <= T -> a <= c+q*u <= b) ->
  (forall y, D y -> Q y -> exists d, 0 < d /\ forall x, near x y d -> Q x) -> Q (g c) -> (forall u, 0 <= u <= T -> Q (g (c+q*u))) \/ exists U, 0 < U <= T /\ (forall u, 0 <= u < U -> Q (g (c+q*u))) /\ ~ Q (g (c+q*U)).
Proof.
intros I Hq T0 Hab Op Q0. assert (E0 : c+q*0 = c) by ring.
assert (Nq : forall t, a <= t <= b -> Q (g t) -> exists d, 0 < d /\ forall v, Rabs (v-t) < d -> Q (g v)).
{ intros t Ht Qt. destruct (Op (g t) (proj1 (I t Ht)) Qt) as (d & dp & Hd). destruct (near_r o g a b t d I Ht dp) as (d' & dp' & Hd'). exists d'. split; [exact dp'|]. intros v Hv. apply Hd, Hd', Hv. }
destruct (first_fail (fun u => Q (g (c+q*u))) T T0) as [A|(U & HU & A & B)].
- destruct (Nq c ltac:(rewrite <- E0; apply Hab; lra) Q0) as (d & dp & Hd). exists d. split; [exact dp|]. intros u Hu. apply Hd. replace (c+q*u-c) with (q*u) by ring. destruct Hq as [->| ->]; [rewrite Rmult_1_l, Rabs_right; lra|replace (-1*u) with (-u) by ring; rewrite Rabs_Ropp, Rabs_right; lra].
- intros u Hu Qu. destruct (Nq (c+q*u) (Hab u ltac:(lra)) Qu) as (d & dp & Hd). exists d. split; [exact dp|]. intros v Hv. apply Hd. replace (c+q*v-(c+q*u)) with (q*(v-u)) by ring. destruct Hq as [->| ->]; [rewrite Rmult_1_l, Rabs_right; lra|replace (-1*(v-u)) with (-(v-u)) by ring; rewrite Rabs_Ropp, Rabs_right; lra].
- left. intros u Hu. destruct (Req_dec u 0) as [->|N]; [now rewrite E0|apply A; lra].
- right. exists U. split; [exact HU|]. split; [|exact B]. intros u Hu. destruct (Req_dec u 0) as [->|N]; [now rewrite E0|apply A; lra].
Qed.
(* at the first failure of C : a triple collision *)
Lemma fail_Tr s o g a b q c U : inc o g a b -> (q = 1 \/ q = -1) -> 0 < U -> (forall u, 0 <= u <= U -> a <= c+q*u <= b) -> (forall u, 0 <= u < U -> C s (g (c+q*u))) -> ~ C s (g (c+q*U)) -> Tr (g (c+q*U)).
Proof.
intros I Hq U0 Hab A B. set (y := g (c+q*U)) in *. assert (Dy : D y) by (apply I, Hab; lra). destruct (C_or s y Dy) as [H|[H|H]]; [contradiction|exfalso|exact H].
destruct (C_open (negb s) y Dy H) as (d & dp & Hd). destruct (near_r o g a b (c+q*U) d I (Hab U ltac:(lra)) dp) as (d' & dp' & Hd'). assert (m1 := Rmin_l U d'). assert (m2 := Rmin_r U d'). assert (mp : 0 < Rmin U d') by (apply Rmin_pos; lra). set (u := U - Rmin U d'/2).
assert (Hu : 0 <= u < U) by (unfold u; lra). destruct (Hd (g (c+q*u))) as (Dx & Cx).
- apply Hd'. replace (c+q*u-(c+q*U)) with (q*(-(Rmin U d'/2))) by (unfold u; ring). destruct Hq as [->| ->]; [rewrite Rmult_1_l, Rabs_Ropp, Rabs_right; lra|replace (-1*-(Rmin U d'/2)) with (Rmin U d'/2) by ring; rewrite Rabs_right; lra].
- exact (C_neg s _ Dx (A u Hu) Cx).
Qed.
Lemma reach_up s o g a b : inc o g a b -> turn s o = true -> C s (g a) -> forall t, a <= t <= b -> C s (g t).
Proof.
intros I Tn Ca t Ht. destruct (Req_dec t a) as [->|Na]; [exact Ca|].
destruct (scan (C s) o g a b 1 a (t-a) I (or_introl eq_refl) ltac:(lra) ltac:(intros; lra)) as [A|(U & HU & A & B)]; [intros y Dy Cy; destruct (C_open s y Dy Cy) as (d & dp & Hd); exists d; split; [exact dp|]; intros x Hx; apply (Hd x Hx)|exact Ca|specialize (A (t-a) ltac:(lra)); replace (a+1*(t-a)) with t in A by ring; exact A|exfalso].
assert (Ty := fail_Tr s o g a b 1 a U I (or_introl eq_refl) ltac:(lra) ltac:(intros; lra) A B). set (c := a+1*U) in *. assert (Ec : c = a+U) by (unfold c; ring). assert (Dc : D (g c)) by (apply I; lra).
assert (A' : forall v, a <= v < c -> C s (g v)) by (intros v Hv; replace v with (a+1*(v-a)) by ring; apply A; lra).
(* near c : flights with a speed which tends to - infinity *)
assert (Fl : forall eta, 0 < eta <= 1/2 -> exists d, 0 < d /\ forall v, c-d < v < c -> a <= v -> fl s (g v) (nx s (g v)) /\ vv (nx s (g v)) < -/(2*eta)).
{ intros eta Het. destruct (open_Tr e He (g c) Dc Ty eta ltac:(lra)) as (d & dp & Hd). destruct (near_r o g a b c d I ltac:(lra) dp) as (d' & dp' & Hd'). exists d'. split; [exact dp'|]. intros v Hv Hav.
  destruct (Hd (g v) (Hd' v ltac:(apply Rabs_lt_between'; lra))) as (Dv & H). assert (Cv := A' v ltac:(lra)). destruct H as [H|(x' & Hx & W & F)]; [exfalso; exact (C_Tr s _ Dv Cv H)|].
  assert (Fx : fl s (g v) x'). { destruct Cv as [(x2 & H2)|H2]; destruct Hx as [Hx|Hx].
    - destruct s; [exact Hx|exfalso; exact (fl_neg e He true (g v) x' x2 Dv Hx H2)]. - destruct s; [exfalso; exact (fl_neg e He true (g v) x2 x' Dv H2 Hx)|exact Hx].
    - exfalso; exact (fl_lv e true s (g v) x' Dv Hx H2). - exfalso; exact (fl_lv e false s (g v) x' Dv Hx H2). }
  split; [exact (nx_ok e s _ _ Fx)|]. rewrite (nx_eq e s _ _ Fx). apply speed; [exact (fl_D e s _ _ Dv Fx)|exact W|exact F|lra]. }
destruct (Fl (1/2) ltac:(lra)) as (d1 & d1p & F1). set (t1 := Rmax a (c-d1/2)). assert (r1 := Rmax_l a (c-d1/2)). assert (r2 := Rmax_r a (c-d1/2)). assert (r3 : t1 < c) by (apply Rmax_lub_lt; lra). fold t1 in r1, r2.
set (v1 := vv (nx s (g t1))). assert (Av := Rabs_pos v1). set (eta := Rmin (1/2) (/(2*(Rabs v1+1)))). assert (h1 := Rmin_l (1/2) (/(2*(Rabs v1+1)))). assert (h2 := Rmin_r (1/2) (/(2*(Rabs v1+1)))). assert (ep : 0 < eta) by (apply Rmin_pos; [lra|apply Rinv_0_lt_compat; lra]). fold eta in h1, h2.
destruct (Fl eta ltac:(lra)) as (d2 & d2p & F2). set (t2 := Rmax t1 (c-d2/2)). assert (q1 := Rmax_l t1 (c-d2/2)). assert (q2 := Rmax_r t1 (c-d2/2)). assert (q3 : t2 < c) by (apply Rmax_lub_lt; lra). fold t2 in q1, q2.
destruct (F2 t2 ltac:(lra) ltac:(lra)) as (_ & V2).
assert (In : inc true (fun t => nx s (g t)) t1 t2). { rewrite <- Tn. apply next_inc; [exact He|apply (inc_sub e o g a b); [lra|lra|exact I]|]. intros v Hv. eexists. apply F1; lra. }
destruct (inc_mono e true _ t1 t2 t1 t2 In ltac:(lra) q1 ltac:(lra)) as (_ & M). cbn [sg] in M. fold v1 in M.
assert (K : Rabs v1 + 1 <= /(2*eta)). { rewrite <- (Rinv_inv (Rabs v1+1)). apply Rinv_le_contravar; [lra|]. apply Rmult_le_compat_l with (r := 2) in h2; [|lra]. replace (2*/(2*(Rabs v1+1))) with (/(Rabs v1+1)) in h2 by (field; lra). exact h2. }
assert (Kv := Rle_abs (- v1)). rewrite Rabs_Ropp in Kv. lra.
Qed.
Lemma turn_neg s o : turn s (negb o) = negb (turn s o). Proof. destruct s, o; reflexivity. Qed.
Lemma rev_at (g : R -> state) t : Curve.rev g (-t) = g t. Proof. unfold Curve.rev. now rewrite Ropp_involutive. Qed.
Lemma reach_down s o g a b : inc o g a b -> turn s o = false -> C s (g b) -> forall t, a <= t <= b -> C s (g t).
Proof.
intros I Tn Cb t Ht. rewrite <- (rev_at g t). apply (reach_up s (negb o) (Curve.rev g) (-b) (-a)); [now apply inc_rev|rewrite turn_neg, Tn; reflexivity|now rewrite rev_at|lra].
Qed.

(* ---------- the two barriers and the order ---------- *)
Lemma e2_hh x : 0 < fst x -> e2 x = fst x^2*hh x - 3/10*e. Proof. intros F. unfold e2, Deriv.hh. field. lra. Qed.
Lemma rr_hv x : 0 < fst x -> fst x^2*(vv x^2/2 - hh x) = 1 - 3/10*e. Proof. intros F. unfold vv, Deriv.hh. field. lra. Qed.
Lemma N0_up x x' : D x -> D x' -> N0 x -> hh x <= hh x' -> vv x <= vv x' -> N0 x'.
Proof.
intros (F & _) (F' & _) (W & E) H V. rewrite (e2_hh x F) in E. assert (Q := rr_hv x F). assert (Q' := rr_hv x' F'). assert (r2 : 0 < fst x^2) by (now apply pow_lt). assert (r2' : 0 < fst x'^2) by (now apply pow_lt).
assert (V0 : 0 < vv x) by (unfold vv; now apply Rdiv_lt_0_compat). assert (V0' : 0 < vv x') by lra.
split; [assert (E' : snd x' = vv x'*fst x') by (unfold vv; field; lra); rewrite E'; now apply Rmult_lt_0_compat|]. rewrite (e2_hh x' F').
(* hh (1 - 33/100 e) >= - 3/200 e vv^2 *)
assert (K : -(3/200)*e*vv x^2 <= hh x*(1-33/100*e)). { apply Rmult_le_reg_l with (fst x^2); [exact r2|]. nra. }
assert (V2 : vv x^2 <= vv x'^2) by nra. assert (K' : -(3/200)*e*vv x'^2 <= hh x'*(1-33/100*e)) by nra. assert (fst x'^2*(-(3/200)*e*vv x'^2) <= fst x'^2*(hh x'*(1-33/100*e))) by (apply Rmult_le_compat_l; lra). nra.
Qed.
Lemma N0c_open y : D y -> ~ N0 y -> exists d, 0 < d /\ forall x, near x y d -> ~ N0 x.
Proof.
intros Dy N. set (n := sqrt (2-66/100*e)). assert (n2 : n*n = 2-66/100*e) by (unfold n; apply sqrt_sqrt; lra). assert (np : 0 < n) by (apply sqrt_lt_R0; lra).
assert (Ch : forall x, N0 x <-> n <= snd x). { intros x. unfold Bar.N0, e2. split; [intros (A & B); nra|intros A; split; [lra|nra]]. }
assert (L : snd y < n) by (destruct (Rlt_dec (snd y) n) as [L|L]; [exact L|exfalso; apply N, Ch; lra]). exists (n - snd y). split; [lra|]. intros x (_ & H) K. apply Ch in K. apply Rabs_lt_between in H. lra.
Qed.
Lemma fN_open s y : D y -> (exists y', fl s y y' /\ ~ N0 y') -> exists d, 0 < d /\ forall x, near x y d -> exists x', fl s x x' /\ ~ N0 x'.
Proof.
intros Dy (y' & H & N). destruct (N0c_open y' (fl_D e s y y' Dy H) N) as (d' & dp' & Hd'). destruct (open_fl e He s y y' Dy H d' dp') as (d & dp & Hd). exists d. split; [exact dp|]. intros x Hx. destruct (Hd x Hx) as (_ & x' & Hx' & Nx). exists x'. split; [exact Hx'|now apply Hd'].
Qed.
(* at the first failure of (flight towards a state outside N0), if C holds : a flight towards a state of N0 *)
Lemma fail_N0 s o g a b q c U : inc o g a b -> (q = 1 \/ q = -1) -> 0 < U -> (forall u, 0 <= u <= U -> a <= c+q*u <= b) -> (forall u, 0 <= u < U -> exists x', fl s (g (c+q*u)) x' /\ ~ N0 x') -> ~ (exists x', fl s (g (c+q*U)) x' /\ ~ N0 x') -> C s (g (c+q*U)) ->
  exists x', fl s (g (c+q*U)) x' /\ N0 x'.
Proof.
intros I Hq U0 Hab A B Cy. set (y := g (c+q*U)) in *. assert (Dy : D y) by (apply I, Hab; lra). destruct Cy as [(x' & H)|H].
- exists x'. split; [exact H|]. destruct (classic (N0 x')) as [N|N]; [exact N|exfalso; apply B; now exists x'].
- exfalso. destruct (open_lv e He s y Dy H) as (d & dp & Hd). destruct (near_r o g a b (c+q*U) d I (Hab U ltac:(lra)) dp) as (d' & dp' & Hd'). assert (m1 := Rmin_l U d'). assert (m2 := Rmin_r U d'). assert (mp : 0 < Rmin U d') by (apply Rmin_pos; lra). set (u := U - Rmin U d'/2).
  assert (Hu : 0 <= u < U) by (unfold u; lra). destruct (Hd (g (c+q*u))) as (Dx & K).
  + apply Hd'. replace (c+q*u-(c+q*U)) with (q*(-(Rmin U d'/2))) by (unfold u; ring). destruct Hq as [->| ->]; [rewrite Rmult_1_l, Rabs_Ropp, Rabs_right; lra|replace (-1*-(Rmin U d'/2)) with (Rmin U d'/2) by ring; rewrite Rabs_right; lra].
  + destruct (A u Hu) as (x1 & H1 & N1). destruct K as [K|(x2 & H2 & N2)]; [exact (fl_lv e s s _ _ Dx H1 K)|]. rewrite (fl_fl e s _ _ _ H1 H2) in N1. contradiction.
Qed.
(* if the two ends have a flight of the type s towards states outside N0, all the states of the curve have one *)
Lemma all_up s o g a b xa xb : a <= b -> inc o g a b -> turn s o = true -> fl s (g a) xa -> fl s (g b) xb -> ~ N0 xb -> forall t, a <= t <= b -> exists x', fl s (g t) x' /\ ~ N0 x'.
Proof.
intros ab I Tn Ha Hb Nb t Ht. assert (Ct := reach_up s o g a b I Tn (or_introl (ex_intro _ xa Ha))). destruct (Req_dec t b) as [->|N]; [now exists xb|].
destruct (scan (fun x => exists x', fl s x x' /\ ~ N0 x') o g a b (-1) b (b-t) I (or_intror eq_refl) ltac:(lra) ltac:(intros; lra) (fN_open s) ltac:(now exists xb)) as [A|(U & HU & A & B)]; [specialize (A (b-t) ltac:(lra)); replace (b+-1*(b-t)) with t in A by ring; exact A|exfalso].
destruct (fail_N0 s o g a b (-1) b U I (or_intror eq_refl) ltac:(lra) ltac:(intros; lra) A B (Ct (b+-1*U) ltac:(lra))) as (x0 & H0 & N0'). set (c := b+-1*U) in *. assert (Ec : c = b-U) by (unfold c; ring).
assert (Fl : forall v, c <= v <= b -> exists x', fl s (g v) x'). { intros v Hv. destruct (Req_dec v c) as [->|Nv]; [now exists x0|]. destruct (A (b-v) ltac:(lra)) as (x' & H' & _). replace (b+-1*(b-v)) with v in H' by ring. now exists x'. }
assert (In := next_inc e He s o g c b (inc_sub e o g a b c b ltac:(lra) ltac:(lra) I) Fl). rewrite Tn in In. destruct (inc_mono e true _ c b c b In ltac:(lra) ltac:(lra) ltac:(lra)) as (M1 & M2). cbn [sg] in M1, M2.
rewrite (nx_eq e s _ _ H0), (nx_eq e s _ _ Hb) in M1, M2. apply Nb. apply (N0_up x0 xb); [exact (fl_D e s _ _ (proj1 (I c ltac:(lra))) H0)|exact (fl_D e s _ _ (proj1 (I b ltac:(lra))) Hb)|exact N0'|lra|lra].
Qed.
Lemma all_fl s o g a b xa xb : a <= b -> inc o g a b -> fl s (g a) xa -> fl s (g b) xb -> ~ N0 xa -> ~ N0 xb -> forall t, a <= t <= b -> exists x', fl s (g t) x' /\ ~ N0 x'.
Proof.
intros ab I Ha Hb Na Nb t Ht. destruct (turn s o) eqn:Tn; [exact (all_up s o g a b xa xb ab I Tn Ha Hb Nb t Ht)|].
rewrite <- (rev_at g t). apply (all_up s (negb o) (Curve.rev g) (-b) (-a) xb xa); [lra|now apply inc_rev|rewrite turn_neg, Tn; reflexivity|now rewrite rev_at|now rewrite rev_at|exact Na|lra].
Qed.
End Order.
