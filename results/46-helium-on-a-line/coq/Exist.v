(* Every finite list of hits occurs. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Classical Bool. From Coquelicot Require Import Coquelicot.
Require Import Ode Diff Field Stop Arc Alt Five Ineq2 Bar Bar2 Rev Open Alg Var Grow Deriv Curve Order. Open Scope R_scope.

Section Exist.
Variable e : R.
Hypothesis He : 0 < e <= 1/2.
Notation D := (D e). Notation Tr := (Tr e). Notation e1 := (e1 e). Notation N0 := (N0 e). Notation M0 := (M0 e). Notation fl := (fl e). Notation lv := (lv e). Notation nx := (nx e). Notation inc := (inc e). Notation C := (C e).
Notation hh := (hh e).

Lemma M0_lv x : D x -> M0 x -> lv false x. Proof. intros Dx Mx. exact (M0_Ie e He x Dx Mx). Qed.
Lemma N0_C x : D x -> N0 x -> lv true x \/ exists x', fl true x x' /\ N0 x'. Proof. intros Dx Nx. destruct (N0_next e He x Dx Nx) as [(x' & H & N)|H]; [right; now exists x'|now left]. Qed.
Lemma M0_N0 x : M0 x -> ~ N0 x. Proof. intros (A & _) (B & _). lra. Qed.

Lemma step_up s o g a b : a < b -> inc o g a b -> turn s o = true -> ~ C s (g a) -> lv s (g b) \/ (exists x', fl s (g b) x' /\ N0 x') ->
  exists a' b', a <= a' < b' /\ b' <= b /\ (forall t, a' <= t <= b' -> exists x', fl s (g t) x') /\ M0 (nx s (g a')) /\ N0 (nx s (g b')).
Proof.
intros ab I Tn Ca Hb. assert (Cb : C s (g b)) by (destruct Hb as [H|(x' & H & _)]; [now right|left; now exists x']).
(* the last state where C fails : a triple collision *)
destruct (scan e (C s) o g a b (-1) b (b-a) I (or_intror eq_refl) ltac:(lra) ltac:(intros; lra)) as [A|(U & HU & A & B)]; [intros y Dy Cy; destruct (C_open e He s y Dy Cy) as (d & dp & Hd); exists d; split; [exact dp|]; intros x Hx; apply (Hd x Hx)|exact Cb|exfalso; specialize (A (b-a) ltac:(lra)); replace (b+-1*(b-a)) with a in A by ring; contradiction|].
assert (Ty := fail_Tr e He s o g a b (-1) b U I (or_intror eq_refl) ltac:(lra) ltac:(intros; lra) A B). set (c := b+-1*U) in *. assert (Ec : c = b-U) by (unfold c; ring). assert (Dc : D (g c)) by (apply I; lra).
assert (A' : forall v, c < v <= b -> C s (g v)) by (intros v Hv; replace v with (b+-1*(b-v)) by ring; apply A; lra).
(* close to it : a flight which ends near the nucleus *)
assert (r0 : 0 < fst (g c)) by apply Dc. set (eta := Rmin (fst (g c)/12) (e/10)). assert (h1 := Rmin_l (fst (g c)/12) (e/10)). assert (h2 := Rmin_r (fst (g c)/12) (e/10)). assert (ep : 0 < eta) by (apply Rmin_pos; lra). fold eta in h1, h2.
destruct (open_Tr e He (g c) Dc Ty eta ep) as (d1 & dp1 & Hd1). set (d2 := Rmin d1 (fst (g c)/2)). assert (k1 := Rmin_l d1 (fst (g c)/2)). assert (k2 := Rmin_r d1 (fst (g c)/2)). assert (dp2 : 0 < d2) by (apply Rmin_pos; lra). fold d2 in k1, k2.
destruct (inc_near e o g a b c d2 I ltac:(lra) dp2) as (d' & dp' & Hd'). set (a' := Rmin ((c+b)/2) (c+d'/2)). assert (m1 := Rmin_l ((c+b)/2) (c+d'/2)). assert (m2 := Rmin_r ((c+b)/2) (c+d'/2)). assert (m3 : c < a') by (apply Rmin_glb_lt; lra). fold a' in m1, m2.
assert (Na := Hd' a' ltac:(apply Rabs_lt_between'; lra)). destruct (Hd1 (g a') (near_le _ _ _ _ k1 Na)) as (Da' & H). assert (Cv := A' a' ltac:(lra)).
destruct H as [H|(x' & Hx & W & F)]; [exfalso; exact (C_Tr e s _ Da' Cv H)|].
assert (Fx : fl s (g a') x'). { destruct Cv as [(x2 & H2)|H2]; destruct Hx as [Hx|Hx].
  - destruct s; [exact Hx|exfalso; exact (fl_neg e He true (g a') x' x2 Da' Hx H2)]. - destruct s; [exfalso; exact (fl_neg e He true (g a') x2 x' Da' H2 Hx)|exact Hx].
  - exfalso; exact (fl_lv e true s (g a') x' Da' Hx H2). - exfalso; exact (fl_lv e false s (g a') x' Da' Hx H2). }
assert (Dx' := fl_D e s _ _ Da' Fx). assert (Fp : 0 < fst x') by apply Dx'. assert (Fg : fst (g c)/2 < fst (g a')) by (destruct Na as (Na & _); apply Rabs_lt_between in Na; lra).
assert (Mx : M0 x') by (apply (small e He (g a') x' Da' Hx W); [nra|nra]).
(* then the first state whose flight ends in N0, or from which the electron leaves *)
destruct (scan e (fun x => exists x', fl s x x' /\ ~ N0 x') o g a b 1 a' (b-a') I (or_introl eq_refl) ltac:(lra) ltac:(intros; lra) (fN_open e He s)) as [A2|(U2 & HU2 & A2 & B2)].
- exists x'. split; [exact Fx|now apply M0_N0].
- exfalso. destruct (A2 (b-a') ltac:(lra)) as (x1 & H1 & N1). replace (a'+1*(b-a')) with b in H1 by ring. destruct Hb as [Hb|(x2 & H2 & N2)]; [exact (fl_lv e s s _ _ (proj1 (I b ltac:(lra))) H1 Hb)|]. rewrite (fl_fl e s _ _ _ H1 H2) in N1. contradiction.
- destruct (fail_N0 e He s o g a b 1 a' U2 I (or_introl eq_refl) ltac:(lra) ltac:(intros; lra) A2 B2 (A' (a'+1*U2) ltac:(lra))) as (x0 & H0 & N0'). set (b' := a'+1*U2) in *. assert (Eb : b' = a'+U2) by (unfold b'; ring).
  exists a', b'. split; [lra|]. split; [lra|]. split.
  + intros t Ht. destruct (Req_dec t b') as [->|N]; [now exists x0|]. destruct (A2 (t-a') ltac:(lra)) as (x1 & H1 & _). replace (a'+1*(t-a')) with t in H1 by ring. now exists x1.
  + rewrite (nx_eq e s _ _ Fx), (nx_eq e s _ _ H0). auto.
Qed.
Definition good (o : bool) (g : R -> state) a b := if o then M0 (g a) /\ N0 (g b) else N0 (g a) /\ M0 (g b).
Lemma M0_notA x : D x -> M0 x -> ~ C true x. Proof. intros Dx Mx H. exact (C_neg e He true x Dx H (or_intror (M0_lv x Dx Mx))). Qed.
Lemma N0_notB x : D x -> N0 x -> ~ C false x.
Proof. intros Dx Nx H. apply (C_neg e He true x Dx); [|exact H]. destruct (N0_C x Dx Nx) as [K|(x' & K & _)]; [now right|left; now exists x']. Qed.
Lemma step s o g a b : a < b -> inc o g a b -> good o g a b -> exists a' b', a <= a' < b' /\ b' <= b /\ (forall t, a' <= t <= b' -> exists x', fl s (g t) x') /\ good (turn s o) (fun t => nx s (g t)) a' b'.
Proof.
intros ab I G. assert (Da := proj1 (I a ltac:(lra))). assert (Db := proj1 (I b ltac:(lra))).
assert (Rv : forall t, a <= t <= b -> Curve.rev g (-t) = g t) by (intros; apply rev_at).
destruct s, o; cbn [good turn negb] in *; destruct G as (G1 & G2).
- destruct (step_up true true g a b ab I eq_refl (M0_notA _ Da G1) (N0_C _ Db G2)) as (a' & b' & H1 & H2 & H3 & H4 & H5). exists a', b'. auto.
- destruct (step_up true true (Curve.rev g) (-b) (-a) ltac:(lra) (inc_rev e false g a b I) eq_refl) as (a' & b' & H1 & H2 & H3 & H4 & H5); [rewrite Rv by lra; now apply M0_notA|rewrite Rv by lra; now apply N0_C|].
  exists (-b'), (-a'). split; [lra|]. split; [lra|]. split; [intros t Ht; rewrite <- (Rv t) by lra; apply H3; lra|]. unfold Curve.rev in H4, H5. auto.
- destruct (step_up false false (Curve.rev g) (-b) (-a) ltac:(lra) (inc_rev e true g a b I) eq_refl) as (a' & b' & H1 & H2 & H3 & H4 & H5); [rewrite Rv by lra; now apply N0_notB|rewrite Rv by lra; left; now apply M0_lv|].
  exists (-b'), (-a'). split; [lra|]. split; [lra|]. split; [intros t Ht; rewrite <- (Rv t) by lra; apply H3; lra|]. unfold Curve.rev in H4, H5. auto.
- destruct (step_up false false g a b ab I eq_refl (N0_notB _ Da G1) (or_introl (M0_lv _ Db G2))) as (a' & b' & H1 & H2 & H3 & H4 & H5). exists a', b'. auto.
Qed.

(* ---------- lists of hits ---------- *)
Fixpoint path (l : list bool) (x y : state) : Prop := match l with nil => x = y | s :: l => exists x', fl s x x' /\ path l x' y end.
Lemma path_D l : forall x y, D x -> path l x y -> D y. Proof. induction l as [|s l IH]; intros x y Dx H; [now rewrite <- H|]. destruct H as (x' & H1 & H2). exact (IH x' y (fl_D e s x x' Dx H1) H2). Qed.
Lemma path_app l : forall l' x y, path (l ++ l') x y <-> exists m, path l x m /\ path l' m y.
Proof.
induction l as [|s l IH]; intros l' x y; cbn [app path]; [split; [intros H; now exists x|intros (m & -> & H); exact H]|]. split.
- intros (x' & H1 & H2). apply IH in H2. destruct H2 as (m & H2 & H3). exists m. split; [now exists x'|exact H3].
- intros (m & (x' & H1 & H2) & H3). exists x'. split; [exact H1|]. apply IH. now exists m.
Qed.
Lemma fl_rev s x x' : D x -> fl s x x' -> fl s (Rv x') (Rv x). Proof. destruct s; [apply rev_S|apply rev_X]. Qed.
Lemma path_rev l : forall x y, D x -> path l x y -> path (List.rev l) (Rv y) (Rv x).
Proof. induction l as [|s l IH]; intros x y Dx H; cbn [List.rev path] in *; [now rewrite H|]. destruct H as (x' & H1 & H2). apply path_app. exists (Rv x'). split; [apply IH; [exact (fl_D e s x x' Dx H1)|exact H2]|]. exists (Rv x). split; [now apply fl_rev|reflexivity]. Qed.
Theorem every_list l : forall o g a b, a < b -> inc o g a b -> good o g a b -> exists t y, a <= t <= b /\ path l (g t) y.
Proof.
induction l as [|s l IH]; intros o g a b ab I G; [exists a, (g a); split; [lra|reflexivity]|].
destruct (step s o g a b ab I G) as (a' & b' & H1 & H2 & H3 & H4). assert (I' := next_inc e He s o g a' b' (inc_sub e o g a b a' b' ltac:(lra) ltac:(lra) I) H3).
destruct (IH _ _ a' b' ltac:(lra) I' H4) as (t & y & Ht & P). exists t, y. split; [lra|]. destruct (H3 t Ht) as (x' & Hx). exists (nx s (g t)). split; [exact (nx_ok e s _ _ Hx)|exact P].
Qed.
End Exist.
