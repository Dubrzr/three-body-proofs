(* Un pas de temps, pour n'importe quel programme : la solution qui passe par la case est dans l'encadrement calcule. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool. From Bignums Require Import BigN BigZ. From Coquelicot Require Import Coquelicot.
Require Import Num Gen1 Gen2 Gen3 Gen4 Gen5 Prog Champ Poly Poly2 Pas Flot Val Ech Point2 Repere Pasok. Import ListNotations. Open Scope R_scope.
Section G.
Variables (d:nat)(p:list op)(outs:list nat).
Hypotheses (OP:okpb d p = true)(LO:length outs = d)(OO:forallb (fun o => Nat.ltb o (length p+d)) outs = true).
Notation solg := (sol d p (oo outs)).
Lemma OPp : okp d p. Proof. now apply okpb_ok. Qed.
Lemma OOp i : (i<d)%nat -> (oo outs i<length p+d)%nat. Proof. intro Hi. rewrite forallb_forall in OO. unfold oo. apply Nat.ltb_lt,OO,nth_In. lia. Qed.
Context {n:nat}. Variable U:nat->R. Hypothesis HU : forall i, Rabs (U i)<=1.
Theorem pas_gen ds N K a b (X:list (tm n)) V w (x0:env R) (z:R->env R) A B s : (0<zz a)%Z -> (0<=zz b)%Z -> length X = d -> (forall i c, (i<d)%nat -> dans U (x0 i c) (nth i X t0)) -> runp ds p outs N K a b X = Some (V,w) ->
 solg z A B -> A<s<B -> (forall i c, (i<d)%nat -> z s i c = x0 i c) -> forall D si S, Rabs si<1 -> A<s+hh a b*si<B -> dans U si S -> forall i c, (i<d)%nat -> dans U (z (s+hh a b*si) i c) (valp D S (rv (tm n) (nth i V (n0 (tm n)))) (nu i w)).
Proof. intros Ha Hb LX HX E Sz Hs E0 D si S0 Hsi Hr HS i c Hi.
 destruct (runp_ok U ds p outs d N K a b X V w x0 HU OP LO OO (Z.lt_le_incl _ _ Ha) Hb LX HX E) as [BB [LV [LW [FV TV]]]]. set (h := hh a b) in *. assert (h0: 0<h) by (unfold h,hh; apply Rmult_lt_0_compat; [now apply IZR_lt|apply Rinv_0_lt_compat,IZR_lt,p2; auto]).
 pose (y := fun t => Y d p (oo outs) h x0 ((t-s)/h)). apply Rabs_def2 in Hsi.
 assert (Sy: solg y (s-h) (s+h)). { pose proof (sol_dec d p (oo outs) _ _ _ s (sol_Y d p (oo outs) OPp OOp h x0 BB h0)) as Q. intros t Ht. apply Q. lra. }
 set (A' := Rmax A (s-h)). set (B' := Rmin B (s+h)). assert (HA: A<=A' /\ s-h<=A') by (unfold A'; split; [apply Rmax_l|apply Rmax_r]). assert (HB: B'<=B /\ B'<=s+h) by (unfold B'; split; [apply Rmin_l|apply Rmin_r]).
 assert (I: -h<h*si<h) by (split; nra). assert (Is: A'<s<B') by (unfold A',B'; split; [apply Rmax_lub_lt; lra|apply Rmin_glb_lt; lra]). assert (It: A'<s+h*si<B') by (unfold A',B'; split; [apply Rmax_lub_lt; lra|apply Rmin_glb_lt; lra]).
 pose proof (unicite d p (oo outs) OPp OOp z y A' B' s (sol_inc d p (oo outs) z A B A' B' (proj1 HA) (proj1 HB) Sz) (sol_inc d p (oo outs) y (s-h) (s+h) A' B' (proj2 HA) (proj2 HB) Sy) Is) as Un.
 rewrite (Un ltac:(intros j e Hj; rewrite E0 by auto; unfold y; replace ((s-s)/h) with 0 by (field; lra); symmetry; apply Y0) (s+h*si) It i c Hi). unfold y. replace ((s+h*si-s)/h) with si by (field; lra). unfold Gen2.Y.
 destruct (FV i c Hi) as [G1 G2]. apply (valp_ok U HU D si S0 (coef d p (oo outs) h x0 i c) N (nth i V (n0 (tm n)))); auto; try (apply Rabs_def1; lra); try (intro M; apply TV; auto). Qed.
End G.
