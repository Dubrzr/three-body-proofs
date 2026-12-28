(* L'arbre des cases : si le programme accepte, la conclusion C vaut pour tout depart de la case. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool. From Bignums Require Import BigN BigZ. From Coquelicot Require Import Coquelicot.
Require Import Num Gen1 Gen2 Gen3 Gen4 Gen5 Prog Champ Poly Poly2 Pas Flot Ech Zeros Compte Val Point2 Repere Pasok Pasok2 Pasok3 Coupe Depart. Import ListNotations. Open Scope R_scope.
Definition vtok {n} (V T:R) (X:nat->R) (s:etat n) := length (vt s) = 2%nat /\ dans X V (nth 0 (vt s) t0) /\ dans X T (nth 1 (vt s) t0).
Section Arb.
Context {n:nat}.
Variables (V T:R)(C:vec->(nat->nat)->Prop)(rel:vec->Prop)(fi bl:etat n->bool).
Hypothesis C_ext : forall x N N', (forall q, (q<3)%nat -> N q = N' q) -> C x N -> C x N'.
Hypothesis C_flot : forall (f:R->vec) B t x N N', 0<=t<B -> solB f (-B) B -> (forall i, (i<9)%nat -> f 0 i = x i) -> (forall q, (q<3)%nat -> exists k, zer (fun t => f t (2*q)%nat) 0 t k /\ N' q = (N q+k)%nat) -> C (f t) N' -> C x N.
Hypothesis C_ech : forall l x N, 0<l -> C (Sl l x) N -> C x N.
Hypothesis rel_flot : forall (f:R->vec) B t x, 0<=t<B -> solB f (-B) B -> (forall i, (i<9)%nat -> f 0 i = x i) -> rel x -> rel (f t).
Hypothesis rel_ech : forall l x, 0<l -> rel x -> rel (Sl l x).
Definition feuille (t:etat n->bool) := forall X s x, (forall i, Rabs (X i)<=1) -> formeE s -> point X s x -> vtok V T X s -> rel x -> t s = true -> C x (tot (ns s) x).
Hypotheses (C_fi:feuille fi)(C_bl:feuille bl).
Theorem verif_ok a : forall s X x, (forall i, Rabs (X i)<=1) -> formeE s -> vtok V T X s -> point X s x -> rel x -> verif fi bl a s = true -> C x (tot (ns s) x).
Proof. induction a as [k a IH|i g IHg h IHh| |]; intros s X x HX F Hvt Px Rx E; cbn [verif] in E.
 - destruct (pas s k) as [s'|] eqn:Es; [|discriminate]. destruct (pas_ok X HX s k s' x F Px Es) as [F' [Ev [f [B [t [Ht [Sf [F0 [Av Px']]]]]]]]].
   pose proof (rel_flot f B t x Ht Sf F0 Rx) as R1. assert (P2: 0<2^ck k) by (apply pow_lt; lra). pose proof (rel_ech _ _ P2 R1) as R2.
   assert (Hvt': vtok V T X s') by (unfold vtok in *; rewrite Ev; exact Hvt). pose proof (IH s' X _ HX F' Hvt' Px' R2 E) as Q. apply C_ech in Q; auto. apply (C_flot f B t x _ (tot (ns s') (Sl (2^ck k) (f t)))); auto.
   intros q Hq. destruct (Av q Hq) as [m [Z En]]. exists m. split; auto. unfold tot. rewrite <- (F0 (2*q)%nat) by lia. rewrite En. f_equal. cas q 3%nat; try lia; cbn [Nat.mul Nat.add Sl]; now rewrite ind_scal.
 - apply andb_true_iff in E as [Eg Eh]. destruct (moities X i HX) as [b [Y [HY EX]]]. rewrite EX in Px,Hvt. destruct (coupe_ok Y HY i b s x F Px) as [F' [Px' Pv]]. destruct Hvt as [Lv [HV HT]].
   assert (Hvt': vtok V T Y (coupe i b s)). { split; [unfold coupe; cbn [vt]; now rewrite map_length|]. split; apply Pv; auto; lia. } change (ns s) with (ns (coupe i b s)). destruct b; [apply (IHh _ Y)|apply (IHg _ Y)]; auto.
 - now apply (C_fi X).
 - now apply (C_bl X). Qed.
End Arb.
