(* Deux solutions voisines : leur difference est, a chaque instant, la combinaison des deux colonnes. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool. From Bignums Require Import BigN BigZ. From Coquelicot Require Import Coquelicot.
Require Import Huit5 Num Gen1 Gen2 Gen3 Gen4 Gen5 Prog Champ Poly Poly2 Pas Flot Val Ech Point2 Repere Pasok ProgH Huit1 Huit2 Huit3. Import ListNotations. Open Scope R_scope.
Definition pD (x x' c1 c2:vec) : env R := fun i s => if Nat.ltb i 12 then (if s then x' i else x i) else if Nat.ltb i 24 then c1 (i-12)%nat else c2 (i-24)%nat.
Definition Lh (x x' d:vec) (i:nat) : R := champ p_hh (oo o_hh) (pD x x' d d) (12+i) false.
Lemma okHH : okpb 36 p_hh = true /\ length o_hh = 36%nat /\ forallb (fun o => Nat.ltb o (length p_hh+36)) o_hh = true. Proof. repeat split; vm_compute; reflexivity. Qed.
Ltac nu_ := lazy -[Rplus Rminus Rmult Ropp IZR].
Lemma champ_hh0 (e:env R) i s : (i<12)%nat -> champ p_hh (oo o_hh) e i s = Fh (fun k => e k s) i. Proof. intro H. cas i 12%nat; try lia; nu_; ring. Qed.
Lemma champ_hh1 (e:env R) k : (k<12)%nat -> champ p_hh (oo o_hh) e (12+k) false = Lh (fun i => e i false) (fun i => e i true) (fun k => e (12+k)%nat false) k. Proof. intro H. cas k 12%nat; try lia; nu_; reflexivity. Qed.
Lemma champ_hh2 (e:env R) k : (k<12)%nat -> champ p_hh (oo o_hh) e (24+k) false = Lh (fun i => e i false) (fun i => e i true) (fun k => e (24+k)%nat false) k. Proof. intro H. cas k 12%nat; try lia; nu_; reflexivity. Qed.
Lemma champ_pD1 x x' c1 c2 k s : (k<12)%nat -> champ p_hh (oo o_hh) (pD x x' c1 c2) (12+k) s = Lh x x' c1 k. Proof. intro H. destruct s; cas k 12%nat; try lia; nu_; reflexivity. Qed.
Lemma champ_pD2 x x' c1 c2 k s : (k<12)%nat -> champ p_hh (oo o_hh) (pD x x' c1 c2) (24+k) s = Lh x x' c2 k. Proof. intro H. destruct s; cas k 12%nat; try lia; nu_; reflexivity. Qed.
Lemma F_dif x x' i : (i<12)%nat -> Fh x i-Fh x' i = Lh x x' (fun k => x k-x' k) i. Proof. intro H. cas i 12%nat; try lia; nu_; ring. Qed.
Lemma L_lin x x' a b c d i : (i<12)%nat -> Lh x x' (fun k => a*c k+b*d k) i = a*Lh x x' c i+b*Lh x x' d i. Proof. intro H. cas i 12%nat; try lia; nu_; ring. Qed.
Definition solF (f:R->vec) A B := forall t, A<t<B -> forall i, (i<12)%nat -> is_derive (fun t => f t i) t (Fh (f t) i).
Definition solL (f g u:R->vec) A B := forall t, A<t<B -> forall i, (i<12)%nat -> is_derive (fun t => u t i) t (Lh (f t) (g t) (u t) i).
Lemma solh_F z A B : solh z A B -> solF z A B. Proof. intros H t Ht i Hi. pose proof (H t Ht i false Hi) as Q. rewrite champ_h in Q by auto. exact Q. Qed.
Lemma solF_h z A B : solF z A B -> solh z A B. Proof. intros H t Ht i s Hi. rewrite champ_h by auto. exact (H t Ht i Hi). Qed.
Lemma pD0 x x' c1 c2 i s : (i<12)%nat -> pD x x' c1 c2 i s = if s then x' i else x i. Proof. intro H. unfold pD. now replace (Nat.ltb i 12) with true by (symmetry; now apply Nat.ltb_lt). Qed.
Lemma pD1 x x' c1 c2 k s : (k<12)%nat -> pD x x' c1 c2 (12+k)%nat s = c1 k. Proof. intro H. unfold pD. replace (Nat.ltb (12+k) 12) with false by (symmetry; apply Nat.ltb_ge; lia). replace (Nat.ltb (12+k) 24) with true by (symmetry; apply Nat.ltb_lt; lia). f_equal. lia. Qed.
Lemma pD2 x x' c1 c2 k s : pD x x' c1 c2 (24+k)%nat s = c2 k. Proof. unfold pD. replace (Nat.ltb (24+k) 12) with false by (symmetry; apply Nat.ltb_ge; lia). replace (Nat.ltb (24+k) 24) with false by (symmetry; apply Nat.ltb_ge; lia). f_equal. lia. Qed.
Lemma tri i : (i<36)%nat -> (i<12)%nat \/ (exists k, (k<12)%nat /\ i = (12+k)%nat) \/ (exists k, (k<12)%nat /\ i = (24+k)%nat).
Proof. intro H. destruct (Nat.lt_ge_cases i 12) as [Q|Q]; auto. right. destruct (Nat.lt_ge_cases i 24) as [Q'|Q']; [left; exists (i-12)%nat|right; exists (i-24)%nat]; lia. Qed.
Lemma sol_pD f g u w A B : solF f A B -> solF g A B -> solL f g u A B -> solL f g w A B -> sol 36 p_hh (oo o_hh) (fun t => pD (f t) (g t) (u t) (w t)) A B.
Proof. intros H K U W t Ht i s Hi. destruct (tri i Hi) as [Q|[[k [Q ->]]|[k [Q ->]]]].
 - rewrite champ_hh0 by auto. apply (is_derive_ext (fun t => if s then g t i else f t i)). intro; now rewrite pD0 by auto. eapply dval. instantiate (1 := Fh (if s then g t else f t) i). destruct s; [exact (K t Ht i Q)|exact (H t Ht i Q)]. destruct s; cas i 12%nat; try lia; reflexivity.
 - rewrite champ_pD1 by auto. apply (is_derive_ext (fun t => u t k)). intro; now rewrite pD1 by auto. now apply U.
 - rewrite champ_pD2 by auto. apply (is_derive_ext (fun t => w t k)). intro; now rewrite pD2. now apply W. Qed.
Lemma OPH : okp 36 p_hh. Proof. apply okpb_ok,okHH. Qed.
Lemma OOH i : (i<36)%nat -> (oo o_hh i<length p_hh+36)%nat. Proof. apply (OOp 36 p_hh o_hh); apply okHH. Qed.
Lemma OPh : okp 12 p_h. Proof. apply okpb_ok,okH. Qed.
Lemma OOh i : (i<12)%nat -> (oo o_h i<length p_h+12)%nat. Proof. apply (OOp 12 p_h o_h); apply okH. Qed.
Lemma uniF f g A B t0 : solF f A B -> solF g A B -> A<t0<B -> (forall i, (i<12)%nat -> f t0 i = g t0 i) -> forall t, A<t<B -> forall i, (i<12)%nat -> f t i = g t i.
Proof. intros H K H0 E t Ht i Hi. exact (unicite 12 p_h (oo o_h) OPh OOh _ _ A B t0 (solF_h _ _ _ H) (solF_h _ _ _ K) H0 (fun i s Hi => E i Hi) t Ht i false Hi). Qed.
Lemma uniL f g u w A B t0 : solF f A B -> solF g A B -> solL f g u A B -> solL f g w A B -> A<t0<B -> (forall i, (i<12)%nat -> u t0 i = w t0 i) -> forall t, A<t<B -> forall i, (i<12)%nat -> u t i = w t i.
Proof. intros H K U W H0 E t Ht i Hi. pose proof (unicite 36 p_hh (oo o_hh) OPH OOH _ _ A B t0 (sol_pD f g u u A B H K U U) (sol_pD f g w w A B H K W W) H0) as Q. assert (Q0: eqn 36 (pD (f t0) (g t0) (u t0) (u t0)) (pD (f t0) (g t0) (w t0) (w t0))).
 { intros j s Hj. destruct (tri j Hj) as [L|[[k [L ->]]|[k [L ->]]]]. now rewrite !pD0 by auto. rewrite !pD1 by auto. now apply E. rewrite !pD2. now apply E. } pose proof (Q Q0 t Ht (12+i)%nat false ltac:(lia)) as R. cbv beta in R. now rewrite !pD1 in R by auto. Qed.
(* ---- la solution de Taylor d'un pas ---- *)
Section Un.
Variables (h:R)(x x' c1 c2:vec)(al be:R).
Hypotheses (h0:0<h)(E:forall i, (i<12)%nat -> x i-x' i = al*c1 i+be*c2 i)(B:bde 36 (coef 36 p_hh (oo o_hh) h (pD x x' c1 c2))).
Definition yy (t:R) := Y 36 p_hh (oo o_hh) h (pD x x' c1 c2) (t/h).
Lemma yy_sol : sol 36 p_hh (oo o_hh) yy (-h) h. Proof. exact (sol_Y 36 p_hh (oo o_hh) OPH OOH h _ B h0). Qed.
Lemma yy0 i s : yy 0 i s = pD x x' c1 c2 i s. Proof. unfold yy. replace (0/h) with 0 by (unfold Rdiv; ring). apply Y0. Qed.
Definition ff (t:R) : vec := fun i => yy t i false. Definition gg (t:R) : vec := fun i => yy t i true. Definition k1 (t:R) : vec := fun k => yy t (12+k)%nat false. Definition k2 (t:R) : vec := fun k => yy t (24+k)%nat false.
Lemma ff_sol : solF ff (-h) h. Proof. intros t Ht i Hi. pose proof (yy_sol t Ht i false ltac:(lia)) as Q. rewrite champ_hh0 in Q by auto. exact Q. Qed.
Lemma gg_sol : solF gg (-h) h. Proof. intros t Ht i Hi. pose proof (yy_sol t Ht i true ltac:(lia)) as Q. rewrite champ_hh0 in Q by auto. exact Q. Qed.
Lemma k1_sol : solL ff gg k1 (-h) h. Proof. intros t Ht i Hi. pose proof (yy_sol t Ht (12+i)%nat false ltac:(lia)) as Q. rewrite champ_hh1 in Q by auto. exact Q. Qed.
Lemma k2_sol : solL ff gg k2 (-h) h. Proof. intros t Ht i Hi. pose proof (yy_sol t Ht (24+i)%nat false ltac:(lia)) as Q. rewrite champ_hh2 in Q by auto. exact Q. Qed.
Theorem dif2 t : -h<t<h -> forall i, (i<12)%nat -> ff t i-gg t i = al*k1 t i+be*k2 t i.
Proof. intros Ht i Hi. apply (uniL ff gg (fun t k => ff t k-gg t k) (fun t k => al*k1 t k+be*k2 t k) (-h) h 0); auto using ff_sol,gg_sol; try lra.
 - intros z Hz k Hk. rewrite <- F_dif by auto. apply dsub. now apply ff_sol. now apply gg_sol.
 - intros z Hz k Hk. rewrite L_lin by auto. apply dadd; apply dsca. now apply k1_sol. now apply k2_sol.
 - intros k Hk. unfold ff,gg,k1,k2. rewrite !yy0,!pD0,pD1,pD2 by auto. now apply E. Qed.
End Un.
(* ---- encadrement de la solution de Taylor, pour n'importe quel programme ---- *)
Section G.
Variables (d:nat)(p:list op)(outs:list nat).
Hypotheses (OP:okpb d p = true)(LO:length outs = d)(OO:forallb (fun o => Nat.ltb o (length p+d)) outs = true).
Context {n:nat}.
Theorem pas_Y (U:nat->R) ds N K a b (X:list (tm n)) V w (x0:env R) : (forall i, Rabs (U i)<=1) -> (0<zz a)%Z -> (0<=zz b)%Z -> length X = d -> (forall i c, (i<d)%nat -> dans U (x0 i c) (nth i X t0)) -> runp ds p outs N K a b X = Some (V,w) ->
 bde d (coef d p (oo outs) (hh a b) x0) /\ forall D si S, Rabs si<1 -> dans U si S -> forall i c, (i<d)%nat -> dans U (Y d p (oo outs) (hh a b) x0 si i c) (valp D S (rv (tm n) (nth i V (n0 (tm n)))) (nu i w)).
Proof. intros HU Ha Hb LX HX E. destruct (runp_ok U ds p outs d N K a b X V w x0 HU OP LO OO (Z.lt_le_incl _ _ Ha) Hb LX HX E) as [BB [LV [LW [FV TV]]]]. split. exact BB. intros D si S0 Hsi HS i c Hi. unfold Gen2.Y.
 destruct (FV i c Hi) as [G1 G2]. apply (valp_ok U HU D si S0 (coef d p (oo outs) (hh a b) x0 i c) N (nth i V (n0 (tm n)))); auto; intro M; apply TV; auto. Qed.
End G.
