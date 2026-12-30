(* FROM BIG BANG TO BIG CRUNCH, ALONG EVERY WORD (EQUAL MASSES, ZERO ANGULAR MOMENTUM).

   Three equal masses burst out of one point, all three at the same time. They move in a plane under Newton's attraction, without any collision,
   and after a finite time they all fall together again at one point. At both ends the triangle becomes equilateral. In between, whenever the
   three bodies are on a line, write down the number of the one in the middle: this gives a finite word in the letters 1, 2, 3. The theorem says
   that this word can be prescribed, up to equal neighbours which erase each other. This is the last of the three questions of Problem 4 of
   Albouy, Cabral and Santos (2012), a problem posed by Richard Montgomery, for equal masses.
   The definitions of AllFamilies.v are used (motion, body, nx, total, distance, middle, area, cancels); the new ones are below. *)
From Coq Require Import Reals ZArith List Arith Lia Lra Sorted. From Coquelicot Require Import Coquelicot.
Require Import AllFamilies.
Require Mouvement2 Perm2 Ballet Arc Forme6 Norm6 Reseau10 Reduit10 Crunch Mot.
Import ListNotations. Open Scope R_scope.

(* Newton's law (G = 1, masses 1), without collision, at all the times between a and b *)
Definition newton_between (q : motion) (a b : R) := forall t i, a < t < b -> body i -> let j := nx i in let k := nx j in
  0 < distance q i j t /\
  is_derive (X q i) t (U q i t) /\ is_derive (Y q i) t (V q i t) /\
  is_derive (U q i) t (- (X q i t - X q j t) / distance q i j t ^ 3 - (X q i t - X q k t) / distance q i k t ^ 3) /\
  is_derive (V q i) t (- (Y q i t - Y q j t) / distance q i j t ^ 3 - (Y q i t - Y q k t) / distance q i k t ^ 3).
(* the centre of mass stays at the origin, the angular momentum is 0, the energy is -1 *)
Definition centred (q : motion) (t : R) := total (fun i => X q i t) = 0 /\ total (fun i => Y q i t) = 0 /\ total (fun i => U q i t) = 0 /\ total (fun i => V q i t) = 0.
Definition angular_momentum (q : motion) (t : R) := total (fun i => X q i t * V q i t - Y q i t * U q i t).
Definition energy (q : motion) (t : R) := total (fun i => (U q i t ^ 2 + V q i t ^ 2) / 2) - total (fun i => 1 / distance q i (nx i) t).
(* the triangle is smaller than e, and its sides are equal up to the proportion e *)
Definition tiny_and_equilateral (q : motion) (e t : R) :=
  (forall i, body i -> distance q i (nx i) t < e) /\ (forall i j, body i -> body j -> Rabs (distance q i (nx i) t / distance q j (nx j) t - 1) < e).
(* the three bodies come out of one point at the time 0, and fall together at the time T, as an equilateral triangle *)
Definition big_bang (q : motion) := forall e, 0 < e -> exists d, 0 < d /\ forall t, 0 < t < d -> tiny_and_equilateral q e t.
Definition big_crunch (q : motion) (T : R) := forall e, 0 < e -> exists d, 0 < d /\ forall t, T - d < t < T -> tiny_and_equilateral q e t.
(* the sign of the area of the triangle 123 just after the beginning: which of the two equilateral shapes *)
Definition starts_in (s : bool) (q : motion) := exists d, 0 < d /\ forall t, 0 < t < d -> if s then 0 < area q t else area q t < 0.
(* tau 0 < ... < tau (n-1) are all the times between 0 and T at which the bodies are on a line; at the time tau i the body e i is strictly
   between the two others, and the triangle turns over: its area changes sign with a non-zero speed *)
Definition alignments (q : motion) (T : R) (n : nat) (tau : nat -> R) (e : nat -> nat) :=
  (forall i, (i < n)%nat -> 0 < tau i < T) /\ (forall i j, (i < j < n)%nat -> tau i < tau j) /\
  (forall i, (i < n)%nat -> middle q (e i) (tau i) /\ exists l, l <> 0 /\ is_derive (area q) (tau i) l) /\
  (forall t, 0 < t < T -> area q t = 0 -> exists i, (i < n)%nat /\ tau i = t).

(* For every word u in the letters 1, 2, 3 (the empty word included), each of the two equilateral shapes s at the beginning, and every N, there is
   such a motion with at least N alignments, whose word becomes u when equal neighbours are erased. *)
Definition every_word_from_big_bang_to_big_crunch := forall (u : list nat) (s : bool) (N : nat), (forall a, In a u -> body a) ->
  exists (q : motion) (T : R) (n : nat) (tau : nat -> R) (e : nat -> nat),
    0 < T /\ newton_between q 0 T /\ (forall t, 0 < t < T -> centred q t /\ angular_momentum q t = 0 /\ energy q t = -1) /\
    big_bang q /\ big_crunch q T /\ starts_in s q /\
    alignments q T n tau e /\ (N <= n)%nat /\ cancels (map e (seq 0 n)) u.

(* ---- the translation; the work is done in the other files ---- *)
Notation mot Q := (tr (Ballet.mv 1 Q)).
Section Tr.
Variables (Q : R -> Suite.etat) (T : R). Hypothesis S : Arc.sol 1 Q 0 T.
Lemma bonQ t : 0 < t < T -> Flot.bon (Q t). Proof. intro H. apply (S t H). Qed.
Lemma dist_ t : 0 < t < T -> distance (mot Q) 1 2 t = / Q t Suite.A2 Suite.CG /\ distance (mot Q) 2 3 t = / Q t Suite.A1 Suite.CG /\ distance (mot Q) 3 1 t = / Q t Suite.A3 Suite.CG.
Proof. intro H. destruct (Ballet.dis 1 ltac:(lra) Q t (bonQ t H)) as [a [b c]]. split; [exact b|]. split; [exact c|]. rewrite d_sym. exact a. Qed.
Lemma nm t : 0 < t < T -> Mouvement2.newton 1 1 1 (Ballet.mv 1 Q) t.
Proof. intro H. destruct (S t H) as [B D]. exact (Ballet.newton_mv 1 ltac:(lra) Q t B D). Qed.
End Tr.
Lemma rl_cancels v u : Reduit10.rl v u -> cancels v u. Proof. induction 1; now constructor. Qed.
Lemma newton_ Q T : Arc.sol 1 Q 0 T -> newton_between (mot Q) 0 T.
Proof.
 intros S t i Ht Hi. destruct (nm Q T S t Ht) as [p12 p13 p23 a1 a2 a3 a4 a5 a6 b1 b2 b3 b4 b5 b6]. unfold Mouvement2.acc in *. set (q := Ballet.mv 1 Q) in *. destruct Hi as [->|[->| ->]]; cbn [nx].
 - rewrite d12, d13. refine (conj p12 (conj a1 (conj a2 (conj (der_eq _ _ _ _ b1 _) (der_eq _ _ _ _ b2 _))))); cbn; unfold Rdiv; ring.
 - rewrite (d_sym _ 2 1), d12, d23. refine (conj p23 (conj a3 (conj a4 (conj (der_eq _ _ _ _ b3 _) (der_eq _ _ _ _ b4 _))))); cbn; unfold Rdiv; ring.
 - rewrite (d_sym _ 3 1), (d_sym _ 3 2), d13, d23. refine (conj p13 (conj a5 (conj a6 (conj (der_eq _ _ _ _ b5 _) (der_eq _ _ _ _ b6 _))))); cbn; unfold Rdiv; ring.
Qed.
Lemma constants_ Q T : Arc.sol 1 Q 0 T -> (forall t, 0 < t < T -> Forme6.mom (Q t) = 0 /\ Forme6.ene (Q t) = -1) ->
 forall t, 0 < t < T -> centred (mot Q) t /\ angular_momentum (mot Q) t = 0 /\ energy (mot Q) t = -1.
Proof.
 intros S C t Ht. destruct (C t Ht) as [M E]. pose proof (bonQ Q T S t Ht) as [_ [h1 [h2 [h3 h4]]]]. destruct (dist_ Q T S t Ht) as [e2 [e1 e3]]. unfold Forme6.mom in M. unfold Forme6.ene in E. rewrite h1, h2, h3, h4 in M. rewrite h3, h4 in E.
 split; [|split].
 - unfold centred, total. cbn. repeat split; field.
 - unfold angular_momentum, total. cbn. match type of M with ?a = 0 => transitivity (a / 3); [field|rewrite M; field] end.
 - unfold energy, total. cbn [nx]. rewrite e2, e1, e3. cbn. match type of E with ?a = _ => transitivity a; [|exact E] end. unfold Rdiv. rewrite !Rinv_inv. field.
Qed.
Definition pq (i : nat) : Suite.pa := match i with 1%nat => Suite.A2 | 2%nat => Suite.A1 | _ => Suite.A3 end.
Lemma side_ Q T : Arc.sol 1 Q 0 T -> forall t i, 0 < t < T -> body i -> distance (mot Q) i (nx i) t = / Q t (pq i) Suite.CG.
Proof. intros S t i Ht Hi. destruct (dist_ Q T S t Ht) as [a [b c]]. destruct Hi as [->|[->| ->]]; assumption. Qed.
Lemma tiny_ Q T : Arc.sol 1 Q 0 T -> forall t e, 0 < t < T -> (forall p q, / Q t p Suite.CG < e /\ Rabs (Q t p Suite.CG / Q t q Suite.CG - 1) < e) -> tiny_and_equilateral (mot Q) e t.
Proof.
 intros S t e Ht H. split. intros i Hi. rewrite (side_ Q T S t i Ht Hi). apply (H (pq i) Suite.A3). intros i j Hi Hj. rewrite (side_ Q T S t i Ht Hi), (side_ Q T S t j Ht Hj).
 pose proof (bonQ Q T S t Ht) as [B _]. pose proof (proj1 (B (pq i))) as g1. pose proof (proj1 (B (pq j))) as g2. replace (/ Q t (pq i) Suite.CG / / Q t (pq j) Suite.CG) with (Q t (pq j) Suite.CG / Q t (pq i) Suite.CG) by (field; split; lra). apply H.
Qed.
Lemma area_ Q t : area (mot Q) t = Arc.aire (Q t). Proof. exact (Reseau10.sens_aire Q t). Qed.
(* the image of a motion in a mirror *)
Definition mirror (q : motion) : motion := Motion (X q) (fun i t => - Y q i t) (U q) (fun i t => - V q i t).
Lemma mi_distance q i j t : distance (mirror q) i j t = distance q i j t. Proof. unfold distance. cbn [mirror X Y]. f_equal. ring. Qed.
Lemma mi_area q t : area (mirror q) t = - area q t. Proof. unfold area. cbn [mirror X Y]. ring. Qed.
Lemma mi_newton q a b : newton_between q a b -> newton_between (mirror q) a b.
Proof.
 intros N t i Ht Hi. destruct (N t i Ht Hi) as [d0 [a1 [a2 [b1 b2]]]]. cbv zeta in *. split. rewrite mi_distance. exact d0. split. exact a1.
 split. exact (is_derive_opp (Y q i) t (V q i t) a2). split. refine (der_eq _ _ _ _ b1 _). rewrite !mi_distance. reflexivity.
 refine (der_eq _ _ _ _ (is_derive_opp (V q i) t _ b2) _). rewrite !mi_distance. cbn [mirror Y]. unfold opp; simpl. unfold Rdiv. ring.
Qed.
Lemma mi_constants q t : centred q t /\ angular_momentum q t = 0 /\ energy q t = -1 -> centred (mirror q) t /\ angular_momentum (mirror q) t = 0 /\ energy (mirror q) t = -1.
Proof.
 intros [[c1 [c2 [c3 c4]]] [L E]]. unfold centred, angular_momentum, energy, total in *. split; [|split].
 - cbn [mirror X Y U V]. repeat split; lra. - cbn [mirror X Y U V]. lra.
 - rewrite !mi_distance. cbn [mirror U V]. replace ((- V q 1 t) ^ 2) with (V q 1 t ^ 2) by ring. replace ((- V q 2 t) ^ 2) with (V q 2 t ^ 2) by ring. replace ((- V q 3 t) ^ 2) with (V q 3 t ^ 2) by ring. exact E.
Qed.
Lemma mi_tiny q e t : tiny_and_equilateral q e t -> tiny_and_equilateral (mirror q) e t.
Proof. intros [a b]. split. intros i Hi. rewrite mi_distance. now apply a. intros i j Hi Hj. rewrite !mi_distance. now apply b. Qed.
Lemma mi_middle q j t : middle q j t -> middle (mirror q) j t.
Proof. intros [B [s [H [a b]]]]. split; [exact B|]. exists s. split; [exact H|]. cbn [mirror X Y]. split; [exact a|]. lra. Qed.
Lemma mi_alignments q T n tau e : alignments q T n tau e -> alignments (mirror q) T n tau e.
Proof.
 intros [a [b [c d]]]. split; [exact a|]. split; [exact b|]. split.
 - intros i Hi. destruct (c i Hi) as [m [l [l0 D]]]. split. now apply mi_middle. exists (- l). split. lra. apply (is_derive_ext (fun t => - area q t)). intro. symmetry. apply mi_area. exact (is_derive_opp (area q) (tau i) l D).
 - intros t Ht A. rewrite mi_area in A. apply (d t Ht). lra.
Qed.
Theorem from_big_bang_to_big_crunch : every_word_from_big_bang_to_big_crunch.
Proof.
 intros u s N Hu. destruct (Mot.bang_crunch u N Hu) as [Q [T [Ls [T0 [S [CO [[SS [IL ZL]] [R [NL [G D]]]]]]]]]].
 set (tau := fun i => fst (nth i Ls (0, 0%nat))). set (e := fun i => snd (nth i Ls (0, 0%nat))).
 assert (IN : forall i, (i < length Ls)%nat -> In (nth i Ls (0, 0%nat)) Ls) by (intros; now apply nth_In).
 assert (C1 : newton_between (mot Q) 0 T) by now apply newton_. pose proof (constants_ Q T S CO) as C2.
 assert (C3 : big_bang (mot Q)). { intros a Ha. destruct (G a Ha) as [d [d0 K]]. exists (Rmin d T). split. now apply Rmin_pos. pose proof (Rmin_l d T). pose proof (Rmin_r d T). intros t Ht. apply (tiny_ Q T S). lra. apply K. lra. }
 assert (C4 : big_crunch (mot Q) T). { intros a Ha. destruct (D a Ha) as [d [d0 K]]. exists (Rmin d T). split. now apply Rmin_pos. pose proof (Rmin_l d T). pose proof (Rmin_r d T). intros t Ht. apply (tiny_ Q T S). lra. apply K. lra. }
 assert (MO : forall i j, (i < j < length Ls)%nat -> tau i < tau j).
 { clear -SS. unfold tau. induction SS as [|a L H IH F]; intros i j Hij; cbn [length] in Hij. lia. destruct j as [|j]; [lia|]. destruct i as [|i]; cbn [nth].
   rewrite Forall_forall in F. apply (F (nth j L (0, 0%nat))). apply nth_In. lia. apply IH. lia. }
 assert (C5 : alignments (mot Q) T (length Ls) tau e).
 { split; [|split; [exact MO|split]].
   - intros i Hi. apply (IL _ (IN i Hi)).
   - intros i Hi. destruct (IL _ (IN i Hi)) as [a [b c]]. fold (tau i) in a, b, c. fold (e i) in b. split. apply tr_middle. apply Ballet.type_typ; [lra|apply (bonQ Q T S); exact a|exact b].
     exists (Arc.daire (Q (tau i))). split. exact c. apply (is_derive_ext (fun t => Arc.aire (Q t))). intro. symmetry. apply area_. exact (Reseau10.d_aire_t Q 0 T (tau i) S a).
   - intros t Ht A. rewrite area_ in A. pose proof (ZL t Ht A) as I. apply in_map_iff in I. destruct I as [v [Ev Hv]]. destruct (In_nth _ _ (0, 0%nat) Hv) as [i [Hi En]]. exists i. split; auto. unfold tau. now rewrite En. }
 assert (C6 : cancels (map e (seq 0 (length Ls))) u).
 { apply rl_cancels. replace (map e (seq 0 (length Ls))) with (map snd Ls); [exact R|]. unfold e. clear. apply (nth_ext _ _ 0%nat 0%nat). now rewrite !map_length, seq_length. intros i Hi. rewrite map_length in Hi.
   rewrite (nth_indep (map (fun i => snd (nth i Ls (0, 0%nat))) (seq 0 (length Ls))) 0%nat (snd (nth 0 Ls (0, 0%nat)))) by (rewrite map_length, seq_length; exact Hi). rewrite (map_nth (fun i => snd (nth i Ls (0, 0%nat))) (seq 0 (length Ls)) 0%nat i), seq_nth by exact Hi. change 0%nat with (snd (0, 0%nat)) at 1. rewrite map_nth. reflexivity. }
 assert (L0 : (0 < length Ls)%nat) by lia. pose proof (proj1 C5 0%nat L0) as t0.
 assert (NZ : forall t, 0 < t < tau 0%nat -> area (mot Q) t <> 0).
 { intros t Ht A. destruct (proj2 (proj2 (proj2 C5)) t ltac:(lra) A) as [i [Hi Ei]]. destruct i as [|i]. lra. pose proof (MO 0%nat (Datatypes.S i) ltac:(lia)). lra. }
 assert (CT : forall t, 0 < t < tau 0%nat -> continuous (area (mot Q)) t).
 { intros t Ht. apply (ex_derive_continuous (area (mot Q))). exists (Arc.daire (Q t)). apply (is_derive_ext (fun t => Arc.aire (Q t))). intro. symmetry. apply area_. exact (Reseau10.d_aire_t Q 0 T t S ltac:(lra)). }
 pose proof (Reseau10.meme_signe (area (mot Q)) 0 (tau 0%nat) CT NZ) as SG. set (h := tau 0%nat / 2) in *. assert (Hh : 0 < h < tau 0%nat) by (unfold h; lra). pose proof (NZ h Hh) as Nh.
 assert (E : starts_in s (mot Q) \/ starts_in s (mirror (mot Q))).
 { destruct (Rtotal_order (area (mot Q) h) 0) as [K|[K|K]]; [|contradiction|].
   - assert (F : forall t, 0 < t < tau 0%nat -> area (mot Q) t < 0) by (intros t Ht; pose proof (SG h t Hh Ht); nra). destruct s; [right|left]; exists (tau 0%nat); (split; [lra|]); intros t Ht; pose proof (F t Ht); rewrite ?mi_area; lra.
   - assert (F : forall t, 0 < t < tau 0%nat -> 0 < area (mot Q) t) by (intros t Ht; pose proof (SG h t Hh Ht); nra). destruct s; [left|right]; exists (tau 0%nat); (split; [lra|]); intros t Ht; pose proof (F t Ht); rewrite ?mi_area; lra. }
 destruct E as [E|E].
 - exists (mot Q), T, (length Ls), tau, e. repeat (split; [assumption || lia|]). exact C6.
 - exists (mirror (mot Q)), T, (length Ls), tau, e. split; [exact T0|]. split; [now apply mi_newton|]. split; [intros t Ht; now apply mi_constants, C2|].
   split. { intros a Ha. destruct (C3 a Ha) as [d [d0 K]]. exists d. split; [exact d0|]. intros t Ht. now apply mi_tiny, K. }
   split. { intros a Ha. destruct (C4 a Ha) as [d [d0 K]]. exists d. split; [exact d0|]. intros t Ht. now apply mi_tiny, K. }
   split; [exact E|]. split; [now apply mi_alignments|]. split; [lia|exact C6].
Qed.
Print Assumptions from_big_bang_to_big_crunch.
