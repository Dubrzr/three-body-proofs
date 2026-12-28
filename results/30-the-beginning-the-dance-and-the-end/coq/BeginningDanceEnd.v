(* THE BEGINNING, THE DANCE AND THE END (EQUAL MASSES, ZERO ANGULAR MOMENTUM, NEGATIVE ENERGY).

   Three equal masses move in a plane. Far in the past, two of them are close together, and the third one comes from infinity. The three of them meet
   and dance. Then one of them leaves for ever. The first theorem says that one can choose the body that comes, the dance (any finite word of syzygies,
   up to equal neighbours which erase each other), and the body that leaves. The second one says that the body that comes can also be captured for ever,
   and that the endless dance can be chosen as well. The third one is the same, backwards in time: after an endless dance, one of the bodies is
   expelled at last. A dance without beginning and without end can also be chosen: this is every_sequence_is_followed, in AllFamilies.v.
   The definitions of AllFamilies.v are used (motion, solution, middle, distance, cancels, body, nx), and two of EveryEnding.v:
     expelled q k T :  from the time T on, the two others stay at distance less than 1 from each other, the body k goes away from both at least like
                       6 + (11/10) (t - T), and it is never between them again;
     energy q t     :  the total energy at the time t. *)
From Coq Require Import Reals ZArith List Arith Lia Lra. From Coquelicot Require Import Coquelicot.
Require Import AllFamilies EveryEnding.
Require Mouvement2 Perm2 Final2 Borne9 Reduit10 Tour11 Fuite14 Mouv32 Trajet32 Final32.
Import ListNotations. Open Scope R_scope.

(* Until the time T, the body k comes from infinity: the two others are at distance less than 1 from each other, the body k is at distance at least
   6 + (11/10) (T - t) from both, and it is never between them. *)
Definition comes_from_infinity (q : motion) (k : nat) (T : R) := forall t, t <= T ->
  distance q (nx k) (nx (nx k)) t < 1 /\
  6 + 11 / 10 * (T - t) <= distance q k (nx k) t /\ 6 + 11 / 10 * (T - t) <= distance q k (nx (nx k)) t /\
  ~ middle q k t.

(* The syzygies of q from the time tau 0 to the time tau (n-1) are at the times tau 0 < tau 1 < ... < tau (n-1), and e i is the body in the middle at the time tau i. *)
Definition syzygies_between (q : motion) (n : nat) (tau : nat -> R) (e : nat -> nat) :=
  (forall i, (S i < n)%nat -> tau i < tau (S i)) /\
  (forall i, (i < n)%nat -> middle q (e i) (tau i)) /\
  (forall t j, tau 0%nat <= t <= tau (n - 1)%nat -> middle q j t -> exists i, (i < n)%nat /\ tau i = t /\ e i = j).

(* For every body j, every finite word u in the letters 1, 2, 3 (the empty word included) and every body k, there is a collision-free solution of energy -1
   in which j comes from infinity until the first of n syzygies, these n syzygies write a word that becomes u when equal neighbours are erased,
   and k is expelled from the last of them on. *)
Definition every_arrival_every_dance_every_departure := forall (j : nat) (u : list nat) (k : nat), body j -> (forall a, In a u -> body a) -> body k ->
  exists (q : motion) (n : nat) (tau : nat -> R) (e : nat -> nat),
    solution q /\ (forall t, energy q t = -1) /\ (1 < n)%nat /\
    comes_from_infinity q j (tau 0%nat) /\
    syzygies_between q n tau e /\ cancels (map e (seq 0 n)) u /\
    expelled q k (tau (n - 1)%nat).

(* For every body j and every infinite sequence u of letters, there is a collision-free solution of energy -1 in which j comes from infinity until the time
   tau 0, and which then stays bounded and follows u for ever: all its syzygies after tau 0 are at the times tau 0 < tau 1 < ..., and the first kk n
   ones write a word that becomes u 0, ..., u (n-1), followed by a fixed tail of 135 letters (which depends only on j). *)
Definition every_arrival_then_every_endless_dance := exists tail : nat -> list nat, (forall j, length (tail j) = 135%nat) /\
  forall (j : nat) (u : nat -> nat), body j -> (forall i, body (u i)) ->
  exists (q : motion) (tau : nat -> R) (e : nat -> nat) (kk : nat -> nat) (M : R),
    solution q /\ (forall t, energy q t = -1) /\
    comes_from_infinity q j (tau 0%nat) /\
    (forall i, tau i < tau (S i)) /\ (forall i, middle q (e i) (tau i)) /\ (forall t i, tau 0%nat <= t -> middle q i t -> exists l, tau l = t /\ e l = i) /\
    (forall n, (kk n < kk (S n))%nat) /\ (forall n, cancels (map e (seq 0 (kk n))) (map u (seq 0 n) ++ tail j)) /\
    (forall t i, tau 0%nat <= t -> body i -> Rabs (X q i t) <= M /\ Rabs (Y q i t) <= M).

(* The same, backwards in time: the solution is bounded in the past, and it has followed u since ever (the syzygies are read from the last one, tau 0, to the
   past), and from the time tau 0 on the body k is expelled. *)
Definition every_endless_dance_then_every_departure := exists tail : nat -> list nat, (forall k, length (tail k) = 135%nat) /\
  forall (u : nat -> nat) (k : nat), (forall i, body (u i)) -> body k ->
  exists (q : motion) (tau : nat -> R) (e : nat -> nat) (kk : nat -> nat) (M : R),
    solution q /\ (forall t, energy q t = -1) /\
    (forall i, tau (S i) < tau i) /\ (forall i, middle q (e i) (tau i)) /\ (forall t i, t <= tau 0%nat -> middle q i t -> exists l, tau l = t /\ e l = i) /\
    (forall n, (kk n < kk (S n))%nat) /\ (forall n, cancels (map e (seq 0 (kk n))) (map u (seq 0 n) ++ tail k)) /\
    (forall t i, t <= tau 0%nat -> body i -> Rabs (X q i t) <= M /\ Rabs (Y q i t) <= M) /\
    expelled q k (tau 0%nat).

(* ------------------------------------------- proofs : translation from Final32.v, and the reversal of time ------------------------------------------- *)
Module M := Mouvement2.
Lemma tr_comes q k T : body k -> Mouv32.s_arrive q k T -> comes_from_infinity (tr q) k T.
Proof.
 intros Hk H t Ht. destruct (H t Ht) as [N D]. destruct (nx_others k Hk) as [b1 [b2 [n1 [n2 n3]]]]. destruct (D (nx k) (nx (nx k)) b1 b2 n1 n2 n3) as [d1 d2]. destruct (D (nx (nx k)) (nx k) b2 b1 n2 n1 (not_eq_sym n3)) as [_ d3].
 assert (P : 0 <= 6 + 11 / 10 * (T - t)) by lra. rewrite !tr_dist2 by assumption. split; [|split; [|split]].
 - rewrite <- sqrt_1. apply sqrt_lt_1_alt. split; [|exact d1]. unfold Fuite14.dist2. pose proof (pow2_ge_0 (Tour11.px q (nx k) t - Tour11.px q (nx (nx k)) t)). pose proof (pow2_ge_0 (Tour11.py q (nx k) t - Tour11.py q (nx (nx k)) t)). lra.
 - now apply sqrt_ge.
 - now apply sqrt_ge.
 - intro K. apply N. now apply tr_middle.
Qed.
Theorem the_beginning_the_dance_and_the_end : every_arrival_every_dance_every_departure.
Proof.
 intros j u k Hj Hu Hk. destruct (Final32.trajet u j k Hj Hk Hu) as [q [tau [v [m [L [m0 [S [En [T0 [T1 [T2 [T3 [C [A E]]]]]]]]]]]]]].
 exists (tr q), (Datatypes.S m), tau, (fun i => nth i v 0%nat). assert (E1 : (Datatypes.S m - 1)%nat = m) by lia. rewrite E1.
 split; [now apply tr_solution|]. split; [intro t; rewrite tr_energy; apply En|]. split; [lia|]. split; [rewrite T0; now apply tr_comes|].
 split. { unfold syzygies_between. rewrite E1. split; [intros i Hi; apply T1; lia|]. split; [intros i Hi; apply tr_middle, T2; lia|].
   intros t i Ht Hi. rewrite T0 in Ht. apply tr_middle in Hi. destruct (T3 t i Ht Hi) as [l [l1 [l2 l3]]]. exists l. repeat split; auto. lia. }
 split; [rewrite <- L, map_nth_seq; now apply tr_cancels|]. now apply tr_expelled.
Qed.
Definition tail_ (j : nat) : list nat := map (Trajet32.nom_ j) (rev detour).
Lemma tail_len j : length (tail_ j) = 135%nat. Proof. unfold tail_. rewrite map_length, rev_length. reflexivity. Qed.
Lemma capture_tr (j : nat) (u : nat -> nat) : body j -> (forall i, body (u i)) ->
  exists (q : motion) (tau : nat -> R) (e : nat -> nat) (kk : nat -> nat) (M : R),
    solution q /\ (forall t, energy q t = -1) /\ comes_from_infinity q j 0 /\ tau 0%nat = 0 /\
    (forall i, tau i < tau (S i)) /\ (forall i, middle q (e i) (tau i)) /\ (forall t i, 0 <= t -> middle q i t -> exists l, tau l = t /\ e l = i) /\
    (forall n, (kk n < kk (S n))%nat) /\ (forall n, cancels (map e (seq 0 (kk n))) (map u (seq 0 n) ++ tail_ j)) /\
    (forall t i, 0 <= t -> body i -> Rabs (X q i t) <= M /\ Rabs (Y q i t) <= M).
Proof.
 intros Hj Hu. destruct (Final32.capture u j Hj Hu) as [q [tau [e [kk [M0 [S [En [A [T0 [T1 [T2 [T3 [K [C B]]]]]]]]]]]]]].
 exists (tr q), tau, e, kk, M0. split; [now apply tr_solution|]. split; [intro t; rewrite tr_energy; apply En|]. split; [now apply tr_comes|]. split; [exact T0|]. split; [exact T1|].
 split; [intro i; apply tr_middle, T2|]. split; [intros t i Ht Hi; apply tr_middle in Hi; exact (T3 t i Ht Hi)|]. split; [exact K|]. split; [intro n; apply tr_cancels; exact (C n)|].
 intros t i Ht Hi. destruct (B t Ht) as [a [b c]]. destruct Hi as [->|[->| ->]]; assumption.
Qed.
Theorem captured_for_ever : every_arrival_then_every_endless_dance.
Proof.
 exists tail_. split; [exact tail_len|]. intros j u Hj Hu. destruct (capture_tr j u Hj Hu) as [q [tau [e [kk [M0 [S [En [A [T0 [T1 [T2 [T3 [K [C B]]]]]]]]]]]]]].
 exists q, tau, e, kk, M0. rewrite T0. repeat (split; [assumption|]). exact B.
Qed.
(* the same motion, backwards in time *)
Definition backwards (q : motion) : motion := Motion (fun i t => X q i (- t)) (fun i t => Y q i (- t)) (fun i t => - U q i (- t)) (fun i t => - V q i (- t)).
Lemma ba_der (f : R -> R) t l : is_derive f (- t) l -> is_derive (fun s => f (- s)) t (- l).
Proof. intro H. replace (- l) with (scal (-1) l) by (unfold scal; simpl; unfold mult; simpl; ring). apply (is_derive_comp f (fun s => - s) t l (-1) H). auto_derive; [exact I|ring]. Qed.
Lemma ba_der' (f : R -> R) t l : is_derive f (- t) l -> is_derive (fun s => - f (- s)) t l.
Proof. intro H. replace l with (opp (- l)) by (unfold opp; simpl; ring). apply (is_derive_opp (fun s => f (- s)) t (- l)). now apply ba_der. Qed.
Lemma ba_solution q : solution q -> solution (backwards q).
Proof.
 intros [N [I [L E]]]. split; [|split; [|split]].
 - intros t i Hi. destruct (N (- t) i Hi) as [d0 [a1 [a2 [b1 b2]]]]. cbv zeta in *. split; [exact d0|]. split; [exact (ba_der (X q i) t _ a1)|]. split; [exact (ba_der (Y q i) t _ a2)|]. split; [exact (ba_der' (U q i) t _ b1)|exact (ba_der' (V q i) t _ b2)].
 - intro t. destruct (I (- t)) as [h1 h2]. unfold total in *. cbn [backwards U V]. lra.
 - intro t. pose proof (L (- t)) as h. unfold total in *. cbn [backwards X Y U V]. lra.
 - intro t. pose proof (E (- t)) as h. unfold total in *. cbn [backwards U V]. change (distance (backwards q) 1 (nx 1) t) with (distance q 1 (nx 1) (- t)). change (distance (backwards q) 2 (nx 2) t) with (distance q 2 (nx 2) (- t)). change (distance (backwards q) 3 (nx 3) t) with (distance q 3 (nx 3) (- t)).
   replace ((- U q 1 (- t)) ^ 2) with (U q 1 (- t) ^ 2) by ring. replace ((- U q 2 (- t)) ^ 2) with (U q 2 (- t) ^ 2) by ring. replace ((- U q 3 (- t)) ^ 2) with (U q 3 (- t) ^ 2) by ring. replace ((- V q 1 (- t)) ^ 2) with (V q 1 (- t) ^ 2) by ring. replace ((- V q 2 (- t)) ^ 2) with (V q 2 (- t) ^ 2) by ring. replace ((- V q 3 (- t)) ^ 2) with (V q 3 (- t) ^ 2) by ring. exact h.
Qed.
Lemma ba_energy q t : energy (backwards q) t = energy q (- t).
Proof. unfold energy, total. cbn [backwards U V]. change (distance (backwards q) 1 (nx 1) t) with (distance q 1 (nx 1) (- t)). change (distance (backwards q) 2 (nx 2) t) with (distance q 2 (nx 2) (- t)). change (distance (backwards q) 3 (nx 3) t) with (distance q 3 (nx 3) (- t)). f_equal. field. Qed.
Lemma ba_middle q j t : middle (backwards q) j t <-> middle q j (- t). Proof. unfold middle. cbn [backwards X Y]. tauto. Qed.
Theorem free_at_last : every_endless_dance_then_every_departure.
Proof.
 exists tail_. split; [exact tail_len|]. intros u k Hu Hk. destruct (capture_tr k u Hk Hu) as [q [tau [e [kk [M0 [S [En [A [T0 [T1 [T2 [T3 [K [C B]]]]]]]]]]]]]].
 exists (backwards q), (fun i => - tau i), e, kk, M0. rewrite T0, Ropp_0. split; [now apply ba_solution|]. split; [intro t; rewrite ba_energy; apply En|]. split; [intro i; pose proof (T1 i); lra|].
 split; [intro i; apply ba_middle; rewrite Ropp_involutive; apply T2|]. split; [intros t i Ht Hi; apply ba_middle in Hi; destruct (T3 (- t) i ltac:(lra) Hi) as [l [l1 l2]]; exists l; split; [lra|exact l2]|].
 split; [exact K|]. split; [exact C|]. split; [intros t i Ht Hi; cbn [backwards X Y]; apply B; [lra|exact Hi]|].
 intros t Ht. destruct (A (- t) ltac:(lra)) as [a [b [c d]]]. replace (0 - - t) with (t - 0) in b, c by ring. split; [exact a|]. split; [exact b|]. split; [exact c|]. intro K1. apply d. now apply ba_middle.
Qed.
Print Assumptions the_beginning_the_dance_and_the_end.
Print Assumptions captured_for_ever.
Print Assumptions free_at_last.
