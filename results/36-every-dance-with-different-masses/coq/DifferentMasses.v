(* EVERY DANCE, WITH STARS OF DIFFERENT MASSES (ZERO ANGULAR MOMENTUM).

   Result X says that every reduced free homotopy class of the planar three-body problem is realized at zero angular momentum when the three masses are equal.
   Here the masses are 1, 1 and 1/2, or any three masses close enough to them: there is a whole neighbourhood of (1, 1, 1/2), hence also triples of three different masses,
   for which every class is realized and every infinite sequence is followed. Only the ratios of the masses matter.

   This is the file to read first. Every notion used in the theorems is defined here, starting from the real numbers and the derivative
   (is_derive is Coquelicot's "f has derivative l at t"). Nothing below refers to the other files, except the short proofs at the end, which
   only translate the theorems of FamillesM.v, where the work is done. *)
From Coq Require Import Reals ZArith List Arith Lia Lra. From Coquelicot Require Import Coquelicot.
Require Mecanique Mouvement2 Perm2 Final2 Suites2 Enum SuiteM BalletM Reseau10M Reduit10 Infini10M PoidsM AtlasM FamillesM.
Import ListNotations. Open Scope R_scope.

(* ------------------------------------------------ the three-body problem ------------------------------------------------ *)

(* Bodies 1, 2, 3 in the plane: positions (X i t, Y i t), velocities (U i t, V i t). *)
Record motion := Motion { X : nat -> R -> R; Y : nat -> R -> R; U : nat -> R -> R; V : nat -> R -> R }.
Definition body (i : nat) := i = 1%nat \/ i = 2%nat \/ i = 3%nat.
(* 1 -> 2 -> 3 -> 1 : the two other bodies are nx i and nx (nx i) *)
Definition nx (i : nat) : nat := match i with 1%nat => 2%nat | 2%nat => 3%nat | _ => 1%nat end.
Definition total (f : nat -> R) := f 1%nat + f 2%nat + f 3%nat.
Definition distance (q : motion) (i j : nat) (t : R) := sqrt ((X q i t - X q j t)^2 + (Y q i t - Y q j t)^2).

(* Newton's law at every time, with the masses m 1, m 2, m 3 and G = 1, and without collision *)
Definition newton (m : nat -> R) (q : motion) := forall t i, body i -> let j := nx i in let k := nx j in
  0 < distance q i j t /\
  is_derive (X q i) t (U q i t) /\ is_derive (Y q i) t (V q i t) /\
  is_derive (U q i) t (- m j * (X q i t - X q j t) / distance q i j t ^ 3 - m k * (X q i t - X q k t) / distance q i k t ^ 3) /\
  is_derive (V q i) t (- m j * (Y q i t - Y q j t) / distance q i j t ^ 3 - m k * (Y q i t - Y q k t) / distance q i k t ^ 3).
Definition momentum_zero (m : nat -> R) (q : motion) := forall t, total (fun i => m i * U q i t) = 0 /\ total (fun i => m i * V q i t) = 0.
Definition angular_momentum_zero (m : nat -> R) (q : motion) := forall t, total (fun i => m i * (X q i t * V q i t - Y q i t * U q i t)) = 0.
Definition energy_negative (m : nat -> R) (q : motion) := forall t,
  total (fun i => m i * (U q i t ^ 2 + V q i t ^ 2) / 2) - total (fun i => m i * m (nx i) / distance q i (nx i) t) < 0.
Definition solution (m : nat -> R) (q : motion) := newton m q /\ momentum_zero m q /\ angular_momentum_zero m q /\ energy_negative m q.

(* the whole triangle has turned by the angle a after the time P : q is a relative periodic solution *)
Definition turns (q : motion) (P a : R) := forall t i, body i ->
  X q i (t + P) = cos a * X q i t - sin a * Y q i t /\ Y q i (t + P) = sin a * X q i t + cos a * Y q i t.

(* ----------------------------------------------------- syzygies ------------------------------------------------------- *)

(* syzygy of type j : body j lies strictly between the two others *)
Definition middle (q : motion) (j : nat) (t : R) := body j /\ exists s, 0 < s < 1 /\
  X q j t = (1 - s) * X q (nx j) t + s * X q (nx (nx j)) t /\ Y q j t = (1 - s) * Y q (nx j) t + s * Y q (nx (nx j)) t.
(* twice the signed area of the triangle : its sign says in which hemisphere of the shape sphere the motion is *)
Definition area (q : motion) (t : R) := (X q 2%nat t - X q 1%nat t) * (Y q 3%nat t - Y q 1%nat t) - (Y q 2%nat t - Y q 1%nat t) * (X q 3%nat t - X q 1%nat t).
(* the syzygies of q occur at the increasing times tau l, l in Z, and at no other time ; e l is the body in the middle ; the triangle is flipped each time *)
Definition syzygies (q : motion) (tau : Z -> R) (e : Z -> nat) :=
  (forall l, tau l < tau (l + 1)%Z) /\
  (forall l, middle q (e l) (tau l)) /\
  (forall t j, middle q j t -> exists l, tau l = t /\ e l = j) /\
  (forall l t t', tau (l - 1)%Z < t < tau l -> tau l < t' < tau (l + 1)%Z -> area q t * area q t' < 0).

(* ------------------------------------------------------- words -------------------------------------------------------- *)

(* the periodic sequence ... v v v ... *)
Definition letter (v : list nat) (l : Z) : nat := nth (Z.to_nat (l mod Z.of_nat (length v))) v 0%nat.
(* cyclic words : erase two equal neighbours, or start reading elsewhere. No letter is ever added. *)
Inductive step : list nat -> list nat -> Prop :=
 | erase : forall x a y, step (x ++ a :: a :: y) (x ++ y)
 | rotate : forall x y, step (x ++ y) (y ++ x).
Inductive reduces : list nat -> list nat -> Prop :=
 | reduces_refl : forall v, reduces v v
 | reduces_step : forall v w u, step v w -> reduces w u -> reduces v u.
(* plain words : erase two equal neighbours *)
Inductive cancels : list nat -> list nat -> Prop :=
 | cancels_refl : forall v, cancels v v
 | cancels_erase : forall x a y u, cancels (x ++ y) u -> cancels (x ++ a :: a :: y) u.
(* n letters of the sequence e, from rank i *)
Definition segment (e : Z -> nat) (i : Z) (n : nat) : list nat := map (fun j => e (i + Z.of_nat j)%Z) (seq 0 n).
(* a fixed word of 34 letters *)
Definition detour : list nat := (concat (repeat [1;2;1;2;3] 6) ++ [1;2;1;2])%nat.

(* ---------------------------------------------------- the theorems ----------------------------------------------------- *)

Definition every_class_is_realized (m : nat -> R) := forall (u : list nat) (N : nat), u <> [] -> Nat.even (length u) = true -> (forall a, In a u -> body a) ->
  exists (q : motion) (P a : R) (v : list nat) (tau : Z -> R),
    solution m q /\ 0 < P /\ turns q P a /\
    syzygies q tau (letter v) /\ (forall l, tau (l + Z.of_nat (length v))%Z = tau l + P) /\   (* v : the syzygies over one period *)
    (N <= length v)%nat /\ reduces v u.

Definition every_sequence_is_followed (m : nat -> R) := forall u : Z -> nat, (forall i, body (u i)) ->
  exists (q : motion) (tau : Z -> R) (e : Z -> nat) (k : Z -> Z),
    solution m q /\ syzygies q tau e /\ (forall i, k i < k (i + 1))%Z /\
    forall i n, (0 < n)%nat -> cancels (segment e (k i) (Z.to_nat (k (i + Z.of_nat n)%Z - k i))) (detour ++ segment u i n ++ rev detour).

(* the masses m 1, m 2, m 3 are within eps of 1, 1, 1/2 *)
Definition near (eps : R) (m : nat -> R) := Rabs (m 1%nat - 1) < eps /\ Rabs (m 2%nat - 1) < eps /\ Rabs (m 3%nat - 1 / 2) < eps.

(* ------------------------------------- proofs : translation from FamillesM.v ------------------------------------------- *)

Module M := Mouvement2.
Definition tr (q : M.mouvement) : motion := Motion
 (fun i => match i with 1%nat => M.x1 q | 2%nat => M.x2 q | _ => M.x3 q end) (fun i => match i with 1%nat => M.y1 q | 2%nat => M.y2 q | _ => M.y3 q end)
 (fun i => match i with 1%nat => M.vx1 q | 2%nat => M.vx2 q | _ => M.vx3 q end) (fun i => match i with 1%nat => M.vy1 q | 2%nat => M.vy2 q | _ => M.vy3 q end).
Lemma d12 q t : distance (tr q) 1 2 t = M.D12 q t. Proof. reflexivity. Qed.
Lemma d13 q t : distance (tr q) 1 3 t = M.D13 q t. Proof. reflexivity. Qed.
Lemma d23 q t : distance (tr q) 2 3 t = M.D23 q t. Proof. reflexivity. Qed.
Lemma d_sym q i j t : distance q i j t = distance q j i t. Proof. unfold distance. f_equal. ring. Qed.
Lemma der_eq (f : R -> R) (t a b : R) : is_derive f t a -> a = b -> is_derive f t b. Proof. now intros H <-. Qed.
Lemma tr_solution m q : Final2.solution_globale (m 1%nat) (m 2%nat) (m 3%nat) q -> solution m (tr q).
Proof.
 intro S. assert (N : forall t, M.newton (m 1%nat) (m 2%nat) (m 3%nat) q t). { intro t. destruct (S (t - 1)) as [H _]. apply H. lra. }
 assert (C : forall t, M.impx (m 1%nat) (m 2%nat) (m 3%nat) q t = 0 /\ M.impy (m 1%nat) (m 2%nat) (m 3%nat) q t = 0 /\ M.moment (m 1%nat) (m 2%nat) (m 3%nat) q t = 0 /\ M.energie (m 1%nat) (m 2%nat) (m 3%nat) q t < 0).
 { intro t. destruct (Perm2.constantes (m 1%nat) (m 2%nat) (m 3%nat) (t - 1) q (S (t - 1))) as [ka [K H]]. destruct (H t ltac:(lra)) as [h1 [h2 [h3 h4]]]. repeat split; auto. lra. }
 split; [|split; [|split]].
 - intros t i Hi. destruct (N t) as [p12 p13 p23 a1 a2 a3 a4 a5 a6 b1 b2 b3 b4 b5 b6]. unfold M.acc in *. destruct Hi as [->|[->| ->]]; cbn [nx].
   + rewrite d12, d13. refine (conj p12 (conj a1 (conj a2 (conj (der_eq _ _ _ _ b1 _) (der_eq _ _ _ _ b2 _))))); cbn; unfold Rdiv; ring.
   + rewrite (d_sym _ 2 1), d12, d23. refine (conj p23 (conj a3 (conj a4 (conj (der_eq _ _ _ _ b3 _) (der_eq _ _ _ _ b4 _))))); cbn; unfold Rdiv; ring.
   + rewrite (d_sym _ 3 1), (d_sym _ 3 2), d13, d23. refine (conj p13 (conj a5 (conj a6 (conj (der_eq _ _ _ _ b5 _) (der_eq _ _ _ _ b6 _))))); cbn; unfold Rdiv; ring.
 - intro t. destruct (C t) as [h1 [h2 _]]. unfold M.impx, M.impy in *. unfold total; cbn. split; lra.
 - intro t. destruct (C t) as [_ [_ [h3 _]]]. unfold M.moment in h3. unfold total; cbn. lra.
 - intro t. destruct (C t) as [_ [_ [_ h4]]]. unfold M.energie, M.cinetique, M.potentiel in h4. unfold total. cbn [nx]. rewrite (d_sym _ 3 1), d12, d13, d23. cbn [tr U V].
   replace (m 3%nat * m 1%nat / M.D13 q t) with (m 1%nat * m 3%nat / M.D13 q t) by (unfold Rdiv; ring). lra.
Qed.
Lemma tr_middle q j t : middle (tr q) j t <-> Perm2.type j q t.
Proof.
 split.
 - intros [B [s [H [E1 E2]]]]. destruct B as [->|[->| ->]]; cbn in E1, E2 |- *; unfold Perm2.entre.
   + exists s. repeat split; lra.
   + exists (1 - s). repeat split; lra.
   + exists s. repeat split; lra.
 - destruct j as [|[|[|[|j]]]]; cbn; [contradiction| | | |contradiction]; unfold Perm2.entre; intros [s [H [E1 E2]]].
   + split; [now left|]. exists s. cbn. repeat split; lra.
   + split; [right; now left|]. exists (1 - s). cbn. repeat split; lra.
   + split; [right; now right|]. exists s. cbn. repeat split; lra.
Qed.
Lemma tr_area q t : area (tr q) t = Reseau10M.sens q t. Proof. reflexivity. Qed.
Lemma tr_turns q P a : BalletM.tourne q P a -> turns (tr q) P a.
Proof. intros H t i [->|[->| ->]]; cbn; apply (H t). Qed.
Lemma tr_syzygies q tau e : (forall l, tau l < tau (l + 1)%Z) -> (forall l, Perm2.type (e l) q (tau l)) -> (forall t j, Perm2.type j q t -> exists l, tau l = t /\ e l = j) ->
 (forall l t t', tau (l - 1)%Z < t < tau l -> tau l < t' < tau (l + 1)%Z -> Reseau10M.sens q t * Reseau10M.sens q t' < 0) -> syzygies (tr q) tau e.
Proof. intros H1 H2 H3 H4. split; [exact H1|]. split. intro l. apply tr_middle, H2. split. intros t j H. apply H3, tr_middle, H. exact H4. Qed.
Lemma tr_reduces v u : Reduit10.se_reduit v u -> reduces v u.
Proof. induction 1 as [|u v w H _ IH]. constructor. eapply reduces_step; [|exact IH]. destruct H; constructor. Qed.
Lemma tr_cancels v u : Reduit10.rl v u -> cancels v u.
Proof. induction 1; constructor; auto. Qed.


Definition weights (m : nat -> R) : SuiteM.ms := SuiteM.Poids (m 1%nat) (m 2%nat) (m 3%nat).
Lemma near_weights m : near PoidsM.eps0 m -> PoidsM.proche (weights m) (PoidsM.nom 3).
Proof. intros [a [b c]]. unfold PoidsM.proche, weights. cbn [PoidsM.nom SuiteM.m1 SuiteM.m2 SuiteM.m3]. repeat split; now apply Rlt_le. Qed.
Theorem classes m : near PoidsM.eps0 m -> every_class_is_realized m.
Proof.
 intros Hm u N H0 H1 H2.
 destruct (FamillesM.une_infinite_de_facons (weights m) (near_weights m Hm) u H0 H1 H2 N) as [q [P [a [v [tau [S [P0 [T [T1 [T2 [T3 [T4 [T5 [L R]]]]]]]]]]]]]].
 exists (tr q), P, a, v, tau. split; [now apply tr_solution|]. split; [exact P0|]. split; [now apply tr_turns|]. split; [now apply tr_syzygies|]. split; [exact T2|]. split; [exact L|]. now apply tr_reduces.
Qed.
Theorem sequences m : near PoidsM.eps0 m -> every_sequence_is_followed m.
Proof.
 intros Hm u B. destruct (FamillesM.toutes_les_suites (weights m) (near_weights m Hm) u B) as [q [tau [e [k [S [T1 [T3 [T4 [T5 [K C]]]]]]]]]].
 exists (tr q), tau, e, k. split; [now apply tr_solution|]. split.
 - apply tr_syzygies; auto. intro l. pose proof (T1 l). pose proof AtlasM.tmM_0. lra.
 - split; [exact K|]. intros i n Hn. apply tr_cancels. exact (C i n Hn).
Qed.

(* ---------------------------------------------------- the results ------------------------------------------------------- *)

(* one number eps > 0, and all the masses within eps of 1, 1, 1/2 *)
Theorem every_dance_with_masses_near_1_1_half :
  exists eps, 0 < eps /\ forall m, near eps m -> every_class_is_realized m /\ every_sequence_is_followed m.
Proof. exists PoidsM.eps0. split. exact PoidsM.e00. intros m Hm. split. now apply classes. now apply sequences. Qed.

(* the third star is exactly half as heavy as the two others *)
Definition half (i : nat) : R := match i with 3%nat => 1 / 2 | _ => 1 end.
Theorem every_dance_when_the_third_mass_is_half : every_class_is_realized half /\ every_sequence_is_followed half.
Proof.
 destruct every_dance_with_masses_near_1_1_half as [eps [e0 H]]. apply H. unfold near, half. rewrite !Rminus_diag_eq by reflexivity. rewrite Rabs_R0. auto.
Qed.

(* three stars of three different masses *)
Theorem every_dance_with_three_different_masses : exists m : nat -> R,
  0 < m 3%nat < m 2%nat /\ m 2%nat < m 1%nat /\ every_class_is_realized m /\ every_sequence_is_followed m.
Proof.
 destruct every_dance_with_masses_near_1_1_half as [eps [e0 H]]. set (d := Rmin (eps / 2) (1 / 4)).
 assert (d0 : 0 < d) by (unfold d; apply Rmin_pos; lra). assert (d1 : d <= eps / 2) by apply Rmin_l. assert (d2 : d <= 1 / 4) by apply Rmin_r. clearbody d.
 exists (fun i => match i with 1%nat => 1 + d | 2%nat => 1 | _ => 1 / 2 end). split; [lra|]. split; [lra|]. apply H. unfold near. repeat split.
 - replace (1 + d - 1) with d by ring. rewrite Rabs_right; lra.
 - rewrite Rminus_diag_eq, Rabs_R0 by reflexivity. exact e0.
 - rewrite Rminus_diag_eq, Rabs_R0 by reflexivity. exact e0.
Qed.
Print Assumptions every_dance_with_masses_near_1_1_half.
Print Assumptions every_dance_when_the_third_mass_is_half.
Print Assumptions every_dance_with_three_different_masses.
