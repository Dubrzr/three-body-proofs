(* EVERY FAMILY, AT A SAFE DISTANCE (EQUAL MASSES, ZERO ANGULAR MOMENTUM).

   Result X says that every reduced free homotopy class is realized. Here the constants are chosen first, once for all classes: one smallest distance d,
   one largest distance D and one smallest kinetic energy c. The first theorem says that every class is realized by a solution of energy -1 which always
   respects them, and that every infinite sequence is followed by such a solution. The second theorem says the same thing with the virial annulus of
   R. Montgomery (arXiv 2603.18434, formula 1.5 and Question 3).
   The definitions of AllFamilies.v are used (motion, distance, solution, turns, syzygies, letter, reduces, cancels, segment, detour); the new ones are below. *)
From Coq Require Import Reals ZArith List Arith Lia Lra. From Coquelicot Require Import Coquelicot.
Require Import AllFamilies.
Require Mouvement2 Perm2 Final2 Ballet Suite Flot Forme6 Reseau10 Reduit10 Infini10 Figures10 Familles10 Atlas9 Voisin38 Local38 Blocs38 Eventail38 Sur38 Famille38.
Import ListNotations. Open Scope R_scope.

Definition kinetic (q : motion) (t : R) := total (fun i => (U q i t ^ 2 + V q i t ^ 2) / 2).
Definition potential (q : motion) (t : R) := total (fun i => 1 / distance q i (nx i) t).
Definition energy_is_minus_one (q : motion) := forall t, kinetic q t - potential q t = -1.

(* at every time the three distances are between d and D, and the kinetic energy is at least c *)
Definition safe (d D c : R) (q : motion) := forall t, c <= kinetic q t /\ forall i, body i -> d <= distance q i (nx i) t <= D.

Definition every_class_at_a_safe_distance := exists d D c, 0 < d /\ 0 < c /\
  (forall u : list nat, u <> [] -> Nat.even (length u) = true -> (forall a, In a u -> body a) ->
    exists (q : motion) (P a : R) (v : list nat) (tau : Z -> R),
      solution q /\ energy_is_minus_one q /\ safe d D c q /\
      0 < P /\ turns q P a /\ syzygies q tau (letter v) /\ (forall l, tau (l + Z.of_nat (length v))%Z = tau l + P) /\ reduces v u) /\
  (forall u : Z -> nat, (forall i, body (u i)) ->
    exists (q : motion) (tau : Z -> R) (e : Z -> nat) (k : Z -> Z),
      solution q /\ energy_is_minus_one q /\ safe d D c q /\
      syzygies q tau e /\ (forall i, k i < k (i + 1))%Z /\
      forall i n, (0 < n)%nat -> cancels (segment e (k i) (Z.to_nat (k (i + Z.of_nat n)%Z - k i))) (detour ++ segment u i n ++ rev detour)).

(* the virial annulus of thickness k, for the energy -1 : no brake and no collision when k < 1 *)
Definition in_annulus (k : R) (q : motion) := forall t, 2 / (1 + k) <= potential q t <= 2 / (1 - k).

Definition one_annulus_for_every_class := exists k, 0 < k < 1 /\
  forall u : list nat, u <> [] -> Nat.even (length u) = true -> (forall a, In a u -> body a) ->
    exists (q : motion) (P a : R) (v : list nat) (tau : Z -> R),
      solution q /\ energy_is_minus_one q /\ in_annulus k q /\
      0 < P /\ turns q P a /\ syzygies q tau (letter v) /\ (forall l, tau (l + Z.of_nat (length v))%Z = tau l + P) /\ reduces v u.

(* ------------------------------------------ proofs : translation from Famille38.v ------------------------------------------- *)

Lemma tr_kinetic Q t : Flot.bon (Q t) -> kinetic (tr (Ballet.mv 1 Q)) t = Voisin38.Cin (Q t).
Proof. intros [_ [_ [_ [h3 h4]]]]. unfold kinetic, total, Voisin38.Cin. cbn [tr U V Ballet.mv M.vx1 M.vy1 M.vx2 M.vy2 M.vx3 M.vy3]. rewrite h3, h4. field. Qed.
Lemma tr_distances Q t : Flot.bon (Q t) -> distance (tr (Ballet.mv 1 Q)) 1 2 t = / Q t Suite.A2 Suite.CG /\ distance (tr (Ballet.mv 1 Q)) 2 3 t = / Q t Suite.A1 Suite.CG /\ distance (tr (Ballet.mv 1 Q)) 3 1 t = / Q t Suite.A3 Suite.CG.
Proof. intro B. destruct (Ballet.dis 1 ltac:(lra) Q t B) as [e1 [e2 e3]]. rewrite (d_sym _ 3 1), d12, d13, d23. auto. Qed.
Lemma tr_energy Q t : Flot.bon (Q t) -> Forme6.ene (Q t) = -1 -> kinetic (tr (Ballet.mv 1 Q)) t - potential (tr (Ballet.mv 1 Q)) t = -1.
Proof.
 intros B E. rewrite tr_kinetic by exact B. destruct (tr_distances Q t B) as [e1 [e2 e3]]. unfold potential, total. cbn [nx]. rewrite e1, e2, e3. rewrite <- E. unfold Voisin38.Cin, Forme6.ene.
 unfold Rdiv. rewrite !Rinv_inv. field.
Qed.
Lemma tr_safe k C Q : 0 < C -> (forall t, Flot.bon (Q t)) -> (forall t, Local38.surv k C (Q t)) -> safe (/ C) C k (tr (Ballet.mv 1 Q)).
Proof.
 intros C0 B S t. destruct (S t) as [K G]. split. now rewrite tr_kinetic. destruct (tr_distances Q t (B t)) as [e1 [e2 e3]].
 assert (H : forall g, / C <= g <= C -> / C <= / g <= C). { intros g Hg. pose proof (Rinv_0_lt_compat C C0). split. apply Rinv_le_contravar; lra. rewrite <- (Rinv_inv C). apply Rinv_le_contravar; lra. }
 intros i [->|[->| ->]]; cbn [nx]; rewrite ?e1, ?e2, ?e3; apply H, G.
Qed.

Theorem every_family_at_a_safe_distance : every_class_at_a_safe_distance.
Proof.
 destruct Famille38.marges_communes as [k [C [k0 [C0 [HP HI]]]]]. exists (/ C), C, k. split. now apply Rinv_0_lt_compat. split. exact k0. split.
 - intros u u0 ue Lu. destruct (HP u u0 ue Lu) as [Q [P [a [tau [S [B [E [G [P0 [T [T1 [T2 [T3 [T4 T5]]]]]]]]]]]]]].
   exists (tr (Ballet.mv 1 Q)), P, a, (concat (map (Figures10.V Atlas9.kP9 Atlas9.kF9 Atlas10.kY Atlas10.kZ Chemin9.nP Chemin9.nF Atlas10.nY Atlas10.nZ Blocs38.bs) u)), tau.
   split; [now apply tr_solution|]. split; [intro t; now apply tr_energy|]. split; [now apply tr_safe|]. split; [exact P0|]. split; [now apply tr_turns|]. split; [now apply tr_syzygies|]. split; [exact T2|].
   apply tr_reduces. now apply Famille38.mots_red.
 - intros u Lu. destruct (HI u Lu) as [Q [tau [e [kk [S [B [E [G [T1 [T3 [T4 [T5 [K W]]]]]]]]]]]]].
   exists (tr (Ballet.mv 1 Q)), tau, e, kk. split; [now apply tr_solution|]. split; [intro t; now apply tr_energy|]. split; [now apply tr_safe|]. split.
   + apply tr_syzygies; auto. intro l. pose proof (T1 l). pose proof Atlas9.tm9_0. lra.
   + split; [exact K|]. intros i n Hn. apply tr_cancels. unfold segment. fold (Infini10.tranche e (kk i) (Z.to_nat (kk (i + Z.of_nat n)%Z - kk i))). rewrite W.
     apply (Reduit10.rl_concat _ Familles10.f_ Figures10.lettre Blocs38.mots38). intro N. apply (f_equal (@length _)) in N. unfold Infini10.tranche in N. rewrite map_length, seq_length in N. simpl in N. lia.
     intros b Hb. unfold Infini10.tranche in Hb. apply in_map_iff in Hb. destruct Hb as [j [<- _]]. apply Lu.
Qed.

Theorem question_3_of_montgomery : one_annulus_for_every_class.
Proof.
 destruct every_family_at_a_safe_distance as [d [D [c [d0 [c0 [H _]]]]]]. set (e := Rmin (1 / 2) (Rmin (2 * c / (1 + c)) (2 * d / 3))).
 assert (a1 : 0 < 2 * c / (1 + c)) by (apply Rdiv_lt_0_compat; lra). assert (a2 : 0 < 2 * d / 3) by lra.
 assert (e0 : 0 < e) by (unfold e; repeat apply Rmin_pos; lra). assert (e1 : e <= 1 / 2) by apply Rmin_l. assert (e2 : e <= Rmin (2 * c / (1 + c)) (2 * d / 3)) by apply Rmin_r.
 pose proof (Rmin_l (2 * c / (1 + c)) (2 * d / 3)) as e3. pose proof (Rmin_r (2 * c / (1 + c)) (2 * d / 3)) as e4. clearbody e.
 exists (1 - e). split. lra. intros u u0 ue Lu. destruct (H u u0 ue Lu) as [q [P [a [v [tau [S [E [G R]]]]]]]]. exists q, P, a, v, tau. split; [exact S|]. split; [exact E|]. split; [|exact R].
 intro t. destruct (G t) as [K I]. pose proof (E t) as Et. split.
 - apply Rle_trans with (1 + c); [|lra]. assert (F : e * (1 + c) <= 2 * c). { apply Rle_trans with (2 * c / (1 + c) * (1 + c)). apply Rmult_le_compat_r; lra. right. field. lra. }
   apply (Rmult_le_reg_r (1 + (1 - e))). lra. unfold Rdiv. rewrite Rmult_assoc, Rinv_l by lra. nra.
 - replace (1 - (1 - e)) with e by ring. apply Rle_trans with (3 / d).
   + assert (F : forall i, body i -> 1 / distance q i (nx i) t <= 1 / d). { intros i Hi. unfold Rdiv. rewrite !Rmult_1_l. apply Rinv_le_contravar. exact d0. apply (I i Hi). }
     unfold potential, total. pose proof (F 1%nat ltac:(now left)). pose proof (F 2%nat ltac:(right; now left)). pose proof (F 3%nat ltac:(right; now right)). unfold Rdiv in *. lra.
   + apply (Rmult_le_reg_r (d * e)). now apply Rmult_lt_0_compat. replace (3 / d * (d * e)) with (3 * e) by (field; lra). replace (2 / e * (d * e)) with (2 * d) by (field; lra). lra.
Qed.
Print Assumptions every_family_at_a_safe_distance.
Print Assumptions question_3_of_montgomery.
