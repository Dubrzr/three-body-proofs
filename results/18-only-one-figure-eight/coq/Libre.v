(* Un mouvement de Newton de trois masses egales, sans hypothese d'arret : centre de masse immobile et moment cinetique nul a un instant s. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List. From Coquelicot Require Import Coquelicot.
Require Import Gen1 Gen2 Gen5 Champ Flot Bloc4 Lien2 Lien4 Trois Aire Mono Ricc Croit. Import ListNotations. Open Scope R_scope.
Section N.
Variables (m:mouvement)(A B s:R). Hypotheses (N:newton m A B)(Hs:A<s<B).
Hypotheses (PU:U m 1 s+U m 2 s+U m 3 s = 0)(PV:V m 1 s+V m 2 s+V m 3 s = 0).
Notation y := (Yn m).
Lemma lib_U t : A<t<B -> U m 1 t+U m 2 t+U m 3 t = 0.
Proof. intro Ht. rewrite <- PU. apply (cste (fun t => U m 1 t+U m 2 t+U m 3 t) A B); auto; try lra. intros u Hu. eapply dval. apply dadd. apply dadd. all: try (eapply dU; eauto using c1,c2,c3). unfold acc,attr. rewrite (ec_sym m 2 1),(ec_sym m 3 1),(ec_sym m 3 2). field. repeat split; eapply nzc; eauto using c1,c2,c3. Qed.
Lemma lib_V t : A<t<B -> V m 1 t+V m 2 t+V m 3 t = 0.
Proof. intro Ht. rewrite <- PV. apply (cste (fun t => V m 1 t+V m 2 t+V m 3 t) A B); auto; try lra. intros u Hu. eapply dval. apply dadd. apply dadd. all: try (eapply dV; eauto using c1,c2,c3). unfold acc,attr. rewrite (ec_sym m 2 1),(ec_sym m 3 1),(ec_sym m 3 2). field. repeat split; eapply nzc; eauto using c1,c2,c3. Qed.
Lemma lib_Y t i : A<t<B -> (i<11)%nat -> is_derive (fun t => Yn m t i) t (Gn 1 (Yn m t) i).
Proof. intros Ht Hi. pose proof (lib_U t Ht) as MU. pose proof (lib_V t Ht) as MV. pose proof c1 as C1. pose proof c2 as C2. pose proof c3 as C3. assert (E1: U m 1 t = -(U m 2 t+U m 3 t)) by lra. assert (E2: V m 1 t = -(V m 2 t+V m 3 t)) by lra.
 assert (n23: ecart m 2 3 t<>0) by (eapply nzc; eauto). assert (n13: ecart m 1 3 t<>0) by (eapply nzc; eauto). assert (n12: ecart m 1 2 t<>0) by (eapply nzc; eauto).
 cas i 11%nat; try lia; cbn [Yn Gn Nat.add].
 - eapply dval. apply dsub; eapply dX; eauto. ring. - eapply dval. apply dsub; eapply dY; eauto. ring. - eapply dval. apply dsub; eapply dX; eauto. rewrite E1. ring. - eapply dval. apply dsub; eapply dY; eauto. rewrite E2. ring.
 - eapply dval. eapply dU; eauto. unfold acc,attr. rewrite (ec_sym m 2 1). field. auto. - eapply dval. eapply dV; eauto. unfold acc,attr. rewrite (ec_sym m 2 1). field. auto.
 - eapply dval. eapply dU; eauto. unfold acc,attr. rewrite (ec_sym m 3 1),(ec_sym m 3 2). field. auto. - eapply dval. eapply dV; eauto. unfold acc,attr. rewrite (ec_sym m 3 1),(ec_sym m 3 2). field. auto.
 - eapply dval. apply dinv; [eapply dec; eauto|auto]. field. auto. - eapply dval. apply dinv; [eapply dec; eauto|auto]. rewrite E1,E2. field. auto. - eapply dval. apply dinv; [eapply dec; eauto|auto]. rewrite E1,E2. field. auto. Qed.
End N.
