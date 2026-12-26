(* Deux douziemes de huit dont les departs sont dans la petite boite ont les memes parametres et la meme duree. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool. From Bignums Require Import BigN BigZ. From Coquelicot Require Import Coquelicot.
Require Import Huit5 Huit6 Huit7 Huit8 Num Gen1 Gen2 Gen3 Gen4 Gen5 Prog Champ Poly Poly2 Pas Flot Val Ech Point2 Repere Pasok Pasok3 Coupe Depart ProgH Huit1 Huit2 Huit3 Huit4 Huit10 Huit11 Huit12 Huit13 Huit14 Huit15 Huit16. Require Statement9. Import ListNotations. Open Scope R_scope.
Definition dans_boite (k:boi) (p la:R) := exists u v, Rabs u<=1 /\ Rabs v<=1 /\ p = pk k u /\ la = lk k v.
Definition zA (m:Statement9.motion) := Huit5.zz (Lien4.Yn (fr m)) (rA m) (srA m) (cA m) (sA m) (qA m).
Section Un.
Variables (m:Statement9.motion)(A B T:R). Hypothesis H : Statement9.eight_arc m A B T.
Lemma unites : A/RA m<0 /\ 0<T/RA m /\ T/RA m<B/RA m.
Proof. pose proof (RR0 m A B T H) as R0. destruct (aT m A B T H) as [a0 [t0 tb]]. split; [|split]. unfold Rdiv; replace 0 with (0*/RA m) by ring; apply Rmult_lt_compat_r; [now apply Rinv_0_lt_compat|exact a0]. now apply Rdiv_lt_0_compat. unfold Rdiv; apply Rmult_lt_compat_r; [now apply Rinv_0_lt_compat|exact tb]. Qed.
Lemma zA_sol : solF (zA m) (A/RA m) (B/RA m). Proof. apply solh_F. exact (ar_sol m A B T H). Qed.
Lemma zA_0 : eg12 (zA m 0) (depv (pA m) (qA m*qA m)). Proof. intros i Hi. exact (ar_z0 m A B T H i Hi). Qed.
Lemma zero_boite k M : matrice k = Some (true,M) -> dans_boite k (pA m) (qA m*qA m) ->
 exists u, cube u /\ pA m = pk k (u 0%nat) /\ qA m*qA m = lk k (u 1%nat) /\ T/RA m = dur (bpas k)+hc (bfin k)*sB k (u 2%nat) /\ (forall i, (i<3)%nat -> GB k u i = 0).
Proof. intros HM [u0 [v0 [bu [bv [Ep El]]]]]. destruct unites as [h1 [h2 h3]]. pose proof zA_0 as E0. rewrite Ep,El in E0.
 destruct (arc_boite (zA m) (A/RA m) (B/RA m) zA_sol (T/RA m) h1 h2 h3 (ar_dpT m A B T H) (ar_neg m A B T H) (ar_sym m A B T H) k M u0 v0 HM bu bv E0) as [u [C [E1 [E2 [E3 E4]]]]]. exists u. rewrite E1,E2. auto. Qed.
End Un.
Theorem meme_depart k C nu de m A B T m' A' B' T' : contracte k C nu de = true -> (0<Num.zz de)%Z -> (Num.zz nu<Num.zz de)%Z -> (0<Num.zz (bdp k))%Z -> (0<Num.zz (bdl k))%Z -> Statement9.eight_arc m A B T -> Statement9.eight_arc m' A' B' T' ->
 dans_boite k (pA m) (qA m*qA m) -> dans_boite k (pA m') (qA m'*qA m') -> pA m = pA m' /\ qA m*qA m = qA m'*qA m' /\ T/RA m = T'/RA m'.
Proof. intros K d0 nd p0 l0 H H' D D'. destruct (ctr_M k C nu de K) as [M [HM _]]. destruct (zero_boite m A B T H k M HM D) as [u [Cu [E1 [E2 [E3 E4]]]]]. destruct (zero_boite m' A' B' T' H' k M HM D') as [u' [Cu' [E1' [E2' [E3' E4']]]]].
 assert (Lp: forall j, (j<3)%nat -> 0<lar k j). { intros j Hj. pose proof u1p as Up. destruct (ctr_b k C nu de K) as [q1 [q2 q3]]. destruct j as [|[|j]]; unfold lar. apply Rdiv_lt_0_compat; auto. now apply IZR_lt. apply Rdiv_lt_0_compat; auto. now apply IZR_lt. apply Rmult_lt_0_compat; auto. unfold hc,hh. apply Rdiv_lt_0_compat. now apply IZR_lt. apply IZR_lt. apply Z.pow_pos_nonneg; lia. }
 pose proof (unique_zero k C nu de K d0 u u' nd Lp Cu Cu' E4 E4') as Q. rewrite E1,E1',E2,E2',E3,E3',!Q by lia. auto. Qed.
