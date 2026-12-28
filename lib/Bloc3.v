(* Le bloc : conclusion. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool. From Bignums Require Import BigN BigZ. From Coquelicot Require Import Coquelicot.
Require Import Num Gen1 Gen2 Gen3 Gen4 Gen5 Prog Champ Poly Poly2 Pas Flot Compte Repere Pasok Depart Loc Locok1 Locok2 Locok3 Bloc1 Bloc2. Require Ham. Import ListNotations. Open Scope R_scope.
Lemma decoupe l : (l<3)%nat -> cal1 l = true /\ forall s, cal2 l s = true.
Proof. intro H. assert (E: okl l = true) by (cas l 3%nat; try lia; [exact ok0|exact ok1|exact ok2]). unfold okl in E. apply andb_prop in E. destruct E as [E1 E2]. apply andb_prop in E2. destruct E2 as [E2 E3]. split; [exact E1|intros [|]; assumption]. Qed.
Definition Con1 (x:vec) := Rabs (dz3 x+rq qLa*zr3 x)<rq qLa*s16 nZs /\ Rabs (dzd x+rq qLa*zrd x)<rq qLa*s16 nZd /\ mA x<0 /\ Rabs (bb x-rq qBe)<1/10.
Lemma gf1 l t c al be z : (l<3)%nat -> los c = l -> inb c al be z -> pavf (essf1 D5 kb5) t c = true -> forall x, InN x -> (forall j, (j<3)%nat -> yy x j = yv l al be j) -> zc x 2 = z -> Con1 x.
Proof. intros Hl L IB E. apply (pavf_ok (essf1 D5 kb5) (fun al be z => forall x, InN x -> (forall j, (j<3)%nat -> yy x j = yv l al be j) -> zc x 2 = z -> Con1 x) l) with (t := t) (c := c); auto. intros c' al' be' z' L' IB' E' x I Hy Ez. exact (f1_ok D5 kb5 l c' al' be' z' L' IB' E' Hl x I Hy Ez). Qed.
Lemma gf2 l s t c al be z : (l<3)%nat -> los c = l -> inb c al be z -> pavf (fun c => essf2 D5 kb5 c s) t c = true -> forall x, InN x -> (forall j, (j<3)%nat -> yy x j = yv l al be j) -> zc x 2 = s16 (if s then nZm else (-nZm)%Z) -> z = zc x 2 -> s16 nZs<Rabs (zr3 x).
Proof. intros Hl L IB E. apply (pavf_ok (fun c => essf2 D5 kb5 c s) (fun al be z => forall x, InN x -> (forall j, (j<3)%nat -> yy x j = yv l al be j) -> zc x 2 = s16 (if s then nZm else (-nZm)%Z) -> z = zc x 2 -> s16 nZs<Rabs (zr3 x)) l) with (t := t) (c := c); auto. intros c' al' be' z' L' IB' E' x I Hy Ez Eq. exact (f2_ok D5 kb5 l s c' al' be' z' L' IB' E' Hl x I Hy Ez Eq). Qed.
Local Opaque essf1 essf2 pavf.
Theorem faces x : InN x -> Rabs (zr3 x)<=s16 nZs -> Con1 x /\ Rabs (zc x 2)<s16 nZm.
Proof. intros I Hz. destruct (losange x I) as [l [al [be [Hl [A [B Hy]]]]]]. destruct (decoupe l Hl) as [T1 T2].
 assert (Ia: 0<=al*65536<=IZR nRho /\ 0<=be*65536<=IZR nRho) by (unfold s16 in *; lra). pose proof (s16b _ _ (N_z x I)) as Iz. destruct Ia as [Ia Ib].
 assert (IB: inb (cT l) al be (zc x 2)). { split; [|split]; cbn [cT a0 a1 e0 e1 g0 g1]; [exact Ia|exact Ib|exact Iz]. }
 split. exact (gf1 l (fT l) (cT l) al be (zc x 2) Hl eq_refl IB T1 x I Hy eq_refl). destruct (Rle_lt_or_eq_dec _ _ (N_z x I)) as [|E]; auto. exfalso.
 assert (S: exists s:bool, zc x 2 = s16 (if s then nZm else (-nZm)%Z)). { unfold s16 in *. unfold Rabs in E. destruct (Rcase_abs (zc x 2)); [exists false|exists true]; cbv iota; rewrite ?opp_IZR; lra. }
 destruct S as [s S]. assert (IB2: inb (cP l s) al be (zc x 2)). { split; [|split]; cbn [cP a0 a1 e0 e1 g0 g1]; [exact Ia|exact Ib|]. rewrite S. unfold s16,cP. cbv zeta. cbn [g0 g1]. split; lra. }
 pose proof (gf2 l s (fP l s) (cP l s) al be (zc x 2) Hl eq_refl IB2 (T2 s) x I Hy S eq_refl) as K. lra. Qed.
