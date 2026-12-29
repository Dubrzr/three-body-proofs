(* Ce que l'on sait en entrant dans le bloc : les trois lettres une fois chacune (TUBE3), ou la conclusion NC entiere (TUBE5). *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool Arith. From Bignums Require Import BigN BigZ. From Coquelicot Require Import Coquelicot.
Require Import Num Gen1 Gen2 Gen5 Prog Champ Poly Pas Flot Ech Red Zeros Loc Locok1 Bloc1 Bloc4 Bloc7 Evt Trans Exist Tub Tubok Feuok Case Regles Blocg. Require Ham. Import ListNotations. Open Scope R_scope.
Definition TUBE3 := forall N1, InN N1 -> forall j, (j<3)%nat -> Rabs (yy N1 j) = s16 nRho -> Ev T3 N1 (fun _ => 0%nat).
Definition TUBE5 := forall N1, InN N1 -> forall j, (j<3)%nat -> Rabs (yy N1 j) = s16 nRho -> NCn N1 (fun _ => 0%nat).
(* sortie du bloc, ou collision triple *)
Lemma sortie y N : InB y -> (N 0%nat+N 1%nat+N 2%nat<=4)%nat -> (exists f A B s j, depuis y f A B /\ 0<=s<B /\ cnt f s N N /\ InB (f s) /\ (j<3)%nat /\ Rabs (yy (Nm (f s)) j) = s16 nRho) \/ Inf_ y N.
Proof. intros I HN. destruct (bloc_fin y I) as [[f [A [B [s [j [D [Hs [HI [Hj Ej]]]]]]]]]|R].
 - left. exists f,A,B,s,j. pose proof (HI s ltac:(lra)) as Is. split; auto. split; auto. split. apply bloc_cnt; auto. lra. split; auto.
 - right. intros T HT'. destruct (R T HT') as [f [A [B [D [HB HI]]]]]. exists f,A,B,N. split; auto. split; auto. split. apply bloc_cnt; auto. lra. exact HN. Qed.
Lemma concl3 dec y N : TUBE3 -> InB y -> (N 0%nat+N 1%nat+N 2%nat<=4)%nat -> dec (N 0%nat+1)%nat (N 1%nat+1)%nat (N 2%nat+1)%nat = true -> Ev dec y N \/ Inf_ y N.
Proof. intros HT I HN Hd. destruct (sortie y N I HN) as [[f [A [B [s [j [D [Hs [C [Is [Hj Ej]]]]]]]]]]|R]; [left|now right].
 destruct Is as [M [In _]]. pose proof (HT _ In j Hj Ej) as E1. unfold Nm in E1. apply Ev_Sl in E1; [|now apply Rinv_0_lt_compat]. apply (Ev_flot dec y f A B s N N); auto.
 destruct E1 as [g [A' [B' [T [N' [D' [HT' [C' R]]]]]]]]. exists g,A',B',T,(fun q => (N q+N' q)%nat). split; auto. split; auto. split. intros q Hq. destruct (C' q Hq) as [k [Z K]]. exists k. split; [exact Z|cbv beta in K; lia].
 unfold T3 in R. rewrite !andb_true_iff,!Nat.eqb_eq in R. destruct R as [[R0 R1] R2]. now rewrite R0,R1,R2. Qed.
Lemma concl5 y : TUBE5 -> InB y -> NCn y (fun _ => 0%nat).
Proof. intros HT I. destruct (sortie y (fun _ => 0%nat) I ltac:(cbn; lia)) as [[f [A [B [s [j [D [Hs [C [Is [Hj Ej]]]]]]]]]]|R]; [|now left].
 destruct Is as [M [In _]]. pose proof (HT _ In j Hj Ej) as E1. unfold Nm in E1. apply NCn_Sl in E1; [|now apply Rinv_0_lt_compat]. exact (NCn_flot y f A B s _ _ D Hs C E1). Qed.
