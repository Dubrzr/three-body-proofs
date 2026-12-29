(* « Premiere entree, premiere sortie » : les regles d'arret du calcul, et la conclusion NC sur un etat de depart. Lettres 0,1,2. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool Arith. From Coquelicot Require Import Coquelicot.
Require Import Gen1 Gen2 Gen5 Prog Champ Flot Ech Red Zeros Bloc1 Bloc7 Evt Trans Dom. Require Ham. Import ListNotations. Open Scope R_scope.
(* A1 r : r passe la premiere ; A2 r : r est passee deux fois, les autres au plus une ; B1 r : les deux autres sont passees une fois, pas r ; B2 r : r une fois, les autres deux ; C0 r : trois passages sans r *)
Definition A1 (r a b c:nat) := match r with O => Nat.eqb a 1 && Nat.eqb b 0 && Nat.eqb c 0 | S O => Nat.eqb a 0 && Nat.eqb b 1 && Nat.eqb c 0 | _ => Nat.eqb a 0 && Nat.eqb b 0 && Nat.eqb c 1 end.
Definition A2 (r a b c:nat) := match r with O => Nat.eqb a 2 && Nat.leb b 1 && Nat.leb c 1 | S O => Nat.leb a 1 && Nat.eqb b 2 && Nat.leb c 1 | _ => Nat.leb a 1 && Nat.leb b 1 && Nat.eqb c 2 end.
Definition B1 (r a b c:nat) := match r with O => Nat.eqb a 0 && Nat.eqb b 1 && Nat.eqb c 1 | S O => Nat.eqb a 1 && Nat.eqb b 0 && Nat.eqb c 1 | _ => Nat.eqb a 1 && Nat.eqb b 1 && Nat.eqb c 0 end.
Definition B2 (r a b c:nat) := match r with O => Nat.eqb a 1 && Nat.eqb b 2 && Nat.eqb c 2 | S O => Nat.eqb a 2 && Nat.eqb b 1 && Nat.eqb c 2 | _ => Nat.eqb a 2 && Nat.eqb b 2 && Nat.eqb c 1 end.
Definition C0 (r a b c:nat) := match r with O => Nat.eqb a 0 && Nat.leb 3 (b+c) | S O => Nat.eqb b 0 && Nat.leb 3 (a+c) | _ => Nat.eqb c 0 && Nat.leb 3 (a+b) end.
Definition T3 (a b c:nat) := Nat.eqb a 1 && Nat.eqb b 1 && Nat.eqb c 1.
Definition NCn (x:vec) (N:nat->nat) := Inf_ x N \/ exists r, (r<3)%nat /\ ((Ev (A1 r) x N /\ Ev (A2 r) x N) \/ (Ev (B1 r) x N /\ Ev (B2 r) x N) \/ Ev (C0 r) x N).
Ltac par_ev H t := destruct H as [H|[r [Hr [[H1 H2]|[[H1 H2]|H]]]]]; [left|right; exists r; split; [exact Hr|left]|right; exists r; split; [exact Hr|right; left]|right; exists r; split; [exact Hr|right; right]]; try split; t.
Lemma NCn_eq x y N : eq9 x y -> NCn x N -> NCn y N.
Proof. intros E H. par_ev H ltac:(first [eapply Inf_eq; [exact E|assumption]|eapply Ev_eq; [exact E|assumption]]). Qed.
Lemma NCn_Sl l x N : 0<l -> NCn (Sl l x) N -> NCn x N.
Proof. intros L H. par_ev H ltac:(first [eapply Inf_Sl; [exact L|assumption]|eapply Ev_Sl; [exact L|assumption]]). Qed.
Lemma NCn_flot x f A B t N N1 : depuis x f A B -> 0<=t<B -> cnt f t N N1 -> NCn (f t) N1 -> NCn x N.
Proof. intros D Ht C H. par_ev H ltac:(first [eapply Inf_flot; eassumption|eapply Ev_flot; eassumption]). Qed.
Lemma NCn_Fl x N : x 6%nat = 1 -> x 7%nat = 1 -> NCn (Fl x) N -> NCn x N.
Proof. intros X6 X7 H. par_ev H ltac:(first [apply Inf_Fl; assumption|apply Ev_Fl; assumption]). Qed.
Lemma Ev_ext dec x N M : (forall q, (q<3)%nat -> N q = M q) -> Ev dec x N -> Ev dec x M.
Proof. intros E [f [A [B [T [N' [D [HT [C R]]]]]]]]. exists f,A,B,T,N'. split; auto. split; auto. split; auto. eapply cnt_extN; eassumption. Qed.
Lemma Inf_ext x N M : (forall q, (q<3)%nat -> N q = M q) -> Inf_ x N -> Inf_ x M.
Proof. intros E H T HT. destruct (H T HT) as [f [A [B [N' [D [HB [C R]]]]]]]. exists f,A,B,N'. split; auto. split; auto. split; auto. eapply cnt_extN; eassumption. Qed.
Lemma NCn_ext x N M : (forall q, (q<3)%nat -> N q = M q) -> NCn x N -> NCn x M.
Proof. intros E H. par_ev H ltac:(first [eapply Inf_ext; eassumption|eapply Ev_ext; eassumption]). Qed.
Ltac bools := unfold A1,A2,B1,B2,C0; rewrite ?andb_true_iff,?Nat.eqb_eq,?Nat.leb_le; lia.
Lemma NC_Sw x : x 6%nat = 1 -> x 7%nat = 1 -> NCn x (fun _ => 0%nat) -> NCn (Sw x) (fun _ => 0%nat).
Proof. intros X6 X7 H. assert (T: forall dec dec', (forall a b c, dec a b c = true -> dec' b a c = true) -> Ev dec x (fun _ => 0%nat) -> Ev dec' (Sw x) (fun _ => 0%nat)) by (intros dec dec' Hd K; exact (Ev_Sw dec dec' x _ X6 X7 Hd K)).
 destruct H as [H|[r [Hr H]]]. left. assert (Q1: forall i, (i<9)%nat -> (pw i<9)%nat) by (intros i Hi; cas i 9%nat; try lia; cbn [pw]; lia). assert (Q2: forall q, (q<3)%nat -> 1<>0 /\ pw (2*q)%nat = (2*sw q)%nat /\ (sw q<3)%nat) by (intros q Hq; split; [lra|]; cas q 3%nat; try lia; cbn [pw sw Nat.mul Nat.add]; lia). apply (Inf_ph (fun _ => 1) pw 1 sw 1 1 ltac:(lra) Q1 FSw Q2 x (fun _ => 0%nat)); auto. intro M. cbn [sw]. lia.
 right. exists (sw r). split. cas r 3%nat; try lia; cbn [sw]; lia. destruct H as [[H1 H2]|[[H1 H2]|H]]; [left; split; [eapply T; [|exact H1]|eapply T; [|exact H2]]|right; left; split; [eapply T; [|exact H1]|eapply T; [|exact H2]]|right; right; eapply T; [|exact H]]; intros a b c; cas r 3%nat; try lia; cbn [sw]; bools. Qed.
Lemma NC_Sv x : x 6%nat = 1 -> x 7%nat = 1 -> NCn x (fun _ => 0%nat) -> NCn (ph (fun _ => 1) pv x) (fun _ => 0%nat).
Proof. intros X6 X7 H. assert (Q1: forall i, (i<9)%nat -> (pv i<9)%nat) by (intros i Hi; cas i 9%nat; try lia; cbn [pv]; lia). assert (Q2: forall q, (q<3)%nat -> 1<>0 /\ pv (2*q)%nat = (2*sv_ q)%nat /\ (sv_ q<3)%nat) by (intros q Hq; split; [lra|]; cas q 3%nat; try lia; cbn [pv sv_ Nat.mul Nat.add]; lia).
 assert (T: forall dec dec', (forall a b c, dec a b c = true -> dec' a c b = true) -> Ev dec x (fun _ => 0%nat) -> Ev dec' (ph (fun _ => 1) pv x) (fun _ => 0%nat)). { intros dec dec' Hd K. apply (Ev_ph (fun _ => 1) pv 1 sv_ 1 1 ltac:(lra) Q1 FSv Q2 dec dec' x (fun _ => 0%nat)); auto; intros M; cbn [sv_]; apply Hd. }
 destruct H as [H|[r [Hr H]]]. left. apply (Inf_ph (fun _ => 1) pv 1 sv_ 1 1 ltac:(lra) Q1 FSv Q2 x (fun _ => 0%nat)); auto. intro M. cbn [sv_]. lia.
 right. exists (sv_ r). split. cas r 3%nat; try lia; cbn [sv_]; lia. destruct H as [[H1 H2]|[[H1 H2]|H]]; [left; split; [eapply T; [|exact H1]|eapply T; [|exact H2]]|right; left; split; [eapply T; [|exact H1]|eapply T; [|exact H2]]|right; right; eapply T; [|exact H]]; intros a b c; cas r 3%nat; try lia; cbn [sv_]; bools. Qed.
