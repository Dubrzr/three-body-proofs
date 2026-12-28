(* Resultat XXXV. Si les trois corps s'arretent tous a un instant, le mouvement repasse par ses alignements dans l'ordre inverse : la suite des lettres est symetrique autour de cet instant. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool FunctionalExtensionality. From Coquelicot Require Import Coquelicot.
Require Import Mouvement2 Perm2 Final2 Suites2 Enum.
Require Import Suite Flot Arc Bouts Sym Ballet Code6 Depart6 Vol6 Appli6 Norm6 Forme6 Unic6 Vols6 Glob6 Point6 Real9 Repos9 Miroir10 Boucle10 Reseau10.
Import ListNotations. Open Scope R_scope.
Lemma daire_nul y : nul y -> daire y = 0.
Proof. intro H. destruct (H A3) as [a b]. destruct (H A2) as [c d]. unfold daire. rewrite a,b,c,d. ring. Qed.
Section A.
Variables (tm:R)(K:Z->nat)(W:Z->v4)(T:Z->R). Hypothesis t0m : 0<tm. Hypothesis HV : forall l, vol tm (K l) (W l) (W (l+1)%Z) (T l).
Notation Qz := (Q W T). Notation ta := (tz T).
Lemma ta_n l n : ta l<=ta (l+Z.of_nat n)%Z.
Proof. induction n as [|n IH]. replace (l+Z.of_nat 0)%Z with l by lia. lra. replace (l+Z.of_nat (S n))%Z with (l+Z.of_nat n+1)%Z by lia. pose proof (tzi tm K W T HV (l+Z.of_nat n)). lra. Qed.
Lemma ta_le a b : (a<=b)%Z -> ta a<=ta b. Proof. intro H. replace b with (a+Z.of_nat (Z.to_nat (b-a)))%Z by lia. apply ta_n. Qed.
Lemma al_ex s : aire (Qz s) = 0 -> exists l, ta l = s.
Proof. intro H. destruct (decoupe ta tm t0m (tzi tm K W T HV) s) as [l [h1 h2]]. destruct (Req_dec (ta l) s) as [E|N]. now exists l. exfalso. apply (proj1 (proj2 (proj2 (Q_ok tm K W T t0m HV))) l s); auto. lra. Qed.
Lemma al_0 l : aire (Qz (ta l)) = 0. Proof. apply (lettre_ok tm K W T t0m HV l). Qed.
Lemma suivant a s : ta a<s -> aire (Qz s) = 0 -> ta (a+1)%Z<=s.
Proof. intros H Z0. destruct (al_ex s Z0) as [b <-]. destruct (Z_le_dec b a) as [L|L]. pose proof (ta_le b a L). lra. apply ta_le. lia. Qed.
Lemma precedent a s : s<ta a -> aire (Qz s) = 0 -> s<=ta (a-1)%Z.
Proof. intros H Z0. destruct (al_ex s Z0) as [b <-]. destruct (Z_le_dec a b) as [L|L]. pose proof (ta_le a b L). lra. apply ta_le. lia. Qed.
Section R.
Variable t0:R. Hypothesis N0 : nul (Qz t0).
Lemma refl s : Qz (2*t0-s) = trv (Qz s).
Proof. pose proof (sym_arret Qz t0 (proj1 (Q_ok tm K W T t0m HV)) N0 (t0-s)) as H. replace (t0+(t0-s)) with (2*t0-s) in H by ring. replace (t0-(t0-s)) with s in H by ring. exact H. Qed.
Lemma refl_0 s : aire (Qz s) = 0 -> aire (Qz (2*t0-s)) = 0. Proof. intro H. now rewrite refl,aire_trv. Qed.
Lemma pas_l l : ta l<>t0. Proof. intro E. apply (daire_Q tm K W T t0m HV l). rewrite E. now apply daire_nul. Qed.
Theorem symetrie : exists l, ta l<t0<ta (l+1)%Z /\ forall j:nat, tiers3 (Lam K (l+1+Z.of_nat j)%Z) = tiers3 (Lam K (l-Z.of_nat j)%Z).
Proof. destruct (decoupe ta tm t0m (tzi tm K W T HV) t0) as [l [h1 h2]]. pose proof (pas_l l) as Nl. exists l. split. lra.
 assert (P: forall j:nat, ta (l+1+Z.of_nat j)%Z = 2*t0-ta (l-Z.of_nat j)%Z).
 { induction j as [|j IH].
   - replace (l+1+Z.of_nat 0)%Z with (l+1)%Z by lia. replace (l-Z.of_nat 0)%Z with l by lia.
     assert (a: ta (l+1)%Z<=2*t0-ta l). { apply suivant. lra. apply refl_0,al_0. } assert (b: 2*t0-ta (l+1)%Z<=ta (l+1-1)%Z). { apply precedent. lra. apply refl_0,al_0. } replace (l+1-1)%Z with l in b by lia. lra.
   - replace (l+1+Z.of_nat (S j))%Z with (l+1+Z.of_nat j+1)%Z by lia. replace (l-Z.of_nat (S j))%Z with (l-Z.of_nat j-1)%Z by lia. set (u := (l+1+Z.of_nat j)%Z) in *. set (v := (l-Z.of_nat j)%Z) in *.
     pose proof (tzi tm K W T HV u) as q1. pose proof (tzi tm K W T HV (v-1)%Z) as q2. replace (v-1+1)%Z with v in q2 by lia.
     assert (a: ta (u+1)%Z<=2*t0-ta (v-1)%Z). { apply suivant. lra. apply refl_0,al_0. } assert (b: 2*t0-ta (u+1)%Z<=ta (v-1)%Z). { apply precedent. lra. apply refl_0,al_0. } lra. }
 intro j. apply (typ_unique (Qz (ta (l-Z.of_nat j)%Z))). apply (bonQ tm K W T t0m HV). apply typ_trv. rewrite <- refl,<- P. apply (lettre_ok tm K W T t0m HV). apply (lettre_ok tm K W T t0m HV). Qed.
End R.
End A.
