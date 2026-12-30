(* Toute la chaine : une chute renversee, le chemin, les tours, le chemin, une chute. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool Sorted FunctionalExtensionality. From Coquelicot Require Import Coquelicot.
Require Import Suite Flot Arc Bouts Sym Code6 Depart6 Vol6 Appli6 Norm6 Forme6 Unic6 Vols6 Glob6 Point6 Real9 Miroir10 Boucle10.
Require Import DepE ArrE TrajE NormE Suivi Queue ChaineG Crunch.
Import ListNotations. Open Scope R_scope.
Definition dl_ := Li 0 (fun z => z) (fun z => z) (fun _ _ _ _ => 0) (fun _ => 0).
Lemma sv_chem tm H : forall c c' (z:nat->v4) (s:nat->R), chem tm c H c' -> (forall l, (l<length H)%nat -> bx (z l) /\ bx (z (S l)) /\ Rabs (s l)<=1 /\ forall i, lN (nth l H dl_) (z l) (z (S l)) (s l) i = own (z l) (z (S l)) (s l) i) ->
 sv tm (c (z O)) (map lk H) (c' (z (length H))).
Proof. induction H as [|a H IH]; intros c c' z s C K; cbn [chem map length] in *. subst c'. constructor. destruct C as [B [<- C]]. destruct (K 0%nat ltac:(lia)) as [k1 [k2 [k3 k4]]]. cbn [nth] in k4.
 eapply svS. destruct B as [_ F]. apply (F (z 0%nat) (z 1%nat) (s 0%nat)); auto. apply (IH (ld a) c' (fun l => z (S l)) (fun l => s (S l)) C). intros l Hl. exact (K (S l) ltac:(lia)). Qed.
Section Tout.
Variables (tm:R)(cA:v4->v4)(H:list lien)(NA:v4->v4->R->i5->R)(TA:R->R)(cE:nat->v4->v4)(NN:nat->v4->v4->R->i5->R)(TT:nat->R->R)(B TM K0:R)(k1:nat).
Hypotheses (CH:chem tm (rC cA) H cA)(HA:maA cE cA NA TA)(B0:0<=B)(TM0:0<=TM)(K00:0<=K0)(HE:forall k, maE cE NN TT B TM K0 k1 k).
Notation L := (length H). Notation LZ := (Z.of_nat L).
Definition demi (j:nat) := match j with O => NA | S k => NN k end.
Definition NZ (l:Z) : v4->v4->R->i5->R := if (l<?0)%Z then rN (demi (Z.to_nat (-l-1))) else if (l<?LZ)%Z then lN (nth (Z.to_nat l) H dl_) else demi (Z.to_nat (l-LZ)).
Lemma demi_c j : contr (demi j). Proof. destruct j. apply HA. apply (HE j). Qed.
Lemma chem_c : forall K c c', chem tm c K c' -> forall l, (l<length K)%nat -> contr (lN (nth l K dl_)).
Proof. induction K as [|a K IH]; intros c c' C l Hl; simpl in Hl. lia. destruct C as [Ba [_ C]]. destruct l as [|l]. apply Ba. cbn [nth]. apply (IH _ _ C). lia. Qed.
Lemma NZ_c l : contr (NZ l).
Proof. unfold NZ. destruct (l<?0)%Z eqn:E1. apply contr_rN,demi_c. destruct (l<?LZ)%Z eqn:E2. apply (chem_c _ _ _ CH). apply Z.ltb_lt in E2. apply Z.ltb_ge in E1. lia. apply demi_c. Qed.
Theorem tout : exists Q T Ls, 0<T /\ sol 1 Q 0 T /\ (forall t, 0<t<T -> mom (Q t) = 0 /\ ene (Q t) = -1) /\ listeO Q T Ls /\ map snd Ls = 3%nat::lets (1,2,3)%nat (map lk H) /\ chuteG Q /\ chuteD Q T.
Proof. destruct (chaineG Z (fun l => l+1)%Z (fun l => l-1)%Z ltac:(intro; cbv beta; lia) NZ NZ_c) as [z [s [Bz Bs F]]].
 assert (R1: forall k, NZ (LZ+Z.of_nat k)%Z = demi k). { intro k. unfold NZ. rewrite (proj2 (Z.ltb_ge _ _)),(proj2 (Z.ltb_ge _ _)) by lia. f_equal. lia. }
 assert (R2: forall k, NZ (-1-Z.of_nat k)%Z = rN (demi k)). { intro k. unfold NZ. rewrite (proj2 (Z.ltb_lt _ _)) by lia. do 2 f_equal. lia. }
 (* la chute de droite *)
 pose proof (queue cE NN TT B TM K0 k1 B0 TM0 K00 HE cA NA TA HA (z LZ) (s LZ) (fun k => z (LZ+1+Z.of_nat k)%Z) (fun k => s (LZ+1+Z.of_nat k)%Z) (Bz _) (Bs _) (fun k => Bz _) (fun k => Bs _)) as QR.
 assert (HR: exists G Ti dl, tombe (cA (z LZ)) G Ti dl).
 { apply QR. - intro i. pose proof (F LZ i) as f. replace (NZ LZ) with NA in f by (pose proof (R1 0%nat) as r; rewrite Z.add_0_r in r; symmetry; exact r). cbv beta. rewrite Z.add_0_r. exact f.
   - intros k i. pose proof (F (LZ+1+Z.of_nat k)%Z i) as f. replace (NZ (LZ+1+Z.of_nat k)%Z) with (NN k) in f by (symmetry; replace (LZ+1+Z.of_nat k)%Z with (LZ+Z.of_nat (S k))%Z by lia; exact (R1 (S k))). cbv beta in f. cbv beta. replace (LZ+1+Z.of_nat (S k))%Z with (LZ+1+Z.of_nat k+1)%Z by lia. exact f. }
 (* la chute de gauche, lue a l'envers *)
 pose proof (queue cE NN TT B TM K0 k1 B0 TM0 K00 HE cA NA TA HA (sw (z 0%Z)) (s (-1)%Z) (fun k => sw (z (-1-Z.of_nat k)%Z)) (fun k => s (-2-Z.of_nat k)%Z) (sw_bx _ (Bz _)) (Bs _) (fun k => sw_bx _ (Bz _)) (fun k => Bs _)) as QL.
 assert (HL: exists G Ti dl, tombe (cA (sw (z 0%Z))) G Ti dl).
 { apply QL. - apply (rN_eq NA (z (-1)%Z) (z 0%Z) (s (-1)%Z)). intro i. pose proof (F (-1)%Z i) as f. pose proof (R2 0%nat) as r. change (-1-Z.of_nat 0)%Z with (-1)%Z in r. rewrite r in f. exact f.
   - intro k. cbv beta. replace (-1-Z.of_nat (S k))%Z with (-2-Z.of_nat k)%Z by lia. apply (rN_eq (NN k) (z (-2-Z.of_nat k)%Z) (z (-1-Z.of_nat k)%Z) (s (-2-Z.of_nat k)%Z)). intro i. pose proof (F (-2-Z.of_nat k)%Z i) as f. cbv beta in f. replace (-2-Z.of_nat k+1)%Z with (-1-Z.of_nat k)%Z in f by lia.
     pose proof (R2 (S k)) as r. replace (-1-Z.of_nat (S k))%Z with (-2-Z.of_nat k)%Z in r by lia. rewrite r in f. exact f. }
 assert (SA: forall x x' t, bx x -> bx x' -> Rabs t<=1 -> (forall i, NA x x' t i = own x x' t i) -> sain (cA x)) by (intros x x' t h1 h2 h3 h4; apply (proj2 HA x x' t h1 h2 h3 h4)).
 assert (S1: sain (cA (z LZ))). { apply (SA (z LZ) (z (LZ+1)%Z) (s LZ)); auto. intro i. pose proof (F LZ i) as f. replace (NZ LZ) with NA in f by (pose proof (R1 0%nat) as r; rewrite Z.add_0_r in r; symmetry; exact r). exact f. }
 assert (S0: sain (cA (sw (z 0%Z)))). { apply (SA (sw (z 0%Z)) (sw (z (-1)%Z)) (s (-1)%Z)); auto using sw_bx. apply (rN_eq NA (z (-1)%Z) (z 0%Z) (s (-1)%Z)). intro i. pose proof (F (-1)%Z i) as f. pose proof (R2 0%nat) as r. change (-1-Z.of_nat 0)%Z with (-1)%Z in r. rewrite r in f. exact f. }
 pose proof (sv_chem tm H (rC cA) cA (fun l => z (Z.of_nat l)) (fun l => s (Z.of_nat l)) CH) as SV. cbv beta in SV. change (rC cA (z (Z.of_nat 0))) with (RR (cA (sw (z 0%Z)))) in SV.
 apply (deux_bouts tm (cA (sw (z 0%Z))) (map lk H) (cA (z LZ))); auto. apply SV. intros l Hl. split; auto. split; auto. split; auto. intro i. pose proof (F (Z.of_nat l) i) as f. cbv beta in f. replace (Z.of_nat l+1)%Z with (Z.of_nat (S l)) in f by lia.
 unfold NZ in f. rewrite (proj2 (Z.ltb_ge _ _)),(proj2 (Z.ltb_lt _ _)),Nat2Z.id in f by lia. exact f. Qed.
End Tout.
