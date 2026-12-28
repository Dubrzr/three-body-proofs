(* Resultat XXXV. Dans une suite infinie faite des mots W_ 1, W_ 2, W_ 3 mis bout a bout, aucun intervalle entre deux lettres n'est un centre de symetrie. *)
From Coq Require Import Reals ZArith Lia List Bool Arith. Require Import Infini10 Figures10 Blocs38.
Import ListNotations.
(* a et b, lus chacun a partir du centre, different quelque part *)
Fixpoint dif (a b:list nat) : bool := match a,b with x::a',y::b' => if Nat.eqb x y then dif a' b' else true | _,_ => false end.
Lemma dif_ok a : forall b, dif a b = true -> exists j, (j<length a)%nat /\ (j<length b)%nat /\ nth j a 0%nat<>nth j b 0%nat.
Proof. induction a as [|x a IH]; intros [|y b] H; cbn [dif] in H; try discriminate. destruct (Nat.eqb_spec x y) as [E|E]. destruct (IH b H) as [j [h1 [h2 h3]]]. exists (S j). simpl. repeat split; [lia|lia|exact h3]. exists 0%nat. simpl. repeat split; [lia|lia|exact E]. Qed.
(* tous les centres situes apres l'une des n premieres lettres de r, acc etant ce qui precede, lu a l'envers *)
Fixpoint scan (n:nat) (acc r:list nat) : bool := match n with O => true | S n => match r with x::r' => dif (x::acc) r' && scan n (x::acc) r' | [] => false end end.
Section E.
Variable e:Z->nat.
Definition devant (s:Z) (r:list nat) := forall q, (q<length r)%nat -> nth q r 0%nat = e (s+Z.of_nat q)%Z.
Definition derriere (s:Z) (a:list nat) := forall q, (q<length a)%nat -> nth q a 0%nat = e (s-1-Z.of_nat q)%Z.
Lemma scan_ok n : forall acc r s, scan n acc r = true -> devant s r -> derriere s acc -> forall p, (p<n)%nat -> ~(forall j:nat, e (s+Z.of_nat p+1+Z.of_nat j)%Z = e (s+Z.of_nat p-Z.of_nat j)%Z).
Proof. induction n as [|n IH]; intros acc r s H D B p Hp Sy. lia. destruct r as [|x r']; cbn [scan] in H. discriminate. rewrite andb_true_iff in H. destruct H as [H1 H2].
 assert (X: x = e s) by (pose proof (D 0%nat ltac:(simpl; lia)) as q; simpl in q; rewrite q; f_equal; lia).
 assert (D': devant (s+1) r') by (intros q Hq; pose proof (D (S q) ltac:(simpl; lia)) as k; cbn [nth] in k; rewrite k; f_equal; lia).
 assert (B': derriere (s+1) (x::acc)). { intros [|q] Hq. simpl. rewrite X. f_equal. lia. cbn [nth]. rewrite B by (simpl in Hq; lia). f_equal. lia. }
 destruct p as [|p].
 - destruct (dif_ok _ _ H1) as [j [j1 [j2 N]]]. apply N. rewrite (B' j j1),(D' j j2). specialize (Sy j). replace (s+Z.of_nat 0+1+Z.of_nat j)%Z with (s+1+Z.of_nat j)%Z in Sy by lia. replace (s+Z.of_nat 0-Z.of_nat j)%Z with (s+1-1-Z.of_nat j)%Z in Sy by lia. now symmetry.
 - apply (IH (x::acc) r' (s+1)%Z H2 D' B' p ltac:(lia)). intro j. specialize (Sy j). replace (s+1+Z.of_nat p+1+Z.of_nat j)%Z with (s+Z.of_nat (S p)+1+Z.of_nat j)%Z by lia. replace (s+1+Z.of_nat p-Z.of_nat j)%Z with (s+Z.of_nat (S p)-Z.of_nat j)%Z by lia. exact Sy. Qed.
End E.
Definition trois := [1;2;3]%nat.
Definition controle : bool := forallb (fun b => forallb (fun a => forallb (fun c => scan (length (W_ a)) (List.rev (W_ b)) (W_ a++W_ c)) trois) trois) trois.
Lemma controle_ok : controle = true. Proof. vm_compute. reflexivity. Qed.
Lemma dans3 a : lettre a -> In a trois. Proof. intros [->|[->| ->]]; simpl; auto. Qed.
Theorem pas_de_centre (e:Z->nat) (k:Z->Z) (u:Z->nat) : (forall i, lettre (u i)) -> (forall i, k (i+1) = k i+Z.of_nat (length (W_ (u i))))%Z ->
 (forall i, tranche e (k i) (length (W_ (u i))) = W_ (u i)) -> forall i p, (p<length (W_ (u i)))%nat -> ~(forall j:nat, e (k i+Z.of_nat p+1+Z.of_nat j)%Z = e (k i+Z.of_nat p-Z.of_nat j)%Z).
Proof. intros Hu Hk Ht i p Hp. pose proof controle_ok as C. unfold controle in C. rewrite forallb_forall in C. specialize (C (u (i-1)%Z) (dans3 _ (Hu _))). rewrite forallb_forall in C. specialize (C (u i) (dans3 _ (Hu _))). rewrite forallb_forall in C. specialize (C (u (i+1)%Z) (dans3 _ (Hu _))).
 assert (L: forall i q, (q<length (W_ (u i)))%nat -> nth q (W_ (u i)) 0%nat = e (k i+Z.of_nat q)%Z). { intros i0 q Hq. rewrite <- (Ht i0) at 1. unfold tranche. rewrite (nth_indep _ 0%nat ((fun j => e (k i0+Z.of_nat j)%Z) 0%nat)) by (rewrite map_length,seq_length; exact Hq). rewrite (map_nth (fun j => e (k i0+Z.of_nat j)%Z)),seq_nth by exact Hq. reflexivity. }
 apply (scan_ok e _ _ _ (k i) C); auto.
 - intros q Hq. rewrite app_length in Hq. destruct (Nat.lt_ge_cases q (length (W_ (u i)))) as [H|H]. rewrite app_nth1 by exact H. now apply L. rewrite app_nth2 by exact H. rewrite L by lia. f_equal. rewrite Hk. lia.
 - intros q Hq. rewrite rev_length in Hq. rewrite rev_nth by exact Hq. rewrite L by lia. f_equal. pose proof (Hk (i-1)%Z) as K. replace (i-1+1)%Z with i in K by lia. rewrite K. lia. Qed.
