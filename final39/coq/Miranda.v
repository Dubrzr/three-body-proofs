(* Theoreme de Poincare-Miranda, en dimension n quelconque : n fonctions continues sur le cube [0,1]^n, dont la i-eme est negative sur la face x_i = 0
   et positive sur la face x_i = 1, s'annulent ensemble quelque part dans le cube.
   La preuve : on colorie les sommets d'une grille de plus en plus fine avec n+1 couleurs, et on compte modulo 2 (Sperner). Un point de la grille est une liste
   d'entiers, la derniere coordonnee en tete. *)
From Coq Require Import Reals Lra Lia List Bool Arith Classical Permutation FunctionalExtensionality. From Coquelicot Require Import Rcomplements. Import ListNotations. Open Scope R_scope.
Local Open Scope nat_scope.
Fixpoint xs (f:nat->bool) n := match n with O => false | S n => xorb (xs f n) (f n) end.
Lemma xs_ext f g n : (forall i, i<n -> f i = g i) -> xs f n = xs g n.
Proof. induction n as [|n IH]; intro H; cbn [xs]; auto. rewrite IH by (intros; apply H; lia). now rewrite H by lia. Qed.
Lemma xs_x f g n : xs (fun i => xorb (f i) (g i)) n = xorb (xs f n) (xs g n).
Proof. induction n as [|n IH]; cbn [xs]; auto. rewrite IH. destruct (xs f n),(xs g n),(f n),(g n); reflexivity. Qed.
Lemma xs_t f n : xs (fun i => xorb (f i) (f (S i))) n = xorb (f 0) (f n).
Proof. induction n as [|n IH]; cbn [xs]. now destruct (f 0). rewrite IH. destruct (f 0),(f n),(f (S n)); reflexivity. Qed.
Lemma xs_0 f n : (forall i, i<n -> f i = false) -> xs f n = false.
Proof. intro H. rewrite (xs_ext f (fun _ => false) n H). clear H. induction n as [|n IH]; cbn [xs]; auto. now rewrite IH. Qed.
(* le bord d'un simplexe : somme, modulo 2, de f sur les listes privees d'un element *)
Fixpoint d {X:Type} (s:list X) (f:list X->bool) {struct s} : bool := match s with [] => false | y::s => xorb (f s) (d s (fun t => f (y::t))) end.
Lemma d_ext {X} (s:list X) : forall f g, (forall t z, Permutation s (z::t) -> f t = g t) -> d s f = d s g.
Proof. induction s as [|y s IH]; intros f g H; cbn [d]; auto. rewrite (H s y) by apply Permutation_refl. f_equal. apply IH. intros t z P. apply (H (y::t) z). rewrite P. apply perm_swap. Qed.
Lemma d_xor {X} (s:list X) : forall f g, d s (fun t => xorb (f t) (g t)) = xorb (d s f) (d s g).
Proof. induction s as [|y s IH]; intros f g; cbn [d]; auto. rewrite (IH (fun t => f (y::t)) (fun t => g (y::t))). destruct (f s),(g s),(d s (fun t => f (y::t))),(d s (fun t => g (y::t))); reflexivity. Qed.
Lemma d_faux {X} (s:list X) : d s (fun _ => false) = false. Proof. induction s as [|y s IH]; cbn [d]; auto. Qed.
Lemma d_map {X Y} (h:X->Y) (s:list X) : forall f, d (map h s) f = d s (fun t => f (map h t)).
Proof. induction s as [|y s IH]; intro f; cbn [d map]; auto. now rewrite (IH (fun t => f (h y::t))). Qed.
Definition inv {X} (f:list X->bool) := forall t t', Permutation t t' -> f t = f t'.
Lemma d_perm {X} (s s':list X) : Permutation s s' -> forall f, inv f -> d s f = d s' f.
Proof. induction 1 as [|x s s' P IH|x y s|s s' s'' P IH P' IH']; intros f I.
 - reflexivity. - cbn [d]. rewrite (I s s' P). f_equal. apply IH. intros t t' Q. apply I. now constructor.
 - cbn [d]. rewrite (d_ext s (fun t => f (y::x::t)) (fun t => f (x::y::t))) by (intros t z _; apply I; apply perm_swap). destruct (f (x::s)),(f (y::s)),(d s (fun t => f (x::y::t))); reflexivity.
 - rewrite (IH f I). now apply IH'. Qed.
(* le simplexe dont les couleurs sont exactement 0, 1, ..., k *)
Definition plein (k:nat) (l:list nat) : bool := Nat.eqb (length l) (S k) && forallb (fun m => existsb (Nat.eqb m) l) (seq 0 (S k)).
Lemma plein_ k l : plein k l = true <-> length l = S k /\ forall m, m<=k -> In m l.
Proof. unfold plein. rewrite andb_true_iff,Nat.eqb_eq,forallb_forall. split; intros [A B]; split; auto. - intros m Hm. specialize (B m ltac:(apply in_seq; lia)). apply existsb_exists in B as [x [Hx E]]. apply Nat.eqb_eq in E. now subst.
 - intros m Hm. apply in_seq in Hm. apply existsb_exists. exists m. split. apply B. lia. apply Nat.eqb_refl. Qed.
Lemma plein_non k l m : m<=k -> ~In m l -> plein k l = false.
Proof. intros Hm H. apply not_true_iff_false. intro E. apply plein_ in E as [_ E]. now apply H,E. Qed.
Lemma plein_inv k : inv (plein k).
Proof. intros t t' P. apply eq_true_iff_eq. rewrite !plein_. rewrite (Permutation_length P). split; intros [A B]; split; auto; intros m Hm. rewrite <- P. auto. rewrite P. auto. Qed.
Lemma extrait {X} (a:list X) : NoDup a -> forall l, incl a l -> exists b, Permutation l (a++b).
Proof. induction 1 as [|x a Hx N IH]; intros l I. exists l. apply Permutation_refl. destruct (in_split x l) as [l1 [l2 E]]. apply I. now left. subst l. destruct (IH (l1++l2)) as [b P].
 - intros y Hy. assert (H: In y (l1++x::l2)) by (apply I; now right). apply in_app_iff in H as [H|[H|H]]; apply in_app_iff; auto. subst y. now exfalso.
 - exists b. rewrite <- Permutation_middle. cbn [app]. now constructor. Qed.
Theorem sperner k l : length l = S (S k) -> (forall x, In x l -> x<=S k) -> d l (plein k) = plein (S k) l.
Proof. intros L B. destruct (classic (incl (seq 0 (S k)) l)) as [I|I].
 - destruct (extrait (seq 0 (S k)) (seq_NoDup _ _) l I) as [b P]. assert (Lb: length b = 1). { apply Permutation_length in P. rewrite app_length,seq_length,L in P. lia. } destruct b as [|e [|? ?]]; try discriminate. clear Lb.
   assert (P1: Permutation l (e::seq 0 (S k))). { rewrite P. rewrite Permutation_app_comm. reflexivity. } clear P. assert (He: e<=S k). { apply B. rewrite P1. now left. }
   rewrite (d_perm l _ P1 _ (plein_inv k)). rewrite (plein_inv (S k) _ _ P1). cbn [d]. assert (T: plein k (seq 0 (S k)) = true). { apply plein_. rewrite seq_length. split; auto. intros m Hm. apply in_seq. lia. } rewrite T.
   destruct (Nat.eq_dec e (S k)) as [E|E].
   + rewrite (d_ext _ _ (fun _ => false)). rewrite d_faux. symmetry. cbn [xorb]. apply plein_. cbn [length]. rewrite seq_length. split; auto. intros m Hm. destruct (Nat.eq_dec m (S k)) as [->|G]. left. auto. right. apply in_seq. lia.
     intros t z Q. apply (plein_non k _ z). assert (H: In z (seq 0 (S k))) by (rewrite Q; now left). apply in_seq in H. lia. intros [H|H]. subst z. assert (H: In e (seq 0 (S k))) by (rewrite Q; now left). apply in_seq in H. lia. pose proof (seq_NoDup (S k) 0) as N. rewrite Q in N. inversion N. contradiction.
   + assert (He': e<=k) by lia. destruct (in_split e (seq 0 (S k))) as [l1 [l2 S1]]. apply in_seq. lia. assert (P2: Permutation (seq 0 (S k)) (e::(l1++l2))). { rewrite S1. now rewrite <- Permutation_middle. } set (r := l1++l2) in *.
     rewrite (d_perm _ _ P2 (fun t => plein k (e::t))). 2: { intros t t' Q. apply plein_inv. now constructor. } cbn [d]. rewrite <- (plein_inv k _ _ P2),T. pose proof (seq_NoDup (S k) 0) as N. rewrite P2 in N. inversion N as [|? ? N1 N2]. subst.
     rewrite (d_ext r _ (fun _ => false)). rewrite d_faux. symmetry. cbn [xorb]. apply (plein_non (S k) _ (S k)); auto. intros [H|H]. lia. apply in_seq in H. lia.
     intros t z Q. assert (H: In z r) by (rewrite Q; now left). apply (plein_non k _ z). assert (G: In z (seq 0 (S k))) by (rewrite P2; now right). apply in_seq in G. lia. rewrite Q in N2. inversion N2. intros [G|[G|G]]; subst; contradiction.
 - apply not_all_ex_not in I as [m Hm]. apply imply_to_and in Hm as [H1 H2]. apply in_seq in H1. rewrite (plein_non (S k) l m) by (auto; lia). rewrite (d_ext l _ (fun _ => false)). apply d_faux. intros t z P. apply (plein_non k t m). lia. intro H. apply H2. rewrite P. now right. Qed.
(* le prisme : on ajoute une coordonnee, entre j et j+1 *)
Notation pt := (list nat). Notation coch := (list pt->bool).
Fixpoint pr (j:nat) (s:list pt) (f:coch) {struct s} : bool := match s with [] => false | y::s => xorb (f ((j::y)::(S j::y)::map (cons (S j)) s)) (pr j s (fun t => f ((j::y)::t))) end.
Definition autour j (s:list pt) (t:list pt) := forall z, In z t -> exists y, In y s /\ (z = j::y \/ z = S j::y).
Lemma pr_ext j s : forall f g, (forall t, autour j s t -> length t = S (length s) -> f t = g t) -> pr j s f = pr j s g.
Proof. induction s as [|y s IH]; intros f g H; cbn [pr]; auto. f_equal.
 - apply H. intros z [E|[E|E]]. exists y. split. now left. now left. exists y. split. now left. now right. apply in_map_iff in E as [u [E1 E2]]. exists u. split. now right. now right. cbn [length]. now rewrite map_length.
 - apply IH. intros t A L. apply H. intros z [E|E]. exists y. split. now left. now left. destruct (A z E) as [u [E1 E2]]. exists u. split. now right. auto. cbn [length]. now rewrite L. Qed.
Lemma pr_faux j s : pr j s (fun _ => false) = false. Proof. induction s as [|y s IH]; cbn [pr]; auto. Qed.
Lemma pr_xor j s : forall f g, pr j s (fun t => xorb (f t) (g t)) = xorb (pr j s f) (pr j s g).
Proof. induction s as [|y s IH]; intros f g; cbn [pr]; auto. rewrite (IH (fun t => f ((j::y)::t)) (fun t => g ((j::y)::t))). destruct (f ((j::y)::(S j::y)::map (cons (S j)) s)),(g ((j::y)::(S j::y)::map (cons (S j)) s)),(pr j s (fun t => f ((j::y)::t))),(pr j s (fun t => g ((j::y)::t))); reflexivity. Qed.
Lemma prisme j s : forall f, pr j s (fun t => d t f) = xorb (d s (fun t => pr j t f)) (xorb (f (map (cons j) s)) (f (map (cons (S j)) s))).
Proof. induction s as [|y s IH]; intro f; cbn [pr d map]. now destruct (f []). rewrite (pr_xor j s f (fun t => d t (fun u => f ((j::y)::u)))). rewrite (IH (fun u => f ((j::y)::u))). rewrite (d_map (cons (S j)) s).
 rewrite (d_xor s (fun t => f ((j::y)::(S j::y)::map (cons (S j)) t)) (fun t => pr j t (fun u => f ((j::y)::u)))).
 destruct (f ((S j::y)::map (cons (S j)) s)),(f ((j::y)::map (cons (S j)) s)),(f ((j::y)::map (cons j) s)),(pr j s f),(d s (fun t => f ((j::y)::(S j::y)::map (cons (S j)) t))),(d s (fun t => pr j t (fun u => f ((j::y)::u)))); reflexivity. Qed.
Section G.
Variable N : nat. Hypothesis HN : 0<N.
(* la somme sur tous les simplexes de la grille {0,...,N}^n *)
Fixpoint som (n:nat) (f:coch) : bool := match n with O => f [[]] | S n => xs (fun j => som n (fun s => pr j s f)) N end.
Definition pres (p q:nat) := q=p \/ q=S p.
Definition case (b:list nat) (s:list pt) := Forall (fun p => p<N) b /\ forall y, In y s -> Forall2 pres b y.
Lemma case_pr j b s t : j<N -> case b s -> autour j s t -> case (j::b) t.
Proof. intros Hj [H1 H2] A. split. now constructor. intros z Hz. destruct (A z Hz) as [y [Hy [E|E]]]; subst z; constructor; auto. now left. now right. Qed.
Lemma som_ext n : forall f g, (forall b s, length b = n -> case b s -> length s = S n -> f s = g s) -> som n f = som n g.
Proof. induction n as [|n IH]; intros f g H; cbn [som]. apply (H []); auto. split. constructor. intros y [<-|[]]. constructor. apply xs_ext. intros j Hj. apply IH. intros b s Lb C L. apply pr_ext. intros t A Lt. apply (H (j::b)). cbn [length]. now rewrite Lb. now apply (case_pr j b s). now rewrite Lt,L. Qed.
Lemma som_faux n : som n (fun _ => false) = false.
Proof. induction n as [|n IH]; cbn [som]; auto. apply xs_0. intros j Hj. transitivity (som n (fun _ => false)); [|exact IH]. apply som_ext. intros. apply pr_faux. Qed.
Lemma som_xor n : forall f g, som n (fun t => xorb (f t) (g t)) = xorb (som n f) (som n g).
Proof. induction n as [|n IH]; intros f g; cbn [som]; auto. rewrite <- xs_x. apply xs_ext. intros j Hj. rewrite <- IH. apply som_ext. intros. apply pr_xor. Qed.
Lemma som_vrai n f : som n f = true -> exists b s, length b = n /\ case b s /\ length s = S n /\ f s = true.
Proof. intro H. apply NNPP. intro A. rewrite (som_ext n f (fun _ => false)) in H. rewrite som_faux in H. discriminate. intros b s L C Ls. apply not_true_iff_false. intro E. apply A. exists b,s. auto. Qed.
Definition co (l:pt) (i:nat) := nth i (rev l) 0.
Lemma co_h j l : co (j::l) (length l) = j. Proof. unfold co. cbn [rev]. rewrite app_nth2; rewrite rev_length; auto. now rewrite Nat.sub_diag. Qed.
Lemma co_t j l i : i<length l -> co (j::l) i = co l i. Proof. intro H. unfold co. cbn [rev]. rewrite app_nth1; auto. now rewrite rev_length. Qed.
Lemma co_g l i : length l<=i -> co l i = 0. Proof. intro H. unfold co. apply nth_overflow. now rewrite rev_length. Qed.
Definition face (n:nat) (s:list pt) := exists i, i<n /\ ((forall y, In y s -> co y i = 0) \/ (forall y, In y s -> co y i = N)).
Lemma f2l {A B} (P:A->B->Prop) a b : Forall2 P a b -> length a = length b. Proof. induction 1; cbn [length]; auto. Qed.
Lemma interieur n : forall f, f [] = false -> (forall b s, length b = n -> case b s -> face n s -> f s = false) -> som n (fun s => d s f) = false.
Proof. induction n as [|n IH]; intros f F0 F. cbn [som d]. now rewrite F0. cbn [som].
 rewrite (xs_ext _ (fun j => xorb (som n (fun s => d s (fun t => pr j t f))) (xorb (som n (fun s => f (map (cons j) s))) (som n (fun s => f (map (cons (S j)) s))))) N).
 2: { intros j Hj. rewrite <- !som_xor. apply som_ext. intros. apply prisme. }
 rewrite xs_x,(xs_t (fun j => som n (fun s => f (map (cons j) s))) N). rewrite xs_0.
 - assert (Z: forall v, (v=0\/v=N) -> som n (fun s => f (map (cons v) s)) = false).
   { intros v Hv. rewrite (som_ext n _ (fun _ => false)). apply som_faux. intros b s Lb [C1 C2] Ls. apply (F ((if Nat.eqb v 0 then 0 else N-1)::b)). cbn [length]. now rewrite Lb. split. constructor; auto. destruct (Nat.eqb v 0); lia. intros z Hz. apply in_map_iff in Hz as [y [<- Hy]]. constructor; auto. unfold pres. destruct (Nat.eqb v 0) eqn:E. apply Nat.eqb_eq in E. lia. apply Nat.eqb_neq in E. lia.
     exists n. split. lia. assert (G: forall z, In z (map (cons v) s) -> co z n = v). { intros z Hz. apply in_map_iff in Hz as [y [<- Hy]]. pose proof (f2l _ _ _ (C2 y Hy)) as L. rewrite Lb in L. rewrite L. apply co_h. } destruct Hv as [->| ->]; [now left|now right]. }
   rewrite (Z 0),(Z N); auto.
 - intros j Hj. apply IH. reflexivity. intros b s Lb C [i [Hi Fi]]. rewrite (pr_ext j s f (fun _ => false)). apply pr_faux. intros t A Lt. apply (F (j::b)). cbn [length]. now rewrite Lb. now apply (case_pr j b s). exists i. split. lia.
   assert (G: forall z, In z t -> exists y, In y s /\ co z i = co y i). { intros z Hz. destruct (A z Hz) as [y [Hy E]]. exists y. split; auto. destruct C as [_ C]. pose proof (f2l _ _ _ (C y Hy)) as L. rewrite Lb in L. destruct E as [-> | ->]; apply co_t; lia. }
   destruct Fi as [Fi|Fi]; [left|right]; intros z Hz; destruct (G z Hz) as [y [Hy ->]]; auto. Qed.
Lemma couche n f : (forall j, j<N -> som n (fun s => d s (fun t => pr j t f)) = false) -> som (S n) (fun s => d s f) = xorb (som n (fun s => f (map (cons 0) s))) (som n (fun s => f (map (cons N) s))).
Proof. intro H. cbn [som]. rewrite (xs_ext _ (fun j => xorb (som n (fun s => d s (fun t => pr j t f))) (xorb (som n (fun s => f (map (cons j) s))) (som n (fun s => f (map (cons (S j)) s))))) N).
 2: { intros j Hj. rewrite <- !som_xor. apply som_ext. intros. apply prisme. } rewrite xs_x,(xs_t (fun j => som n (fun s => f (map (cons j) s))) N). rewrite xs_0; auto. Qed.
(* la couleur d'un point : le premier i dont la fonction est negative, ou n s'il n'y en a pas *)
Fixpoint prem (p:nat->bool) n := match n with O => 0 | S n => if Nat.ltb (prem p n) n then prem p n else if p n then n else S n end.
Lemma prem_ p n : prem p n<=n /\ (prem p n<n -> p (prem p n) = true) /\ (prem p n = n -> forall i, i<n -> p i = false).
Proof. induction n as [|n [I1 [I2 I3]]]; cbn [prem]. repeat split; intros; lia. destruct (Nat.ltb (prem p n) n) eqn:E. apply Nat.ltb_lt in E. repeat split; intros; try lia; auto. apply Nat.ltb_ge in E. assert (E1: prem p n = n) by lia. destruct (p n) eqn:Q. repeat split; intros; try lia; auto. repeat split; intros; try lia. destruct (Nat.eq_dec i n) as [->|G]; auto. apply I3; auto. lia. Qed.
Lemma prem_ext p q n : (forall i, i<n -> p i = q i) -> prem p n = prem q n.
Proof. induction n as [|n IH]; intro H; cbn [prem]; auto. rewrite IH by (intros; apply H; lia). now rewrite H by lia. Qed.
Lemma prem_le p n i : i<n -> p i = true -> prem p n<=i.
Proof. intros Hi E. induction n as [|n IH]. lia. cbn [prem]. destruct (Nat.eq_dec i n) as [->|G]. destruct (Nat.ltb (prem p n) n) eqn:Q. apply Nat.ltb_lt in Q. lia. rewrite E. lia. specialize (IH ltac:(lia)). destruct (Nat.ltb (prem p n) n) eqn:Q; auto. apply Nat.ltb_ge in Q. lia. Qed.
Variable ng : nat->pt->bool.
Variable n0 : nat.
Hypothesis Nz : forall i l, ng i (0::l) = ng i l.
Definition gr (l:pt) := length l<=n0 /\ Forall (fun p => p<=N) l.
Hypothesis N0 : forall i l, gr l -> i<length l -> co l i = 0 -> ng i l = true.
Hypothesis N1 : forall i l, gr l -> i<length l -> co l i = N -> ng i l = false.
Definition coul n (l:pt) := prem (fun i => ng i l) n.
Lemma f2co b y : Forall2 pres b y -> forall k, co y k = co b k \/ co y k = S (co b k).
Proof. induction 1 as [|p q b y P Q IH]; intro k. now left. pose proof (f2l _ _ _ Q) as L. destruct (lt_eq_lt_dec k (length b)) as [[G|G]|G]. rewrite !co_t by lia. apply IH. subst k. rewrite co_h. rewrite L,co_h. exact P. rewrite !co_g by (cbn [length]; lia). now left. Qed.
Lemma case_gr b s y : length b<=n0 -> case b s -> In y s -> gr y /\ length y = length b.
Proof. intros L [C1 C2] Hy. specialize (C2 y Hy). pose proof (f2l _ _ _ C2) as E. split; [|now rewrite E]. split. lia. clear Hy E L. induction C2 as [|p q b y P Q IH]; constructor. inversion C1. unfold pres in P. lia. apply IH. now inversion C1. Qed.
Theorem compte n : n<=n0 -> som n (fun s => plein n (map (coul n) s)) = true.
Proof. induction n as [|n IH]; intro Hn. reflexivity. set (g := fun s => plein n (map (coul (S n)) s)).
 rewrite (som_ext (S n) _ (fun s => d s g)). 2: { intros b s Lb C Ls. unfold g. rewrite <- (d_map (coul (S n)) s (plein n)). symmetry. apply sperner. now rewrite map_length. intros x Hx. apply in_map_iff in Hx as [y [<- _]]. apply prem_. }
 assert (Man: forall b s i, length b = S n -> case b s -> i<n -> (forall y, In y s -> co y i = 0) \/ (forall y, In y s -> co y i = N) -> g s = false).
 { intros b s i Lb C Hi [H|H]; unfold g. - apply (plein_non n _ n); auto. intro I. apply in_map_iff in I as [y [E Hy]]. destruct (case_gr b s y ltac:(lia) C Hy) as [G L]. assert (Q: ng i y = true) by (apply N0; auto; lia). pose proof (prem_le (fun i => ng i y) (S n) i ltac:(lia) Q) as W. unfold coul in E. lia.
   - apply (plein_non n _ i). lia. intro I. apply in_map_iff in I as [y [E Hy]]. destruct (case_gr b s y ltac:(lia) C Hy) as [G L]. assert (Q: ng i y = false) by (apply N1; auto; lia). destruct (prem_ (fun i => ng i y) (S n)) as [_ [W _]]. unfold coul in E. rewrite E in W. specialize (W ltac:(lia)). cbv beta in W. congruence. }
 rewrite couche.
 - rewrite (som_ext n (fun s => g (map (cons 0) s)) (fun s => plein n (map (coul n) s))). rewrite IH by lia. rewrite (som_ext n (fun s => g (map (cons N) s)) (fun _ => false)). now rewrite som_faux.
   + intros b s Lb C Ls. unfold g. apply (plein_non n _ n); auto. intro I. apply in_map_iff in I as [z [E Hz]]. apply in_map_iff in Hz as [y [<- Hy]]. destruct (case_gr b s y ltac:(lia) C Hy) as [[G1 G2] L]. assert (Q: ng n (N::y) = false). { apply N1. split. cbn [length]. lia. constructor; auto. cbn [length]. lia. replace n with (length y) by lia. apply co_h. } destruct (prem_ (fun i => ng i (N::y)) (S n)) as [_ [W _]]. unfold coul in E. rewrite E in W. specialize (W ltac:(lia)). cbv beta in W. congruence.
   + intros b s Lb C Ls. unfold g. f_equal. rewrite map_map. apply map_ext_in. intros y Hy. destruct (case_gr b s y ltac:(lia) C Hy) as [[G1 G2] L]. unfold coul. rewrite (prem_ext (fun i => ng i (0::y)) (fun i => ng i y)) by (intros; apply Nz). cbn [prem]. assert (Q: ng n y = true). { rewrite <- Nz. apply N0. split. cbn [length]. lia. constructor; auto. lia. cbn [length]. lia. replace n with (length y) by lia. apply co_h. }
     cbv beta. rewrite Q. destruct (Nat.ltb (prem (fun i => ng i y) n) n) eqn:E; auto. apply Nat.ltb_ge in E. pose proof (proj1 (prem_ (fun i => ng i y) n)). lia.
 - intros j Hj. apply interieur. reflexivity. intros b s Lb C [i [Hi Fi]]. rewrite (pr_ext j s g (fun _ => false)). apply pr_faux. intros t A Lt. apply (Man (j::b) t i); auto. cbn [length]. now rewrite Lb. now apply (case_pr j b s).
   assert (G: forall z, In z t -> exists y, In y s /\ co z i = co y i). { intros z Hz. destruct (A z Hz) as [y [Hy E]]. exists y. split; auto. destruct C as [_ C]. pose proof (f2l _ _ _ (C y Hy)) as L. rewrite Lb in L. destruct E as [-> | ->]; apply co_t; lia. }
   destruct Fi as [Fi|Fi]; [left|right]; intros z Hz; destruct (G z Hz) as [y [Hy ->]]; auto. Qed.
Theorem case_pleine : exists b s, length b = n0 /\ case b s /\ (forall i, i<n0 -> exists y, In y s /\ ng i y = true) /\ exists y, In y s /\ forall i, i<n0 -> ng i y = false.
Proof. destruct (som_vrai n0 _ (compte n0 (le_n _))) as [b [s [Lb [C [Ls E]]]]]. exists b,s. split; auto. split; auto. apply plein_ in E as [_ E]. split.
 - intros i Hi. specialize (E i ltac:(lia)). apply in_map_iff in E as [y [E Hy]]. exists y. split; auto. destruct (prem_ (fun i => ng i y) n0) as [_ [W _]]. unfold coul in E. rewrite E in W. now apply W.
 - specialize (E n0 (le_n _)). apply in_map_iff in E as [y [E Hy]]. exists y. split; auto. destruct (prem_ (fun i => ng i y) n0) as [_ [_ W]]. now apply W. Qed.
End G.
Local Open Scope R_scope.
(* un point d'accumulation dans [0,1]^n *)
Lemma accu1 (R_:nat->R->Prop) : (forall k, exists t, R_ k t /\ 0<=t<=1) -> exists w, 0<=w<=1 /\ forall r K, 0<r -> exists k t, (K<=k)%nat /\ R_ k t /\ 0<=t<=1 /\ Rabs (t-w)<=r.
Proof. intro H. set (S_ := fun s => forall K, exists k t, (K<=k)%nat /\ R_ k t /\ 0<=t<=1 /\ s<=t).
 destruct (completeness S_) as [w [W1 W2]]. - exists 1. intros s Hs. destruct (Hs 0%nat) as [k [t [_ [_ [T1 T2]]]]]. lra. - exists 0. intro K. destruct (H K) as [t [T1 T2]]. exists K,t. repeat split; auto; lra.
 - assert (W0: 0<=w). { apply W1. intro K. destruct (H K) as [t [T1 T2]]. exists K,t. repeat split; auto; lra. } assert (W3: w<=1). { apply W2. intros s Hs. destruct (Hs 0%nat) as [k [t [_ [_ [T1 T2]]]]]. lra. }
   exists w. split. lra. intros r K Hr. assert (A: ~S_ (w+r)). { intro A. apply W1 in A. lra. } apply not_all_ex_not in A as [K0 A]. assert (B: exists s, S_ s /\ w-r<s). { apply NNPP. intro B. assert (C: is_upper_bound S_ (w-r)). { intros s Hs. apply Rnot_lt_le. intro G. apply B. now exists s. } apply W2 in C. lra. } destruct B as [s [Hs Gs]].
   destruct (Hs (max K K0)) as [k [t [T1 [T2 [T3 T4]]]]]. exists k,t. split. lia. split; auto. split; auto. apply Rabs_le. split. lra. apply Rnot_lt_le. intro G. apply A. exists k,t. split. lia. repeat split; auto; lra. Qed.
Definition cube (n:nat) (x:nat->R) := forall i, (i<n)%nat -> 0<=x i<=1.
Lemma accun n : forall Q:nat->(nat->R)->Prop, (forall k, exists x, Q k x /\ cube n x) -> exists z, cube n z /\ forall r K, 0<r -> exists k x, (K<=k)%nat /\ Q k x /\ cube n x /\ forall i, (i<n)%nat -> Rabs (x i-z i)<=r.
Proof. induction n as [|n IH]; intros Q H. - exists (fun _ => 0). split. intros i Hi. lia. intros r K Hr. destruct (H K) as [x [X1 X2]]. exists K,x. repeat split; auto; intros; lia.
 - destruct (IH (fun k x => Q k x /\ 0<=x n<=1)) as [z [Z1 Z2]]. { intro k. destruct (H k) as [x [X1 X2]]. exists x. split. split; auto. intros i Hi. apply X2. lia. }
   destruct (accu1 (fun k t => exists k' x, (k<=k')%nat /\ Q k' x /\ cube n x /\ (forall i, (i<n)%nat -> Rabs (x i-z i)<=/INR (S k)) /\ t = x n)) as [w [W1 W2]].
   { intro k. destruct (Z2 (/INR (S k)) k) as [k' [x [A1 [[A2 A3] [A4 A5]]]]]. apply Rinv_0_lt_compat,lt_0_INR. lia. exists (x n). split; auto. exists k',x. auto. }
   exists (fun i => if Nat.eqb i n then w else z i). split. { intros i Hi. cbv beta. destruct (Nat.eqb i n) eqn:E; auto. apply Nat.eqb_neq in E. apply Z1. lia. }
   intros r K Hr. destruct (archimed_cor1 r Hr) as [k0 [K1 K2]]. destruct (W2 r (max K k0) Hr) as [k [t [B1 [[k' [x [A1 [A2 [A3 [A4 A5]]]]]] [B2 B3]]]]]. exists k',x. split. lia. split; auto. subst t. split. { intros i Hi. destruct (Nat.eq_dec i n) as [->|G]; auto. apply A3. lia. }
   intros i Hi. destruct (Nat.eqb i n) eqn:E. apply Nat.eqb_eq in E. subst i. exact B3. apply Nat.eqb_neq in E. eapply Rle_trans. apply A4. lia. apply Rle_trans with (/INR k0); [|lra]. apply Rinv_le_contravar. now apply lt_0_INR. apply le_INR. lia. Qed.
Section M.
Variables (n:nat) (F:(nat->R)->nat->R).
Hypothesis CF : forall x, cube n x -> forall eta, 0<eta -> exists r, 0<r /\ forall y, cube n y -> (forall i, (i<n)%nat -> Rabs (y i-x i)<=r) -> forall i, (i<n)%nat -> Rabs (F y i-F x i)<=eta.
Hypothesis SF : forall x, cube n x -> forall i, (i<n)%nat -> (x i = 0 -> F x i<0) /\ (x i = 1 -> 0<F x i).
Definition reel (N:nat) (l:list nat) (i:nat) := INR (co l i)/INR N.
Definition ngr N (i:nat) (l:list nat) : bool := if Rlt_dec (F (reel N l) i) 0 then true else false.
Lemma co_le N l i : Forall (fun p => (p<=N)%nat) l -> (co l i<=N)%nat.
Proof. intro H. destruct (le_lt_dec (length l) i) as [G|G]. rewrite co_g; auto. lia. unfold co. apply Forall_rev in H. rewrite Forall_forall in H. apply H. apply nth_In. now rewrite rev_length. Qed.
Lemma reel_c N l : (0<N)%nat -> Forall (fun p => (p<=N)%nat) l -> cube n (reel N l).
Proof. intros HN H i Hi. unfold reel. apply lt_0_INR in HN. pose proof (pos_INR (co l i)) as A. pose proof (co_le N l i H) as B. apply le_INR in B. split. apply Rmult_le_pos; auto. now apply Rlt_le,Rinv_0_lt_compat. apply Rmult_le_reg_r with (INR N); auto. unfold Rdiv. rewrite Rmult_assoc,Rinv_l by lra. lra. Qed.
Lemma fine N : (0<N)%nat -> exists b, cube n b /\ (forall i, (i<n)%nat -> exists y, cube n y /\ (forall k, (k<n)%nat -> Rabs (y k-b k)<=/INR N) /\ F y i<0) /\ exists y, cube n y /\ (forall k, (k<n)%nat -> Rabs (y k-b k)<=/INR N) /\ forall i, (i<n)%nat -> 0<=F y i.
Proof. intro HN. pose proof (lt_0_INR N HN) as PN. destruct (case_pleine N HN (ngr N) n) as [b [s [Lb [C [H1 H2]]]]].
 - intros i l. unfold ngr. assert (E: reel N (0%nat::l) = reel N l); [|now rewrite E]. apply functional_extensionality. intro k. unfold reel. f_equal. f_equal. destruct (lt_eq_lt_dec k (length l)) as [[G|G]|G]. now apply co_t. subst k. rewrite co_h. now rewrite co_g by lia. rewrite !co_g; cbn [length]; auto; lia.
 - intros i l [G1 G2] Hi E. unfold ngr. destruct (Rlt_dec (F (reel N l) i) 0) as [Q|Q]; auto. exfalso. apply Q. apply SF. now apply reel_c. lia. unfold reel. rewrite E. cbn [INR]. unfold Rdiv. ring.
 - intros i l [G1 G2] Hi E. unfold ngr. destruct (Rlt_dec (F (reel N l) i) 0) as [Q|Q]; auto. exfalso. assert (W: 0<F (reel N l) i); [|lra]. apply SF. now apply reel_c. lia. unfold reel. rewrite E. field. lra.
 - assert (Gy: forall y, In y s -> Forall (fun p => (p<=N)%nat) y /\ forall k, Rabs (reel N y k-reel N b k)<=/INR N).
   { intros y Hy. assert (G: gr N n y) by (apply (case_gr N HN n b s y); auto; lia). split. apply G. intro k. destruct C as [_ C]. pose proof (f2co N HN b y (C y Hy) k) as P.
     unfold reel. replace (INR (co y k)/INR N-INR (co b k)/INR N) with ((INR (co y k)-INR (co b k))*/INR N) by (unfold Rdiv; ring). assert (PI: 0</INR N) by now apply Rinv_0_lt_compat. rewrite Rabs_mult,(Rabs_right (/INR N)) by lra. rewrite <- (Rmult_1_l (/INR N)) at 2. apply Rmult_le_compat_r. lra.
     destruct P as [->| ->]. rewrite Rminus_diag_eq,Rabs_R0 by auto; lra. rewrite S_INR. replace (INR (co b k)+1-INR (co b k)) with 1 by ring. rewrite Rabs_R1. lra. }
   assert (Gb: Forall (fun p => (p<=N)%nat) b). { destruct C as [C _]. eapply Forall_impl; [|exact C]. intros p Hp. cbv beta in *. lia. }
   exists (reel N b). split. now apply reel_c. split.
   + intros i Hi. destruct (H1 i Hi) as [y [Hy E]]. destruct (Gy y Hy) as [G1 G2]. exists (reel N y). split. now apply reel_c. split. intros; auto. unfold ngr in E. destruct (Rlt_dec (F (reel N y) i) 0); [auto|discriminate].
   + destruct H2 as [y [Hy E]]. destruct (Gy y Hy) as [G1 G2]. exists (reel N y). split. now apply reel_c. split. intros; auto. intros i Hi. specialize (E i Hi). unfold ngr in E. destruct (Rlt_dec (F (reel N y) i) 0); [discriminate|lra]. Qed.
Theorem miranda : exists x, cube n x /\ forall i, (i<n)%nat -> F x i = 0.
Proof. destruct (accun n (fun k b => (forall i, (i<n)%nat -> exists y, cube n y /\ (forall j, (j<n)%nat -> Rabs (y j-b j)<=/INR (S k)) /\ F y i<0) /\ exists y, cube n y /\ (forall j, (j<n)%nat -> Rabs (y j-b j)<=/INR (S k)) /\ forall i, (i<n)%nat -> 0<=F y i)) as [z [Z1 Z2]].
 { intro k. destruct (fine (S k) ltac:(lia)) as [b [B1 B2]]. exists b. split; auto. }
 exists z. split; auto. intros i Hi. apply NNPP. intro A. destruct (CF z Z1 (Rabs (F z i)/2)) as [r [R1 R2]]. apply Rabs_pos_lt in A. lra. destruct (archimed_cor1 (r/2) ltac:(lra)) as [k0 [K1 K2]]. destruct (Z2 (r/2) k0 ltac:(lra)) as [k [b [B1 [[B2 [y2 [Y1 [Y2 Y3]]]] [B3 B4]]]]].
 destruct (B2 i Hi) as [y1 [X1 [X2 X3]]]. assert (Hk: /INR (S k)<=r/2). { apply Rle_trans with (/INR k0); [|lra]. apply Rinv_le_contravar. now apply lt_0_INR. apply le_INR. lia. }
 assert (Q: forall y, cube n y -> (forall j, (j<n)%nat -> Rabs (y j-b j)<=/INR (S k)) -> Rabs (F y i-F z i)<=Rabs (F z i)/2).
 { intros y Hy H. apply R2; auto. intros j Hj. specialize (H j Hj). specialize (B4 j Hj). replace (y j-z j) with ((y j-b j)+(b j-z j)) by ring. eapply Rle_trans. apply Rabs_triang. lra. }
 pose proof (Q y1 X1 X2) as Q1. pose proof (Q y2 Y1 Y2) as Q2. specialize (Y3 i Hi). apply Rabs_le_between in Q1. apply Rabs_le_between in Q2. destruct (Rle_or_lt 0 (F z i)) as [G|G]. rewrite Rabs_right in Q1,Q2 by lra. lra. rewrite Rabs_left in Q1,Q2 by lra. lra. Qed.
End M.
