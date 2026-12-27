(* Trois masses quelconques : choisir la premiere paire et le nombre de rebonds, puis changer les numeros. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List. From Coquelicot Require Import Coquelicot.
Require Import Triangles Absolu Paire Fin26 Outil26 Kep Milieu Fam26 Vol27 Leg27 Fut27 Pas27 Base27 Joint27 Joint27b Chemin27b Chemin27c Angles27 Toutes27 Masses27. Import ListNotations. Open Scope R_scope.
Notation Tri := Fin26.tri.
Lemma an1_c a b T : an1 b a (swT T) = an2 a b T. Proof. unfold an1,an2. cbn [swT]. f_equal. f_equal. f_equal. unfold Rdiv. f_equal. ring. f_equal. ring. Qed.
Lemma an2_c a b T : an2 a b (swT T) = an1 b a T. Proof. unfold an1,an2. cbn [swT]. f_equal. f_equal. f_equal. unfold Rdiv. f_equal. ring. f_equal. ring. Qed.
Lemma an0_c a b c : an0 c b a = an0 a b c. Proof. unfold an0. f_equal. f_equal. unfold Rdiv. f_equal. ring. f_equal. ring. Qed.
Definition so (i:nat) := t01 (t12 (t01 i)).
Lemma but_so m h A B : But (fun i => m (so i)) h (fun i => A (so i)) (fun i => B (so i)) -> But m h A B.
Proof. intro H. apply (but_t t01); auto. apply (but_t t12); auto. apply (but_t t01); auto. Qed.
Lemma tri_so m h A : Tri m h A -> Tri (fun i => m (so i)) h (fun i => A (so i)).
Proof. intro H. apply (tri_t t01) in H; auto. apply (tri_t t12) in H; auto. apply (tri_t t01) in H; auto. Qed.
(* l'astre leger porte le numero 1 *)
Section Lg.
Variable h : R. Hypothesis Hh : 0<h.
Definition ok (m:nat->R) := (0<m 0%nat /\ 0<m 1%nat /\ 0<m 2%nat) /\ m 1%nat*(m 0%nat+m 1%nat+m 2%nat)<m 0%nat*m 2%nat.
Definition a1 (m:nat->R) A := an1 (m 0%nat) (m 1%nat) (Joint27b.tri h A). Definition a2 (m:nat->R) A := an2 (m 1%nat) (m 2%nat) (Joint27b.tri h A).
Lemma sens m A B N : ok m -> Tri m h A -> Tri m h B -> (1<=N)%nat -> let de := an0 (m 0%nat) (m 1%nat) (m 2%nat) in let t := alt (a1 m B) (a2 m B) N in
 a1 m A<PI/2 -> Rabs (a1 m A-t)<=INR N*de -> INR N*de<=PI-a1 m A-t -> (N = 1%nat -> de<=a1 m A+t) -> But m h A B.
Proof. intros [[M0 [M1 M2]] Le] TA TB HN de t H0 H1 H2 H3. destruct (tri_k _ _ _ M0 M1 M2 h A Hh TA) as [KA DA]. destruct (tri_k _ _ _ M0 M1 M2 h B Hh TB) as [KB DB]. unfold But,Fin26.tri,join. apply (vers_but _ _ _ h M0 M1 M2 Hh A B TA TB). intros eta He.
 exact (un_sens _ _ _ _ _ N M0 M1 M2 Le KA DA KB DB HN H0 H1 H2 H3 eta He). Qed.
Lemma ok_so m : ok m -> ok (fun i => m (so i)). Proof. intros [[M0 [M1 M2]] Le]. unfold ok. cbn [so t01 t12]. split. auto. lra. Qed.
Lemma sens' m A B N : ok m -> Tri m h A -> Tri m h B -> (1<=N)%nat -> let de := an0 (m 0%nat) (m 1%nat) (m 2%nat) in let t := alt (a2 m B) (a1 m B) N in
 a2 m A<PI/2 -> Rabs (a2 m A-t)<=INR N*de -> INR N*de<=PI-a2 m A-t -> (N = 1%nat -> de<=a2 m A+t) -> But m h A B.
Proof. intros Hm TA TB HN de t H0 H1 H2 H3. apply but_so. set (m' := fun i => m (so i)). assert (E1: forall A, a1 m' (fun i => A (so i)) = a2 m A) by (intro X; exact (an1_c (m 1%nat) (m 2%nat) (Joint27b.tri h X))). assert (E2: forall A, a2 m' (fun i => A (so i)) = a1 m A) by (intro X; exact (an2_c (m 1%nat) (m 0%nat) (Joint27b.tri h X))).
 assert (E0: an0 (m' 0%nat) (m' 1%nat) (m' 2%nat) = de) by exact (an0_c (m 0%nat) (m 1%nat) (m 2%nat)). pose proof (sens m' (fun i => A (so i)) (fun i => B (so i)) N (ok_so m Hm) (tri_so _ _ _ TA) (tri_so _ _ _ TB) HN) as S. cbv zeta in S. rewrite E0,!E1,E2 in S. exact (S H0 H1 H2 H3). Qed.
Lemma alt_i t0 t1 N : (Nat.even N = true /\ alt t0 t1 N = t0 /\ alt t1 t0 N = t1) \/ (Nat.even N = false /\ alt t0 t1 N = t1 /\ alt t1 t0 N = t0). Proof. unfold alt. destruct (Nat.even N); auto. Qed.
Theorem leger m A B : ok m -> Tri m h A -> Tri m h B -> But m h A B.
Proof. intros Hm TA TB. assert (Hm' := Hm). destruct Hm' as [[M0 [M1 M2]] Le]. pose proof PI_RGT_0 as pi0. destruct (an0_ _ _ _ M0 M1 M2 Le) as [Hd _]. set (de := an0 (m 0%nat) (m 1%nat) (m 2%nat)) in *.
 destruct (tri_k _ _ _ M0 M1 M2 h A Hh TA) as [KA DA]. destruct (tri_k _ _ _ M0 M1 M2 h B Hh TB) as [KB DB].
 destruct (angles _ _ _ M0 M1 M2 Le _ KA DA) as [[R1 _] [[R2 _] [T1 [T2 T3]]]]. destruct (angles _ _ _ M0 M1 M2 Le _ KB DB) as [[S1 _] [[S2 _] [U1 [U2 U3]]]]. fold (a1 m A) in *. fold (a2 m A) in *. fold (a1 m B) in *. fold (a2 m B) in *. fold de in T1,T2,T3,U1,U2,U3. pose proof (sens m A B) as Se. pose proof (sens' m A B) as Se'. cbv zeta in Se,Se'. fold de in Se,Se'.
 set (r1 := a1 m A) in *. set (r2 := a2 m A) in *. set (s1 := a1 m B) in *. set (s2 := a2 m B) in *. assert (T1': Rabs (r2-r1)<=de) by (now rewrite Rabs_minus_sym). assert (U1': Rabs (s2-s1)<=de) by (now rewrite Rabs_minus_sym).
 destruct (Rle_dec r1 (Rmin s1 s2)) as [L1|L1].
 { pose proof (Rmin_l s1 s2). pose proof (Rmin_r s1 s2). destruct (combien de r1 s1 s2) as [N [HN Hk]]; try lra. cbv zeta in Hk. destruct Hk as [G1 [G2 [G3 _]]]. apply (Se N); auto. lra. }
 destruct (Rle_dec r2 (Rmin s1 s2)) as [L2|L2].
 { pose proof (Rmin_l s1 s2). pose proof (Rmin_r s1 s2). destruct (combien de r2 s2 s1) as [N [HN Hk]]; try lra. cbv zeta in Hk. destruct Hk as [G1 [G2 [G3 _]]]. apply (Se' N); auto. lra. }
 apply Rnot_le_lt in L1. apply Rnot_le_lt in L2. unfold Rmin in L1,L2. destruct (Rle_dec s1 s2) as [L|L].
 - destruct (combien de s1 r1 r2) as [N [HN Hk]]; try lra. cbv zeta in Hk. destruct Hk as [G1 [G2 [G3 G4]]]. specialize (G4 L1 L2). rewrite Rabs_minus_sym in G1. destruct (alt_i r1 r2 N) as [[Ev [E1 _]]|[Ev [E1 _]]]; rewrite E1 in *; [apply (Se N)|apply (Se' N)]; auto; unfold alt; rewrite Ev; auto; try lra; intro K; specialize (G3 K); lra.
 - destruct (combien de s2 r2 r1) as [N [HN Hk]]; try lra. cbv zeta in Hk. destruct Hk as [G1 [G2 [G3 G4]]]. specialize (G4 L2 L1). rewrite Rabs_minus_sym in G1. destruct (alt_i r2 r1 N) as [[Ev [E1 _]]|[Ev [E1 _]]]; rewrite E1 in *; [apply (Se' N)|apply (Se N)]; auto; unfold alt; rewrite Ev; auto; try lra; intro K; specialize (G3 K); lra. Qed.
End Lg.
(* FROM ANY TRIANGLE TO ALMOST ANY TRIANGLE, for any three masses *)
Theorem any_triangle : any_triangle_statement.
Proof. intros mm0 mm1 mm2 h M0 M1 M2 Hh A B TA TB. set (m := fun i:nat => match i with 0%nat => mm0 | 1%nat => mm1 | _ => mm2 end). change (But m h A B). change (Tri m h A) in TA. change (Tri m h B) in TB.
 destruct (Rle_or_lt (mm0*mm2) (mm1*(mm0+mm1+mm2))) as [K1|K1]. 2: { apply (leger h Hh m); auto. split; auto. }
 destruct (Rle_or_lt (mm0*mm1) (mm2*(mm0+mm1+mm2))) as [K2|K2]. 2: { apply (but_t t12); auto. apply (leger h Hh (fun i => m (t12 i))); try (now apply (tri_t t12); auto). split; cbn; auto. lra. }
 destruct (Rle_or_lt (mm1*mm2) (mm0*(mm0+mm1+mm2))) as [K0|K0]. 2: { apply (but_t t01); auto. apply (leger h Hh (fun i => m (t01 i))); try (now apply (tri_t t01); auto). split; cbn; auto. lra. }
 exact (comparable_triangle mm0 mm1 mm2 h M0 M1 M2 (conj K2 (conj K1 K0)) Hh A B TA TB). Qed.
