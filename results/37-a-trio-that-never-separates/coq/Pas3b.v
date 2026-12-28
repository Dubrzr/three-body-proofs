(* Justesse, deuxieme partie : un pas de calcul transporte le developpement d'ordre 3. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool. From Bignums Require Import BigN BigZ. From Coquelicot Require Import Coquelicot.
Require Import Num Gen1 Gen2 Gen3 Gen4 Gen5 Prog2 Pas2 Boule2 Champ2 Flot2 Flot3 Flot4 Mat2 Chaine2 Pasok2 Orb2 Geo2 Nomb2 Exist2 Prog3 Jets Jets2 Champ3 Isq Struc Pas3 Pas3a Pasn. Import ListNotations. Open Scope R_scope.
Definition mk (c:nat->jt) : env R := fun i _ => jc (i/11) (c (i mod 11)%nat).
Lemma dm11 k i : (i<11)%nat -> ((11*k+i)/11 = k /\ (11*k+i) mod 11 = i)%nat.
Proof. intro H. split. symmetry. apply (Nat.div_unique (11*k+i) 11 k i); lia. symmetry. apply (Nat.mod_unique (11*k+i) 11 k i); lia. Qed.
Lemma mk_v c k i b : (i<11)%nat -> mk c (11*k+i)%nat b = jc k (c i). Proof. intro H. unfold mk. destruct (dm11 k i H) as [-> ->]. reflexivity. Qed.
Lemma op3 : okp 44 p_j3. Proof. apply okpb_ok,ok3. Qed. Lemma oo3 i : (i<44)%nat -> (oo o_j3 i<length p_j3+44)%nat. Proof. apply oo_ok; apply ok3. Qed.
Lemma op2 : okp 33 p_j2. Proof. apply okpb_ok,ok2. Qed. Lemma oo2 i : (i<33)%nat -> (oo o_j2 i<length p_j2+33)%nat. Proof. apply oo_ok; apply ok2. Qed.
Lemma J_false e k i : (i<11)%nat -> jc k (evJ p_base e (oo o_base i) false) = FJ k (fun i => j0 (e i false)) (fun i => j1 (e i false)) (fun i => j2 (e i false)) (fun i => j3 (e i false)) i.
Proof. intro H. cas i 11%nat; try lia; destruct k as [|[|[|k]]]; reflexivity. Qed.
Lemma FJ_b x a b c k i t : (i<11)%nat -> jc k (evJ p_base (eJ x a b c) (oo o_base i) t) = FJ k x a b c i. Proof. intro H. destruct t; [|reflexivity]. cas i 11%nat; try lia; destruct k as [|[|[|k]]]; reflexivity. Qed.
Section Run.
Variables (N K:nat)(a:BigZ.t). Hypothesis Ha : (0<zz a)%Z.
Lemma sTT : TT a/HH a = sig. Proof. unfold TT. field. apply Rgt_not_eq,HH0,Ha. Qed.
Lemma run3 X V (c:nat->jt) : length X = 44%nat -> (forall k i, (k<4)%nat -> (i<11)%nat -> inb (jc k (c i)) (nth (11*k+i) X b0)) -> runb p_j3 o_j3 N K a 48 X = Some V -> exists f:nat->R->vec,
 (forall k t i, (k<4)%nat -> -HH a<t<HH a -> (i<11)%nat -> is_derive (fun t => f k t i) t (FJ k (f 0%nat t) (f 1%nat t) (f 2%nat t) (f 3%nat t) i)) /\ (forall k i, (k<4)%nat -> (i<11)%nat -> f k 0 i = jc k (c i)) /\ length V = 44%nat /\ forall k i, (k<4)%nat -> (i<11)%nat -> inb (f k (TT a) i) (nth (11*k+i) V b0).
Proof. intros LX HX R. destruct ok3 as [O1 [O2 O3]]. assert (H0: forall i s, (i<44)%nat -> inb (mk c i s) (nth i X b0)). { intros i s Hi. pose proof (Nat.div_mod i 11 ltac:(lia)) as E. pose proof (Nat.mod_upper_bound i 11 ltac:(lia)) as U. assert (D: (i/11<4)%nat) by (apply Nat.div_lt_upper_bound; lia). pose proof (HX (i/11)%nat (i mod 11)%nat D U) as Q. rewrite <- E in Q. exact Q. }
 destruct (runb_ok p_j3 o_j3 44 N K a X V (mk c) O1 O2 O3 Ha LX H0 R) as [B0 [LV C1]]. pose proof (sol_Y 44 p_j3 (oo o_j3) op3 oo3 (HH a) (mk c) B0 (HH0 a Ha)) as S. set (z := fun t => Y 44 p_j3 (oo o_j3) (HH a) (mk c) (t/HH a)) in *.
 exists (fun k t i => z t (11*k+i)%nat false). split; [|split; [|split]]; auto.
 - intros k t i Hk Ht Hi. pose proof (S t Ht (11*k+i)%nat false ltac:(lia)) as Q. rewrite champ_j3 in Q by auto. rewrite J_false in Q by auto. exact Q.
 - intros k i Hk Hi. unfold z. replace (0/HH a) with 0 by (unfold Rdiv; ring). rewrite Y0. now apply mk_v.
 - intros k i Hk Hi. unfold z. rewrite sTT. apply C1. lia. Qed.
Lemma run2 X V (c:nat->jt) : length X = 33%nat -> (forall k i, (k<3)%nat -> (i<11)%nat -> inb (jc k (c i)) (nth (11*k+i) X b0)) -> runb p_j2 o_j2 N K a 48 X = Some V -> exists f:nat->R->vec,
 (forall k t i, (k<3)%nat -> -HH a<t<HH a -> (i<11)%nat -> is_derive (fun t => f k t i) t (FJ k (f 0%nat t) (f 1%nat t) (f 2%nat t) o_ i)) /\ (forall k i, (k<3)%nat -> (i<11)%nat -> f k 0 i = jc k (c i)) /\ length V = 33%nat /\ forall k i, (k<3)%nat -> (i<11)%nat -> inb (f k (TT a) i) (nth (11*k+i) V b0).
Proof. intros LX HX R. destruct ok2 as [O1 [O2 O3]]. assert (H0: forall i s, (i<33)%nat -> inb (mk c i s) (nth i X b0)). { intros i s Hi. pose proof (Nat.div_mod i 11 ltac:(lia)) as E. pose proof (Nat.mod_upper_bound i 11 ltac:(lia)) as U. assert (D: (i/11<3)%nat) by (apply Nat.div_lt_upper_bound; lia). pose proof (HX (i/11)%nat (i mod 11)%nat D U) as Q. rewrite <- E in Q. exact Q. }
 destruct (runb_ok p_j2 o_j2 33 N K a X V (mk c) O1 O2 O3 Ha LX H0 R) as [B0 [LV C1]]. pose proof (sol_Y 33 p_j2 (oo o_j2) op2 oo2 (HH a) (mk c) B0 (HH0 a Ha)) as S. set (z := fun t => Y 33 p_j2 (oo o_j2) (HH a) (mk c) (t/HH a)) in *.
 exists (fun k t i => z t (11*k+i)%nat false). split; [|split; [|split]]; auto.
 - intros k t i Hk Ht Hi. pose proof (S t Ht (11*k+i)%nat false ltac:(lia)) as Q. rewrite champ_j2 in Q by auto. rewrite J_false in Q by auto. exact Q.
 - intros k i Hk Hi. unfold z. replace (0/HH a) with 0 by (unfold Rdiv; ring). rewrite Y0. now apply mk_v.
 - intros k i Hk Hi. unfold z. rewrite sTT. apply C1. lia. Qed.
End Run.
(* encadrements *)
Lemma nbl (l:list bo) i : nb i l = nth i l b0. Proof. reflexivity. Qed.
Lemma compl3_ok x a b c X0 A B C : (forall i, (i<11)%nat -> inb (full x i) (nb i X0)) -> (forall i, (i<8)%nat -> inb (a i) (nb i A)) -> (forall i, (i<8)%nat -> inb (b i) (nb i B)) -> (forall i, (i<8)%nat -> inb (c i) (nb i C)) -> length A = 8%nat -> length B = 8%nat -> length C = 8%nat ->
 let '(A',B',C') := compl3 X0 A B C in (length A' = 11%nat /\ length B' = 11%nat /\ length C' = 11%nat) /\ forall i, (i<11)%nat -> inJ (cj x a b c i) (nb i A') (nb i B') (nb i C').
Proof. intros H0 HA HB HC LA LB LC. unfold compl3. cbv zeta. pose proof (H0 0%nat ltac:(lia)) as x0. pose proof (H0 1%nat ltac:(lia)) as x1. pose proof (H0 2%nat ltac:(lia)) as x2. pose proof (H0 3%nat ltac:(lia)) as x3. pose proof (H0 8%nat ltac:(lia)) as x8. pose proof (H0 9%nat ltac:(lia)) as x9. pose proof (H0 10%nat ltac:(lia)) as x10. cbn [full] in x0,x1,x2,x3,x8,x9,x10.
 assert (J: forall i, (i<4)%nat -> inJ (e8J x a b c i) (nb i A) (nb i B) (nb i C)) by (intros i Hi; split; [apply HA; lia|split; [apply HB; lia|apply HC; lia]]).
 pose proof (gj_ok _ _ _ _ _ _ _ _ _ _ _ _ x8 (x0:inb (j0 (e8J x a b c 0)) _) (J 0%nat ltac:(lia)) (x1:inb (j0 (e8J x a b c 1)) _) (J 1%nat ltac:(lia))) as G1. destruct (gj (nb 8 X0) (nb 0 X0) (nb 1 X0) (nb 0 A) (nb 1 A) (nb 0 B) (nb 1 B) (nb 0 C) (nb 1 C)) as [[u1 u2] u3].
 pose proof (gj_ok _ _ _ _ _ _ _ _ _ _ _ _ x9 (x2:inb (j0 (e8J x a b c 2)) _) (J 2%nat ltac:(lia)) (x3:inb (j0 (e8J x a b c 3)) _) (J 3%nat ltac:(lia))) as G2. destruct (gj (nb 9 X0) (nb 2 X0) (nb 3 X0) (nb 2 A) (nb 3 A) (nb 2 B) (nb 3 B) (nb 2 C) (nb 3 C)) as [[v1 v2] v3].
 assert (JS: forall i k, (i<4)%nat -> (k<4)%nat -> inJ (jad (e8J x a b c i) (e8J x a b c k)) (plus Sc (nb i A) (nb k A)) (plus Sc (nb i B) (nb k B)) (plus Sc (nb i C) (nb k C))). { intros i k Hi Hk. destruct (J i Hi) as [p1 [p2 p3]]. destruct (J k Hk) as [q1 [q2 q3]]. split; [|split]; cbn [jad j1 j2 j3]; now apply b_plus. }
 pose proof (gj_ok _ _ _ _ _ _ _ _ _ _ _ _ x10 (b_plus _ _ _ _ x0 x2:inb (j0 (jad (e8J x a b c 0) (e8J x a b c 2))) _) (JS 0%nat 2%nat ltac:(lia) ltac:(lia)) (b_plus _ _ _ _ x1 x3:inb (j0 (jad (e8J x a b c 1) (e8J x a b c 3))) _) (JS 1%nat 3%nat ltac:(lia) ltac:(lia))) as G3.
 destruct (gj (nb 10 X0) (plus Sc (nb 0 X0) (nb 2 X0)) (plus Sc (nb 1 X0) (nb 3 X0)) (plus Sc (nb 0 A) (nb 2 A)) (plus Sc (nb 1 A) (nb 3 A)) (plus Sc (nb 0 B) (nb 2 B)) (plus Sc (nb 1 B) (nb 3 B)) (plus Sc (nb 0 C) (nb 2 C)) (plus Sc (nb 1 C) (nb 3 C))) as [[y1 y2] y3].
 split. rewrite !app_length,LA,LB,LC. auto. intros i Hi. destruct (Nat.lt_ge_cases i 8) as [h|h].
 - unfold nb. rewrite !app_nth1 by lia. rewrite cj_lt by auto. split; [apply (HA i h)|split; [apply (HB i h)|apply (HC i h)]].
 - unfold nb. rewrite !app_nth2 by lia. rewrite LA,LB,LC. cas i 11%nat; try lia; cbn [nth Nat.sub]; assumption. Qed.
Lemma xb_ok s X v V m : wf s -> q (cz s)<=1 -> suit s X v (q m) -> length V = 8%nat -> (forall i, (i<8)%nat -> inb (v i) (nb i V)) -> length (xb s V m) = 8%nat /\ forall i, (i<8)%nat -> inb (X i) (nb i (xb s V m)).
Proof. intros W Z1 S LV HV. pose proof (EB s W) as [LB RB]. assert (L: length (xb s V m) = 8%nat) by (unfold xb; cbv zeta; now rewrite map_length). split; auto. intros i Hi. unfold xb. cbv zeta. unfold nb. set (f := fun l => elarg Sc (dot P Sc l V) (mulu (rD s) m)).
 rewrite (nth_indep _ b0 (f [])) by (rewrite map_length; lia). rewrite map_nth. unfold f. apply (elarg_ok P Sc HS HP (ap (mB s) v i)). apply dot8. apply RB; auto. apply rowE_mk; auto.
 pose proof (suit_B s X v (q m) W Z1 S i Hi) as Q. pose proof (q_mulu (rD s) m) as Q2. rewrite <- q_u. apply Rmult_le_compat_r. apply Rlt_le,u1p. lra. Qed.
Lemma suit_add s d v m e w n : suit s d v m -> suit s e w n -> suit s (fun i => d i+e i) (fun i => v i+w i) (m+n).
Proof. intros [m0 [Hv Hd]] [n0 [Hw He]]. split. lra. split. intros i Hi. eapply Rle_trans; [apply Rabs_triang|]. specialize (Hv i Hi). specialize (Hw i Hi). lra. intros i Hi. rewrite ap_plus. replace (ap (mC s) d i+ap (mC s) e i-(v i+w i)) with ((ap (mC s) d i-v i)+(ap (mC s) e i-w i)) by ring. eapply Rle_trans; [apply Rabs_triang|]. specialize (Hd i Hi). specialize (He i Hi). lra. Qed.
Lemma suit_ext s d d' v m : (forall i, (i<8)%nat -> d i = d' i) -> suit s d v m -> suit s d' v m.
Proof. intros E [m0 [Hv Hd]]. split; auto. split; auto. intros i Hi. rewrite (ap_ext _ (mC s) _ d); auto. intros j Hj. symmetry. now apply E. Qed.
Lemma maxv_ok l (w:vec) : length l = 8%nat -> (forall i, (i<8)%nat -> inb (w i) (nb i l)) -> 0<=q (maxv l) /\ forall i, (i<8)%nat -> Rabs (w i)<=q (maxv l).
Proof. intros L H. unfold maxv. destruct (fmax_ok ma l 0%bigZ) as [F0 F1]. rewrite q_0 in F0. split; auto. intros i Hi. eapply Rle_trans; [apply (ma_ok _ _ (H i Hi))|]. apply F1. unfold nb. apply nth_In. lia. Qed.
