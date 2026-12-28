(* Justesse du calcul de l'arrivee. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool. From Bignums Require Import BigN BigZ. From Coquelicot Require Import Coquelicot.
Require Import Num Gen1 Gen2 Gen3 Gen4 Gen5 Prog2 Pas2 Boule2 Champ2 Flot2 Flot3 Mat2 Chaine2 Pasok2 Orb2 Geo2 Nomb2 Exist2 Prog3 Jets Jets2 Champ3 Isq Struc Pas3 Pas3a Pas3b Pas3ok Fin3 Boj Arr. Import ListNotations. Open Scope R_scope.
Definition wi (Y:vec) : vec := fun i => if Nat.ltb i 11 then Y i else if Nat.eqb i 11 then /sqrt (a1f Y)*/sqrt (a1f Y) else if Nat.eqb i 12 then 32*sgf Y/31 else 0.
Definition out (y:vec) (j:nat) : R := match j with
 | 0%nat => -1*((y 0%nat*y 2%nat+y 1%nat*y 3%nat)*(y 9%nat*y 9%nat)) | 1%nat => -1*((y 1%nat*y 2%nat-y 0%nat*y 3%nat)*(y 9%nat*y 9%nat))
 | 2%nat => -1*((y 4%nat*y 2%nat+y 5%nat*y 3%nat)*/sqrt ((y 2%nat*y 2%nat+y 3%nat*y 3%nat)*y 9%nat)) | _ => -1*((y 5%nat*y 2%nat-y 4%nat*y 3%nat)*/sqrt ((y 2%nat*y 2%nat+y 3%nat*y 3%nat)*y 9%nat)) end.
Definition phy13 (w:R->R->vec) M r := forall e, Rabs e<=r -> (forall t i, 0<=t<=31/32 -> (i<13)%nat -> is_derive (fun t => w e t i) t (cfin (w e t) i)) /\ forall t i, 0<=t<=31/32 -> (i<13)%nat -> Rabs (w e t i)<=M.
Lemma jb_bg d p out (Oo:forall i, (i<d)%nat -> (out i<length p+d)%nat) (Z:R->env jt) T : 0<=T -> solJ d p out Z T -> exists M, 0<=M /\ forall t i b, 0<=t<=T -> (i<d)%nat -> jb (Z t i b) M.
Proof. intros T0 S. assert (B: forall k, exists M, 0<=M /\ forall t, 0<=t<=T -> brn d (fun i b => jc k (Z t i b)) M). { intro k. apply (majn d (fun t i b => jc k (Z t i b))); auto. intros t i b Ht Hi. apply (ex_derive_continuous (V:=R_NormedModule) (fun t => jc k (Z t i b))). eexists. exact (S t i b k Ht Hi). }
 destruct (B 0%nat) as [M0 [m0 H0]]. destruct (B 1%nat) as [M1 [m1 H1]]. destruct (B 2%nat) as [M2 [m2 H2]]. destruct (B 3%nat) as [M3 [m3 H3]]. exists (M0+M1+M2+M3). split. lra. intros t i b Ht Hi.
 pose proof (H0 t Ht i b Hi) as h0. pose proof (H1 t Ht i b Hi) as h1. pose proof (H2 t Ht i b Hi) as h2. pose proof (H3 t Ht i b Hi) as h3. cbn [jc] in *. unfold jb. repeat split; lra. Qed.
Lemma nth413 (A B C E:list bo) k i (d:bo) : length A = 13%nat -> length B = 13%nat -> length C = 13%nat -> length E = 13%nat -> (i<13)%nat -> (k<4)%nat -> nth (13*k+i) (A++B++C++E) d = nth i (match k with 0 => A | 1 => B | 2 => C | _ => E end%nat) d.
Proof. intros LA LB LC LE Hi Hk. cas k 4%nat; try lia. rewrite app_nth1 by lia. f_equal; lia. rewrite app_nth2,app_nth1 by lia. f_equal; lia. rewrite app_nth2,app_nth2,app_nth1 by lia. f_equal; lia. rewrite !app_nth2 by lia. f_equal; lia. Qed.
Lemma aT_H : HH aT = 1 /\ TT aT = 31/32 /\ (0<zz aT)%Z.
Proof. assert (E: zz aT = (2^48)%Z) by (vm_compute; reflexivity). unfold TT,HH,sig. rewrite E. split; [|split]. field. apply not_0_IZR; discriminate. field. apply not_0_IZR; discriminate. reflexivity. Qed.
(* les developpements du depart de l'arrivee *)
Section A.
Variables (xx aa bb cc:vec).
Definition Fj i := evJ p_base (eJ xx aa bb cc) (oo o_base i) false.
Definition xj i := eJ xx aa bb cc i false.
Definition a1j := jad (jad (jmu (xj 6) (xj 6)) (jmu (xj 7) (xj 7))) (jad (jmu (xj 2) (Fj 6)) (jmu (xj 3) (Fj 7))).
Definition sgj := jad (jmu (xj 2) (xj 6)) (jmu (xj 3) (xj 7)).
Definition hj := isj (/sqrt (j0 a1j)) a1j.
Definition J13 (i:nat) : jt := if Nat.ltb i 11 then xj i else if Nat.eqb i 11 then jmu hj hj else jfr 32 31 sgj.
Lemma a1j0 : j0 a1j = a1f xx. Proof. unfold a1j,a1f. cbn [jad jmu j0]. assert (E: forall i, (i<11)%nat -> j0 (Fj i) = F xx i) by (intros i Hi; exact (FJ0 xx aa bb cc i Hi)). rewrite !E by lia. reflexivity. Qed.
Lemma wi_J3 (z:R->vec) : 0<a1f xx -> (forall i, (i<11)%nat -> J3 (fun e => z e i) (xj i)) -> forall i, (i<13)%nat -> J3 (fun e => wi (z e) i) (J13 i).
Proof. intros P0 H i Hi. unfold wi,J13. destruct (Nat.ltb_spec i 11) as [h|h]. now apply H.
 assert (HF: forall i, (i<11)%nat -> J3 (fun e => F (z e) i) (Fj i)). { intros j Hj. set (e0 := fun e (i:nat) (_:bool) => if Nat.ltb i 11 then z e i else xx i). pose proof (J3_ev p_base e0 (fun i b => if Nat.ltb i 11 then xj i else Jt (xx i) 0 0 0)) as Q. assert (Q1: forall i b, J3 (fun s => e0 s i b) (if Nat.ltb i 11 then xj i else Jt (xx i) 0 0 0)). { intros l b. unfold e0. destruct (Nat.ltb_spec l 11). now apply H. apply J3_cst. }
   specialize (Q Q1 (oo o_base j) false). apply (J3_ext' (fun s => evR p_base (e0 s) (oo o_base j) false)). 2: { eapply J3_eq; [|exact Q]. unfold Fj,xj. cas j 11%nat; try lia; reflexivity. }
   intro s. transitivity (F (fun k => e0 s k false) j). exact (champ_base (e0 s) j false Hj). apply F_ext; auto. intros k Hk. unfold e0. now replace (Nat.ltb k 11) with true by (symmetry; now apply Nat.ltb_lt). }
 assert (A1: J3 (fun e => a1f (z e)) a1j) by (unfold a1f,a1j; repeat apply J3_plus; apply J3_mult; try apply H; try apply HF; lia).
 destruct (Nat.eqb_spec i 11) as [E|E]. pose proof (J3_isq _ _ A1) as I. rewrite a1j0 in I. specialize (I P0). unfold hj. rewrite a1j0. now apply J3_mult.
 assert (E': i = 12%nat) by lia. subst i. cbn [Nat.eqb]. apply (J3_ext' (fun e => 32/31*sgf (z e))). intro; field. eapply J3_eq; [|apply J3_scal]. 2: { unfold sgf. apply J3_plus; apply J3_mult; apply H; lia. } unfold jfr,sgj. cbn [jad j0 j1 j2 j3]. f_equal; field. Qed.
End A.
