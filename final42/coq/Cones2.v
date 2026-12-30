(* Les cones pour un lien verifie ; les bras avec tolerance. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool. From Bignums Require Import BigZ. From Coquelicot Require Import Coquelicot.
Require Import Num Suite Reste Prog Pentes Calc CalcOk CalcOk2 Cartes Etape Etape2 Etape3 Lien LienOk LienOk2 LienOk3 Controle ControleOk Cones.
Import ListNotations. Open Scope R_scope.
Definition dansb (tb:etat_t) (s:nat->nat->R) := forall j i, (j<4)%nat -> (i<9)%nat -> inb (s j i) (colk tb j i).
Definition Mx (x y:R) := Rmax (Rabs x) (Rabs y).
(* s j : ecart (9 nombres) a l'arrivee pour un ecart unite sur la coordonnee j au depart ; d, del : coordonnees de l'ecart dans les deux reperes *)
Definition lieP (F':repere) (s:nat->nat->R) (d del:nat->R) := forall r, (r<4)%nat ->
 d 0%nat*s 0%nat (3+r)%nat+d 1%nat*s 1%nat (3+r)%nat+d 2%nat*s 2%nat (3+r)%nat+d 3%nat*s 3%nat (3+r)%nat = del 0%nat*vr (cB F' 0 r)+del 1%nat*vr (cB F' 1 r)+del 2%nat*vr (cB F' 2 r)+del 3%nat*vr (cB F' 3 r).
Definition coneP (c c':cst) (d del:nat->R) := Rabs (d 2%nat)<=e2 (sg c)*Mx (d 0%nat) (d 1%nat) -> Rabs (d 3%nat)<=e2 (sg c)*Mx (d 0%nat) (d 1%nat) ->
 (Mx (d 0%nat) (d 1%nat)<=Mx (del 0%nat) (del 1%nat) /\ Rabs (del 2%nat)<=e2 (sg c')*Mx (del 0%nat) (del 1%nat) /\ Rabs (del 3%nat)<=e2 (sg c')*Mx (del 0%nat) (del 1%nat)) /\
 (Rabs (del 0%nat)<=e2 (ka c')*Rabs (del 1%nat) -> Rabs (d 0%nat)<=e2 (ka c)*Rabs (d 1%nat) /\ (del 1%nat<>0 -> 0<d 1%nat*del 1%nat)).
Definition inv4 (d:nat->R) (k:nat) := d (3-k)%nat.
Lemma lg9 kb z e k : (0<=zz kb)%Z -> inv P Sc kb outs 4 z e -> (k<4)%nat -> length (nth k (eS e) []) = 9%nat.
Proof. intros HK I Hk. destruct I as (_&_&_&_&S). pose proof (ro0 kb HK) as R0. destruct (S k Hk (fun j => if Nat.eq_dec j k then rho kb else 0) (fun _ => 0)) as [v [V1 [V2 _]]]. intros j _. destruct (Nat.eq_dec j k); lra. intros j _. lra. intros j _ Hj. destruct (Nat.eq_dec j k); [contradiction|auto]. destruct (Nat.eq_dec k k); [lra|contradiction n; auto]. transitivity (length v). symmetry. eapply Forall2_length. exact V1. exact V2. Qed.
Lemma F2_nth (v:list R) (l:list bo) : length v = length l -> (forall i, (i<length v)%nat -> inb (nth i v 0) (nth i l z0)) -> Forall2 inb v l.
Proof. revert l. induction v as [|x v IH]; intros [|y l] H K; simpl in H; try lia; constructor. apply (K 0%nat). simpl. lia. apply IH. lia. intros i Hi. apply (K (S i)). simpl. lia. Qed.
Section L.
Variables (kb:BigZ.t) (z:(nat->R)->list R) (e:etat_t) (F':repere) (G:list (list BigZ.t)) (s:nat->nat->R).
Hypotheses (HK:(0<=zz kb)%Z)(I:inv P Sc kb outs 4 z e)(HF:bienb F' = true)(D:dansb e s).
Lemma sr_s g k t : (k<4)%nat -> Rabs (IZR (zz t)-spg g (fun r => s k (3+r)%nat)*u56)<=IZR (zz (av0 t (srg g (eS e) k))).
Proof. intro Hk. pose proof (lg9 kb z e k HK I Hk) as L9. set (v:=map (s k) (seq 0 9)). assert (LV: length v = 9%nat) by (unfold v; now rewrite map_length,seq_length). assert (FV: Forall2 inb v (nth k (eS e) [])). { apply F2_nth. now rewrite LV,L9. rewrite LV. intros i Hi. unfold v. rewrite (nth_indep _ 0 (s k 0%nat)) by (rewrite map_length,seq_length; exact Hi). rewrite map_nth,seq_nth by exact Hi. apply (D k i Hk Hi). }
 destruct (comp4_ok v _ LV FV) as (a&b&c&d&E&A&B&C&Dd). unfold srg. rewrite E. pose proof (ps_ok g a b c d (fun r => nth (3+r) v 0) A B C Dd) as H. cbv zeta in H. apply (av_ok t) in H. unfold av0. rewrite BigZ.spec_add,BigZ.spec_abs,BigZ.spec_sub,plus_IZR. replace (spg g (fun r => s k (3+r)%nat)) with (spg g (fun r => nth (3+r) v 0)). exact H. apply spg_ext. intros r Hr. do 4 (destruct r as [|r]; [reflexivity|]). lia. Qed.
Lemma tg_s g k t : (k<4)%nat -> Rabs (IZR (zz t)+spg g (fun r => vr (cB F' k r))*u56)<=IZR (zz (av0 t (tgg g F' k))).
Proof. intro Hk. pose proof (tg_ok F' g HF k t Hk) as H. unfold av0,tgg. rewrite BigZ.spec_add,BigZ.spec_abs,BigZ.spec_sub,plus_IZR. exact H. Qed.
Definition cs i k := spg (gm G i) (fun r => s k (3+r)%nat)/IZR (2^20).
Definition ct_ i k := -spg (gm G i) (fun r => vr (cB F' k r))/IZR (2^20).
Lemma p20 : 0<IZR (2^20). Proof. apply IZR_lt. lia. Qed.
Lemma cs_ok i k t : (k<4)%nat -> Rabs (IZR (zz t)-cs i k*IZR (zz UG))<=IZR (zz (av0 t (srg (gm G i) (eS e) k))).
Proof. intro Hk. eapply Rle_trans; [|apply sr_s; exact Hk]. right. f_equal. rewrite UGE. unfold cs,UGr. pose proof p20. field. lra. Qed.
Lemma ct_ok i k t : (k<4)%nat -> Rabs (IZR (zz t)-ct_ i k*IZR (zz UG))<=IZR (zz (av0 t (tgg (gm G i) F' k))).
Proof. intro Hk. eapply Rle_trans; [|apply tg_s; exact Hk]. right. f_equal. rewrite UGE. unfold ct_,UGr. pose proof p20. field. lra. Qed.
Variables (d del:nat->R). Hypothesis (H:lieP F' s d del).
Lemma rel0 i : cs i 0*d 0%nat+cs i 1*d 1%nat+cs i 2*d 2%nat+cs i 3*d 3%nat+(ct_ i 0*del 0%nat+ct_ i 1*del 1%nat+ct_ i 2*del 2%nat+ct_ i 3*del 3%nat) = 0.
Proof. unfold cs,ct_. set (g:=gm G i). pose proof p20 as P0. assert (X: spg g (fun r => d 0%nat*s 0%nat (3+r)%nat+d 1%nat*s 1%nat (3+r)%nat+d 2%nat*s 2%nat (3+r)%nat+d 3%nat*s 3%nat (3+r)%nat) = spg g (fun r => del 0%nat*vr (cB F' 0 r)+del 1%nat*vr (cB F' 1 r)+del 2%nat*vr (cB F' 2 r)+del 3%nat*vr (cB F' 3 r))) by (apply spg_ext; exact H).
 unfold spg in *. field_simplify_eq; [|lra]. lra. Qed.
Lemma dk i k t : (if Nat.eqb k i then UG else 0%bigZ) = t -> IZR (zz t) = (if Nat.eqb k i then 1 else 0)*IZR (zz UG). Proof. intros <-. destruct (Nat.eqb k i). ring. change (zz 0%bigZ) with 0%Z. ring. Qed.
Theorem coneW_ok c c' : coneW (eS e) F' G c c' = true -> coneP c c' d del.
Proof. intro C. unfold coneW in C.
 set (own:=fun k:nat => if Nat.ltb k 2 then d k else del k). set (oth:=fun k:nat => if Nat.ltb k 2 then del k else d k).
 set (S0:=fun i k:nat => (if Nat.eqb k i then 1 else 0)-(if Nat.ltb k 2 then cs i k else ct_ i k)). set (T0:=fun i k:nat => if Nat.ltb k 2 then ct_ i k else cs i k).
 assert (HU: forall i k, (i<4)%nat -> (k<4)%nat -> Rabs (S0 i k)*IZR (zz UG)<=IZR (zz (u_ (gm G i) (eS e) F' i k))).
 { intros i k Hi Hk. unfold S0,u_. pose proof wpos as W. rewrite <- (Rabs_pos_eq (IZR (zz UG))) at 1 by lra. rewrite <- Rabs_mult. destruct (Nat.ltb k 2).
   - pose proof (cs_ok i k (if Nat.eqb k i then UG else 0%bigZ) Hk) as Q. rewrite (dk i k _ eq_refl) in Q. rewrite Rmult_minus_distr_r. exact Q.
   - pose proof (ct_ok i k (if Nat.eqb k i then UG else 0%bigZ) Hk) as Q. rewrite (dk i k _ eq_refl) in Q. rewrite Rmult_minus_distr_r. exact Q. }
 assert (HO: forall i k, (i<4)%nat -> (k<4)%nat -> Rabs (T0 i k)*IZR (zz UG)<=IZR (zz (o_ (gm G i) (eS e) F' k))).
 { intros i k Hi Hk. unfold T0,o_. pose proof wpos as W. rewrite <- (Rabs_pos_eq (IZR (zz UG))) at 1 by lra. rewrite <- Rabs_mult,<- Rabs_Ropp. destruct (Nat.ltb k 2).
   - pose proof (ct_ok i k 0%bigZ Hk) as Q. change (IZR (zz 0%bigZ)) with 0 in Q. rewrite Rminus_0_l in Q. exact Q.
   - pose proof (cs_ok i k 0%bigZ Hk) as Q. change (IZR (zz 0%bigZ)) with 0 in Q. rewrite Rminus_0_l in Q. exact Q. }
 assert (HL: IZR (zz (bas (tgg (gm G 1) F' 1)))<=-T0 1%nat 1%nat*IZR (zz UG)).
 { unfold T0,bas. cbn [Nat.ltb Nat.leb]. pose proof (ct_ok 1 1 0%bigZ ltac:(lia)) as Q. change (IZR (zz 0%bigZ)) with 0 in Q. unfold av0 in Q. rewrite BigZ.spec_add,BigZ.spec_abs,BigZ.spec_sub,plus_IZR,abs_IZR,minus_IZR in Q. change (IZR (zz 0%bigZ)) with 0 in Q. rewrite BigZ.spec_sub,BigZ.spec_opp,minus_IZR,opp_IZR.
   pose proof (tg_s (gm G 1) 1 (fst (tgg (gm G 1) F' 1)) ltac:(lia)) as Q'. unfold av0 in Q'. rewrite BigZ.spec_add,BigZ.spec_abs,BigZ.spec_sub,plus_IZR,Z.sub_diag in Q'. change (IZR (Z.abs 0)) with 0 in Q'. rewrite Rplus_0_l in Q'. apply Rabs_le_between in Q'. assert (E: -ct_ 1 1*IZR (zz UG) = spg (gm G 1) (fun r => vr (cB F' 1 r))*u56). { rewrite UGE. unfold ct_,UGr. pose proof p20. field. lra. } rewrite E. lra. }
 assert (REL: forall i, (i<4)%nat -> own i = S0 i 0%nat*own 0%nat+S0 i 1%nat*own 1%nat+S0 i 2%nat*own 2%nat+S0 i 3%nat*own 3%nat-(T0 i 0%nat*oth 0%nat+T0 i 1%nat*oth 1%nat+T0 i 2%nat*oth 2%nat+T0 i 3%nat*oth 3%nat)).
 { intros i Hi. pose proof (rel0 i) as R. unfold S0,T0,own,oth. do 4 (destruct i as [|i]; [cbn [Nat.eqb Nat.ltb Nat.leb]; lra|]). lia. }
 pose proof (cone_a (fun i k => u_ (gm G i) (eS e) F' i k) (fun i k => o_ (gm G i) (eS e) F' k) (bas (tgg (gm G 1) F' 1)) c c' S0 T0 own oth HU HO REL C) as CA. pose proof (cone_b (fun i k => u_ (gm G i) (eS e) F' i k) (fun i k => o_ (gm G i) (eS e) F' k) (bas (tgg (gm G 1) F' 1)) c c' S0 T0 own oth HU HO HL REL C) as CB. unfold own,oth in CA,CB. cbn [Nat.ltb Nat.leb] in CA,CB. cbv zeta in CA. intros H2 H3. split. now apply CA. now apply CB. Qed.
Theorem coneV_ok c c' : coneV (eS e) F' G c c' = true -> coneP c' c (inv4 del) (inv4 d).
Proof. intro C. unfold coneV in C.
 set (own:=fun k:nat => if Nat.ltb k 2 then del (3-k)%nat else d (3-k)%nat). set (oth:=fun k:nat => if Nat.ltb k 2 then d (3-k)%nat else del (3-k)%nat).
 set (S0:=fun i k:nat => (if Nat.eqb k i then 1 else 0)-(if Nat.ltb k 2 then ct_ (3-i) (3-k) else cs (3-i) (3-k))). set (T0:=fun i k:nat => if Nat.ltb k 2 then cs (3-i) (3-k) else ct_ (3-i) (3-k)).
 assert (HU: forall i k, (i<4)%nat -> (k<4)%nat -> Rabs (S0 i k)*IZR (zz UG)<=IZR (zz (u_ (gm G (3-i)) (eS e) F' (3-i) (3-k)))).
 { intros i k Hi Hk. unfold S0,u_. pose proof wpos as W. rewrite <- (Rabs_pos_eq (IZR (zz UG))) at 1 by lra. rewrite <- Rabs_mult. assert (Hk': (3-k<4)%nat) by lia. assert (E1: Nat.eqb (3-k) (3-i) = Nat.eqb k i) by (destruct (Nat.eqb_spec k i),(Nat.eqb_spec (3-k) (3-i)); auto; lia). rewrite E1. destruct (Nat.ltb_spec k 2),(Nat.ltb_spec (3-k) 2); try lia.
   - pose proof (ct_ok (3-i) (3-k) (if Nat.eqb k i then UG else 0%bigZ) Hk') as Q. rewrite (dk i k _ eq_refl) in Q. rewrite Rmult_minus_distr_r. exact Q.
   - pose proof (cs_ok (3-i) (3-k) (if Nat.eqb k i then UG else 0%bigZ) Hk') as Q. rewrite (dk i k _ eq_refl) in Q. rewrite Rmult_minus_distr_r. exact Q. }
 assert (HO: forall i k, (i<4)%nat -> (k<4)%nat -> Rabs (T0 i k)*IZR (zz UG)<=IZR (zz (o_ (gm G (3-i)) (eS e) F' (3-k)))).
 { intros i k Hi Hk. unfold T0,o_. pose proof wpos as W. rewrite <- (Rabs_pos_eq (IZR (zz UG))) at 1 by lra. rewrite <- Rabs_mult,<- Rabs_Ropp. assert (Hk': (3-k<4)%nat) by lia. destruct (Nat.ltb_spec k 2),(Nat.ltb_spec (3-k) 2); try lia.
   - pose proof (cs_ok (3-i) (3-k) 0%bigZ Hk') as Q. change (IZR (zz 0%bigZ)) with 0 in Q. rewrite Rminus_0_l in Q. exact Q.
   - pose proof (ct_ok (3-i) (3-k) 0%bigZ Hk') as Q. change (IZR (zz 0%bigZ)) with 0 in Q. rewrite Rminus_0_l in Q. exact Q. }
 assert (HL: IZR (zz (bas (srg (gm G 2) (eS e) 2)))<=-T0 1%nat 1%nat*IZR (zz UG)).
 { unfold T0,bas. cbn [Nat.ltb Nat.leb Nat.sub]. rewrite BigZ.spec_sub,BigZ.spec_opp,minus_IZR,opp_IZR.
   pose proof (sr_s (gm G 2) 2 (fst (srg (gm G 2) (eS e) 2)) ltac:(lia)) as Q'. unfold av0 in Q'. rewrite BigZ.spec_add,BigZ.spec_abs,BigZ.spec_sub,plus_IZR,Z.sub_diag in Q'. change (IZR (Z.abs 0)) with 0 in Q'. rewrite Rplus_0_l in Q'. apply Rabs_le_between in Q'. assert (E: -cs 2 2*IZR (zz UG) = -(spg (gm G 2) (fun r => s 2%nat (3+r)%nat)*u56)). { rewrite UGE. unfold cs,UGr. pose proof p20. field. lra. } rewrite E. lra. }
 assert (REL: forall i, (i<4)%nat -> own i = S0 i 0%nat*own 0%nat+S0 i 1%nat*own 1%nat+S0 i 2%nat*own 2%nat+S0 i 3%nat*own 3%nat-(T0 i 0%nat*oth 0%nat+T0 i 1%nat*oth 1%nat+T0 i 2%nat*oth 2%nat+T0 i 3%nat*oth 3%nat)).
 { intros i Hi. pose proof (rel0 (3-i)) as R. unfold S0,T0,own,oth. do 4 (destruct i as [|i]; [cbn [Nat.eqb Nat.ltb Nat.leb Nat.sub] in *; lra|]). lia. }
 pose proof (cone_a (fun i k => u_ (gm G (3-i)) (eS e) F' (3-i) (3-k)) (fun i k => o_ (gm G (3-i)) (eS e) F' (3-k)) (bas (srg (gm G 2) (eS e) 2)) c' c S0 T0 own oth HU HO REL C) as CA. pose proof (cone_b (fun i k => u_ (gm G (3-i)) (eS e) F' (3-i) (3-k)) (fun i k => o_ (gm G (3-i)) (eS e) F' (3-k)) (bas (srg (gm G 2) (eS e) 2)) c' c S0 T0 own oth HU HO HL REL C) as CB. unfold own,oth in CA,CB. cbn [Nat.ltb Nat.leb Nat.sub] in CA,CB. cbv zeta in CA. unfold coneP,inv4,Mx. cbn [Nat.sub]. intros H2 H3. split. now apply CA. now apply CB. Qed.
End L.
