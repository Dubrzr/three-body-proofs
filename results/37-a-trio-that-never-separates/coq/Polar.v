(* Les coefficients d'ordre 1, 2, 3 d'une application analytique se lisent le long de vingt directions. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool. From Coquelicot Require Import Coquelicot. Require Import Serie Alg Subst Subst2 An Germ Jets Jets2 Isq Norm Mots Grando Etape Lineaire Base Dev Uni Fin4. Import ListNotations. Open Scope R_scope.
Definition dirz : list (list Z) := [[1;0;0;0];[0;1;0;0];[0;0;1;0];[0;0;0;1];[1;1;0;0];[1;0;1;0];[1;0;0;1];[0;1;1;0];[0;1;0;1];[0;0;1;1];[1;-1;0;0];[1;0;-1;0];[1;0;0;-1];[0;1;-1;0];[0;1;0;-1];[0;0;1;-1];[1;1;1;0];[1;1;0;1];[1;0;1;1];[0;1;1;1]]%Z.
Definition dd (m:nat) : vec := fun l => IZR (nth l (nth m dirz []) 0%Z).
Definition ray (m:nat) (s:R) : vec := fun l => s*dd m l.
Section P.
Variables (P:vec->vec)(v:nat->nat->nat->R).
Hypotheses (HA:AnV P)(HT:forall X, P (tr X) = P X).
Hypothesis HJ : forall i m, (i<4)%nat -> (m<20)%nat -> J3 (fun s => P (ray m s) i) (Jt 0 (v 1%nat i m) (v 2%nat i m) (v 3%nat i m)).
Lemma dd1 m l : (m<20)%nat -> Rabs (dd m l)<=1.
Proof. intro H. unfold dd. do 20 (destruct m as [|m]; [destruct l as [|[|[|[|[|l]]]]]; cbn [nth dirz]; rewrite <- abs_IZR; apply IZR_le; vm_compute; discriminate|]). lia. Qed.
Lemma lt_h X s i : lt_ (fun l => s*X l) i = (RtoC s*lt_ X i)%C. Proof. unfold lt_. now rewrite RtoC_mult. Qed.
Lemma jets_mots i : (i<4)%nat -> exists q:nat->list nat->C, EQ 4 (fun X => RtoC (P X i)) (fun X => sC 3 (fun k => pw k (q k) (lt_ X))) /\ forall m, (m<20)%nat -> pw 0 (q 0%nat) (lt_ (dd m)) = 0%C /\ forall k, (1<=k<=3)%nat -> pw k (q k) (lt_ (dd m)) = RtoC (v k i m).
Proof. intro Hi. destruct (An_dev 3 _ (proj1 (proj1 HA i))) as [q E]. assert (E': EQ 4 (fun X => RtoC (P X i)) (fun X => sC 3 (fun k => pw k (q k) (lt_ X)))). { apply (EQ_ext 4 (fun X => RtoC (P (tr X) i)) (fun X => sC 3 (fun k => pw k (q k) (lt_ X)))); auto. intro X. now rewrite HT. }
 exists q. split; auto. intros m Hm. destruct E' as [M [r [m0 [r0 H]]]]. set (c := fun k => pw k (q k) (lt_ (dd m))).
 assert (Hs: forall s, Rabs s<=r -> Cmod (RtoC (P (ray m s) i)-sC 3 (fun k => RtoC (s^k)*c k))%C<=M*p4 s).
 { intros s Hs. assert (B: bv (ray m s) (Rabs s)). { intro l. unfold ray. rewrite Rabs_mult. pose proof (dd1 m l Hm). pose proof (Rabs_pos s). rewrite <- (Rmult_1_r (Rabs s)) at 2. now apply Rmult_le_compat_l. }
   pose proof (H (Rabs s) _ (conj (Rabs_pos s) Hs) B) as h. replace (Rabs s^4) with (p4 s) in h. 2: { unfold p4. rewrite RPow_abs. rewrite Rabs_right. ring. replace (s^4) with (s^2*s^2) by ring. apply Rle_ge,Rle_0_sqr. }
   replace (sC 3 (fun k => RtoC (s^k)*c k))%C with (sC 3 (fun k => pw k (q k) (lt_ (ray m s)))). exact h. apply sC_ext. intro k. unfold c. rewrite <- pw_hom. apply pw_ext; auto. intros j _. unfold ray. apply lt_h. }
 assert (JR: J3 (fun s => P (ray m s) i) (Jt (fst (c 0%nat)) (fst (c 1%nat)) (fst (c 2%nat)) (fst (c 3%nat)))). { exists M,r. split; auto. split; auto. intros s Hs'. eapply Rle_trans; [|exact (Hs s Hs')]. destruct (mod_fs (RtoC (P (ray m s) i)-sC 3 (fun k => RtoC (s^k)*c k))%C) as [h _]. eapply Rle_trans; [|exact h]. right. f_equal. unfold jv. cbn [j0 j1 j2 j3 sC]. destruct (c 0%nat),(c 1%nat),(c 2%nat),(c 3%nat). cbn [fst snd Cplus Cminus Copp Cmult RtoC pow]. ring. }
 assert (JI: J3 (fun s => 0) (Jt (snd (c 0%nat)) (snd (c 1%nat)) (snd (c 2%nat)) (snd (c 3%nat)))). { exists M,r. split; auto. split; auto. intros s Hs'. eapply Rle_trans; [|exact (Hs s Hs')]. destruct (mod_fs (RtoC (P (ray m s) i)-sC 3 (fun k => RtoC (s^k)*c k))%C) as [_ h]. eapply Rle_trans; [|exact h]. right. f_equal. unfold jv. cbn [j0 j1 j2 j3 sC]. destruct (c 0%nat),(c 1%nat),(c 2%nat),(c 3%nat). cbn [fst snd Cplus Cminus Copp Cmult RtoC pow]. ring. }
 pose proof (J3_uni _ _ _ JR (HJ i m Hi Hm)) as e1. assert (J0: J3 (fun s => 0) (Jt 0 0 0 0)). { exists 0,1. split. lra. split. lra. intros s _. unfold jv. cbn [j0 j1 j2 j3]. replace (0-(0+s*(0+s*(0+s*0)))) with 0 by ring. rewrite Rabs_R0. lra. } pose proof (J3_uni _ _ _ JI J0) as e2.
 injection e1 as a0 a1 a2 a3. injection e2 as b0 b1 b2 b3. fold (c 0%nat). split. apply injective_projections; assumption. intros k Hk. fold (c k). assert (K: (k = 1 \/ k = 2 \/ k = 3)%nat) by lia. destruct K as [-> | [-> | ->]]; apply injective_projections; assumption. Qed.
End P.
(* ---- polarisation : les formules q2 et q3 ---- *)
Open Scope C_scope.
Lemma Cm1 : RtoC (-1) = -(1). Proof. apply injective_projections; cbn; ring. Qed.
Ltac dir := cbn [pw]; rewrite !S4_c; unfold lt_,dd; cbn [nth dirz]; rewrite ?Cm1; ring.
Lemma r2_0 c : pw 2 c (lt_ (dd 0)) = c [0%nat;0%nat]. Proof. dir. Qed.
Lemma r2_1 c : pw 2 c (lt_ (dd 1)) = c [1%nat;1%nat]. Proof. dir. Qed.
Lemma r2_2 c : pw 2 c (lt_ (dd 2)) = c [2%nat;2%nat]. Proof. dir. Qed.
Lemma r2_3 c : pw 2 c (lt_ (dd 3)) = c [3%nat;3%nat]. Proof. dir. Qed.
Lemma r2_4 c : pw 2 c (lt_ (dd 4)) = c [0%nat;0%nat]+c [0%nat;1%nat]+c [1%nat;0%nat]+c [1%nat;1%nat]. Proof. dir. Qed.
Lemma r2_5 c : pw 2 c (lt_ (dd 5)) = c [0%nat;0%nat]+c [0%nat;2%nat]+c [2%nat;0%nat]+c [2%nat;2%nat]. Proof. dir. Qed.
Lemma r2_6 c : pw 2 c (lt_ (dd 6)) = c [0%nat;0%nat]+c [0%nat;3%nat]+c [3%nat;0%nat]+c [3%nat;3%nat]. Proof. dir. Qed.
Lemma r2_7 c : pw 2 c (lt_ (dd 7)) = c [1%nat;1%nat]+c [1%nat;2%nat]+c [2%nat;1%nat]+c [2%nat;2%nat]. Proof. dir. Qed.
Lemma r2_8 c : pw 2 c (lt_ (dd 8)) = c [1%nat;1%nat]+c [1%nat;3%nat]+c [3%nat;1%nat]+c [3%nat;3%nat]. Proof. dir. Qed.
Lemma r2_9 c : pw 2 c (lt_ (dd 9)) = c [2%nat;2%nat]+c [2%nat;3%nat]+c [3%nat;2%nat]+c [3%nat;3%nat]. Proof. dir. Qed.
Lemma r3_0 c : pw 3 c (lt_ (dd 0)) = c [0%nat;0%nat;0%nat]. Proof. dir. Qed.
Lemma r3_1 c : pw 3 c (lt_ (dd 1)) = c [1%nat;1%nat;1%nat]. Proof. dir. Qed.
Lemma r3_2 c : pw 3 c (lt_ (dd 2)) = c [2%nat;2%nat;2%nat]. Proof. dir. Qed.
Lemma r3_3 c : pw 3 c (lt_ (dd 3)) = c [3%nat;3%nat;3%nat]. Proof. dir. Qed.
Lemma r3_4 c : pw 3 c (lt_ (dd 4)) = c [0%nat;0%nat;0%nat]+c [0%nat;0%nat;1%nat]+c [0%nat;1%nat;0%nat]+c [0%nat;1%nat;1%nat]+c [1%nat;0%nat;0%nat]+c [1%nat;0%nat;1%nat]+c [1%nat;1%nat;0%nat]+c [1%nat;1%nat;1%nat]. Proof. dir. Qed.
Lemma r3_5 c : pw 3 c (lt_ (dd 5)) = c [0%nat;0%nat;0%nat]+c [0%nat;0%nat;2%nat]+c [0%nat;2%nat;0%nat]+c [0%nat;2%nat;2%nat]+c [2%nat;0%nat;0%nat]+c [2%nat;0%nat;2%nat]+c [2%nat;2%nat;0%nat]+c [2%nat;2%nat;2%nat]. Proof. dir. Qed.
Lemma r3_6 c : pw 3 c (lt_ (dd 6)) = c [0%nat;0%nat;0%nat]+c [0%nat;0%nat;3%nat]+c [0%nat;3%nat;0%nat]+c [0%nat;3%nat;3%nat]+c [3%nat;0%nat;0%nat]+c [3%nat;0%nat;3%nat]+c [3%nat;3%nat;0%nat]+c [3%nat;3%nat;3%nat]. Proof. dir. Qed.
Lemma r3_7 c : pw 3 c (lt_ (dd 7)) = c [1%nat;1%nat;1%nat]+c [1%nat;1%nat;2%nat]+c [1%nat;2%nat;1%nat]+c [1%nat;2%nat;2%nat]+c [2%nat;1%nat;1%nat]+c [2%nat;1%nat;2%nat]+c [2%nat;2%nat;1%nat]+c [2%nat;2%nat;2%nat]. Proof. dir. Qed.
Lemma r3_8 c : pw 3 c (lt_ (dd 8)) = c [1%nat;1%nat;1%nat]+c [1%nat;1%nat;3%nat]+c [1%nat;3%nat;1%nat]+c [1%nat;3%nat;3%nat]+c [3%nat;1%nat;1%nat]+c [3%nat;1%nat;3%nat]+c [3%nat;3%nat;1%nat]+c [3%nat;3%nat;3%nat]. Proof. dir. Qed.
Lemma r3_9 c : pw 3 c (lt_ (dd 9)) = c [2%nat;2%nat;2%nat]+c [2%nat;2%nat;3%nat]+c [2%nat;3%nat;2%nat]+c [2%nat;3%nat;3%nat]+c [3%nat;2%nat;2%nat]+c [3%nat;2%nat;3%nat]+c [3%nat;3%nat;2%nat]+c [3%nat;3%nat;3%nat]. Proof. dir. Qed.
Lemma r3_10 c : pw 3 c (lt_ (dd 10)) = c [0%nat;0%nat;0%nat]+c [0%nat;1%nat;1%nat]+c [1%nat;0%nat;1%nat]+c [1%nat;1%nat;0%nat]-(c [0%nat;0%nat;1%nat]+c [0%nat;1%nat;0%nat]+c [1%nat;0%nat;0%nat]+c [1%nat;1%nat;1%nat]). Proof. dir. Qed.
Lemma r3_11 c : pw 3 c (lt_ (dd 11)) = c [0%nat;0%nat;0%nat]+c [0%nat;2%nat;2%nat]+c [2%nat;0%nat;2%nat]+c [2%nat;2%nat;0%nat]-(c [0%nat;0%nat;2%nat]+c [0%nat;2%nat;0%nat]+c [2%nat;0%nat;0%nat]+c [2%nat;2%nat;2%nat]). Proof. dir. Qed.
Lemma r3_12 c : pw 3 c (lt_ (dd 12)) = c [0%nat;0%nat;0%nat]+c [0%nat;3%nat;3%nat]+c [3%nat;0%nat;3%nat]+c [3%nat;3%nat;0%nat]-(c [0%nat;0%nat;3%nat]+c [0%nat;3%nat;0%nat]+c [3%nat;0%nat;0%nat]+c [3%nat;3%nat;3%nat]). Proof. dir. Qed.
Lemma r3_13 c : pw 3 c (lt_ (dd 13)) = c [1%nat;1%nat;1%nat]+c [1%nat;2%nat;2%nat]+c [2%nat;1%nat;2%nat]+c [2%nat;2%nat;1%nat]-(c [1%nat;1%nat;2%nat]+c [1%nat;2%nat;1%nat]+c [2%nat;1%nat;1%nat]+c [2%nat;2%nat;2%nat]). Proof. dir. Qed.
Lemma r3_14 c : pw 3 c (lt_ (dd 14)) = c [1%nat;1%nat;1%nat]+c [1%nat;3%nat;3%nat]+c [3%nat;1%nat;3%nat]+c [3%nat;3%nat;1%nat]-(c [1%nat;1%nat;3%nat]+c [1%nat;3%nat;1%nat]+c [3%nat;1%nat;1%nat]+c [3%nat;3%nat;3%nat]). Proof. dir. Qed.
Lemma r3_15 c : pw 3 c (lt_ (dd 15)) = c [2%nat;2%nat;2%nat]+c [2%nat;3%nat;3%nat]+c [3%nat;2%nat;3%nat]+c [3%nat;3%nat;2%nat]-(c [2%nat;2%nat;3%nat]+c [2%nat;3%nat;2%nat]+c [3%nat;2%nat;2%nat]+c [3%nat;3%nat;3%nat]). Proof. dir. Qed.
Lemma r3_16 c : pw 3 c (lt_ (dd 16)) = c [0%nat;0%nat;0%nat]+c [0%nat;0%nat;1%nat]+c [0%nat;0%nat;2%nat]+c [0%nat;1%nat;0%nat]+c [0%nat;1%nat;1%nat]+c [0%nat;1%nat;2%nat]+c [0%nat;2%nat;0%nat]+c [0%nat;2%nat;1%nat]+c [0%nat;2%nat;2%nat]+c [1%nat;0%nat;0%nat]+c [1%nat;0%nat;1%nat]+c [1%nat;0%nat;2%nat]+c [1%nat;1%nat;0%nat]+c [1%nat;1%nat;1%nat]+c [1%nat;1%nat;2%nat]+c [1%nat;2%nat;0%nat]+c [1%nat;2%nat;1%nat]+c [1%nat;2%nat;2%nat]+c [2%nat;0%nat;0%nat]+c [2%nat;0%nat;1%nat]+c [2%nat;0%nat;2%nat]+c [2%nat;1%nat;0%nat]+c [2%nat;1%nat;1%nat]+c [2%nat;1%nat;2%nat]+c [2%nat;2%nat;0%nat]+c [2%nat;2%nat;1%nat]+c [2%nat;2%nat;2%nat]. Proof. dir. Qed.
Lemma r3_17 c : pw 3 c (lt_ (dd 17)) = c [0%nat;0%nat;0%nat]+c [0%nat;0%nat;1%nat]+c [0%nat;0%nat;3%nat]+c [0%nat;1%nat;0%nat]+c [0%nat;1%nat;1%nat]+c [0%nat;1%nat;3%nat]+c [0%nat;3%nat;0%nat]+c [0%nat;3%nat;1%nat]+c [0%nat;3%nat;3%nat]+c [1%nat;0%nat;0%nat]+c [1%nat;0%nat;1%nat]+c [1%nat;0%nat;3%nat]+c [1%nat;1%nat;0%nat]+c [1%nat;1%nat;1%nat]+c [1%nat;1%nat;3%nat]+c [1%nat;3%nat;0%nat]+c [1%nat;3%nat;1%nat]+c [1%nat;3%nat;3%nat]+c [3%nat;0%nat;0%nat]+c [3%nat;0%nat;1%nat]+c [3%nat;0%nat;3%nat]+c [3%nat;1%nat;0%nat]+c [3%nat;1%nat;1%nat]+c [3%nat;1%nat;3%nat]+c [3%nat;3%nat;0%nat]+c [3%nat;3%nat;1%nat]+c [3%nat;3%nat;3%nat]. Proof. dir. Qed.
Lemma r3_18 c : pw 3 c (lt_ (dd 18)) = c [0%nat;0%nat;0%nat]+c [0%nat;0%nat;2%nat]+c [0%nat;0%nat;3%nat]+c [0%nat;2%nat;0%nat]+c [0%nat;2%nat;2%nat]+c [0%nat;2%nat;3%nat]+c [0%nat;3%nat;0%nat]+c [0%nat;3%nat;2%nat]+c [0%nat;3%nat;3%nat]+c [2%nat;0%nat;0%nat]+c [2%nat;0%nat;2%nat]+c [2%nat;0%nat;3%nat]+c [2%nat;2%nat;0%nat]+c [2%nat;2%nat;2%nat]+c [2%nat;2%nat;3%nat]+c [2%nat;3%nat;0%nat]+c [2%nat;3%nat;2%nat]+c [2%nat;3%nat;3%nat]+c [3%nat;0%nat;0%nat]+c [3%nat;0%nat;2%nat]+c [3%nat;0%nat;3%nat]+c [3%nat;2%nat;0%nat]+c [3%nat;2%nat;2%nat]+c [3%nat;2%nat;3%nat]+c [3%nat;3%nat;0%nat]+c [3%nat;3%nat;2%nat]+c [3%nat;3%nat;3%nat]. Proof. dir. Qed.
Lemma r3_19 c : pw 3 c (lt_ (dd 19)) = c [1%nat;1%nat;1%nat]+c [1%nat;1%nat;2%nat]+c [1%nat;1%nat;3%nat]+c [1%nat;2%nat;1%nat]+c [1%nat;2%nat;2%nat]+c [1%nat;2%nat;3%nat]+c [1%nat;3%nat;1%nat]+c [1%nat;3%nat;2%nat]+c [1%nat;3%nat;3%nat]+c [2%nat;1%nat;1%nat]+c [2%nat;1%nat;2%nat]+c [2%nat;1%nat;3%nat]+c [2%nat;2%nat;1%nat]+c [2%nat;2%nat;2%nat]+c [2%nat;2%nat;3%nat]+c [2%nat;3%nat;1%nat]+c [2%nat;3%nat;2%nat]+c [2%nat;3%nat;3%nat]+c [3%nat;1%nat;1%nat]+c [3%nat;1%nat;2%nat]+c [3%nat;1%nat;3%nat]+c [3%nat;2%nat;1%nat]+c [3%nat;2%nat;2%nat]+c [3%nat;2%nat;3%nat]+c [3%nat;3%nat;1%nat]+c [3%nat;3%nat;2%nat]+c [3%nat;3%nat;3%nat]. Proof. dir. Qed.
Section Pol.
Variables (v:nat->nat->nat->R)(i:nat)(c:list nat->C).
Lemma pol2 : (forall m, (m<20)%nat -> pw 2 c (lt_ (dd m)) = RtoC (v 2%nat i m)) -> forall X, pw 2 (cq2 v i) (lt_ X) = pw 2 c (lt_ X).
Proof. intros H X. cbn [pw]. rewrite !S4_c. unfold cq2,q2. cbn [Nat.eqb Nat.ltb Nat.leb ip]. rewrite !RtoC_minus. rewrite <- !H by lia. rewrite ?r2_0,?r2_1,?r2_2,?r2_3,?r2_4,?r2_5,?r2_6,?r2_7,?r2_8,?r2_9. ring. Qed.
Definition h2 := RtoC (/2).
Lemma hh : h2+h2 = 1. Proof. unfold h2. apply injective_projections; cbn; field. Qed.
Lemma hf_c x : RtoC (hf Rmult Rinv IZR x) = RtoC x*h2. Proof. unfold hf,h2. now rewrite RtoC_mult. Qed.
Hypothesis H : forall m, (m<20)%nat -> pw 3 c (lt_ (dd m)) = RtoC (v 3%nat i m).
Notation aabR := (aab R Rminus Rmult Rinv IZR v). Notation abbR := (abb R Rplus Rminus Rmult Rinv IZR v).
Lemma aab_01 : RtoC (aabR i 0%nat 1%nat) = c [0%nat;0%nat;1%nat]+c [0%nat;1%nat;0%nat]+c [1%nat;0%nat;0%nat].
Proof. unfold aab. cbn [ip Nat.add]. rewrite RtoC_minus,hf_c,RtoC_minus. rewrite <- !H by lia. rewrite r3_4,r3_10,r3_1. match goal with |- _ = ?y => transitivity ((h2+h2)*(y+c [1%nat;1%nat;1%nat])-c [1%nat;1%nat;1%nat]) end. ring. rewrite hh. ring. Qed.
Lemma abb_01 : RtoC (abbR i 0%nat 1%nat) = c [0%nat;1%nat;1%nat]+c [1%nat;0%nat;1%nat]+c [1%nat;1%nat;0%nat].
Proof. unfold abb. cbn [ip Nat.add]. rewrite RtoC_minus,hf_c,RtoC_plus. rewrite <- !H by lia. rewrite r3_4,r3_10,r3_0. match goal with |- _ = ?y => transitivity ((h2+h2)*(y+c [0%nat;0%nat;0%nat])-c [0%nat;0%nat;0%nat]) end. ring. rewrite hh. ring. Qed.
Lemma aab_02 : RtoC (aabR i 0%nat 2%nat) = c [0%nat;0%nat;2%nat]+c [0%nat;2%nat;0%nat]+c [2%nat;0%nat;0%nat].
Proof. unfold aab. cbn [ip Nat.add]. rewrite RtoC_minus,hf_c,RtoC_minus. rewrite <- !H by lia. rewrite r3_5,r3_11,r3_2. match goal with |- _ = ?y => transitivity ((h2+h2)*(y+c [2%nat;2%nat;2%nat])-c [2%nat;2%nat;2%nat]) end. ring. rewrite hh. ring. Qed.
Lemma abb_02 : RtoC (abbR i 0%nat 2%nat) = c [0%nat;2%nat;2%nat]+c [2%nat;0%nat;2%nat]+c [2%nat;2%nat;0%nat].
Proof. unfold abb. cbn [ip Nat.add]. rewrite RtoC_minus,hf_c,RtoC_plus. rewrite <- !H by lia. rewrite r3_5,r3_11,r3_0. match goal with |- _ = ?y => transitivity ((h2+h2)*(y+c [0%nat;0%nat;0%nat])-c [0%nat;0%nat;0%nat]) end. ring. rewrite hh. ring. Qed.
Lemma aab_03 : RtoC (aabR i 0%nat 3%nat) = c [0%nat;0%nat;3%nat]+c [0%nat;3%nat;0%nat]+c [3%nat;0%nat;0%nat].
Proof. unfold aab. cbn [ip Nat.add]. rewrite RtoC_minus,hf_c,RtoC_minus. rewrite <- !H by lia. rewrite r3_6,r3_12,r3_3. match goal with |- _ = ?y => transitivity ((h2+h2)*(y+c [3%nat;3%nat;3%nat])-c [3%nat;3%nat;3%nat]) end. ring. rewrite hh. ring. Qed.
Lemma abb_03 : RtoC (abbR i 0%nat 3%nat) = c [0%nat;3%nat;3%nat]+c [3%nat;0%nat;3%nat]+c [3%nat;3%nat;0%nat].
Proof. unfold abb. cbn [ip Nat.add]. rewrite RtoC_minus,hf_c,RtoC_plus. rewrite <- !H by lia. rewrite r3_6,r3_12,r3_0. match goal with |- _ = ?y => transitivity ((h2+h2)*(y+c [0%nat;0%nat;0%nat])-c [0%nat;0%nat;0%nat]) end. ring. rewrite hh. ring. Qed.
Lemma aab_12 : RtoC (aabR i 1%nat 2%nat) = c [1%nat;1%nat;2%nat]+c [1%nat;2%nat;1%nat]+c [2%nat;1%nat;1%nat].
Proof. unfold aab. cbn [ip Nat.add]. rewrite RtoC_minus,hf_c,RtoC_minus. rewrite <- !H by lia. rewrite r3_7,r3_13,r3_2. match goal with |- _ = ?y => transitivity ((h2+h2)*(y+c [2%nat;2%nat;2%nat])-c [2%nat;2%nat;2%nat]) end. ring. rewrite hh. ring. Qed.
Lemma abb_12 : RtoC (abbR i 1%nat 2%nat) = c [1%nat;2%nat;2%nat]+c [2%nat;1%nat;2%nat]+c [2%nat;2%nat;1%nat].
Proof. unfold abb. cbn [ip Nat.add]. rewrite RtoC_minus,hf_c,RtoC_plus. rewrite <- !H by lia. rewrite r3_7,r3_13,r3_1. match goal with |- _ = ?y => transitivity ((h2+h2)*(y+c [1%nat;1%nat;1%nat])-c [1%nat;1%nat;1%nat]) end. ring. rewrite hh. ring. Qed.
Lemma aab_13 : RtoC (aabR i 1%nat 3%nat) = c [1%nat;1%nat;3%nat]+c [1%nat;3%nat;1%nat]+c [3%nat;1%nat;1%nat].
Proof. unfold aab. cbn [ip Nat.add]. rewrite RtoC_minus,hf_c,RtoC_minus. rewrite <- !H by lia. rewrite r3_8,r3_14,r3_3. match goal with |- _ = ?y => transitivity ((h2+h2)*(y+c [3%nat;3%nat;3%nat])-c [3%nat;3%nat;3%nat]) end. ring. rewrite hh. ring. Qed.
Lemma abb_13 : RtoC (abbR i 1%nat 3%nat) = c [1%nat;3%nat;3%nat]+c [3%nat;1%nat;3%nat]+c [3%nat;3%nat;1%nat].
Proof. unfold abb. cbn [ip Nat.add]. rewrite RtoC_minus,hf_c,RtoC_plus. rewrite <- !H by lia. rewrite r3_8,r3_14,r3_1. match goal with |- _ = ?y => transitivity ((h2+h2)*(y+c [1%nat;1%nat;1%nat])-c [1%nat;1%nat;1%nat]) end. ring. rewrite hh. ring. Qed.
Lemma aab_23 : RtoC (aabR i 2%nat 3%nat) = c [2%nat;2%nat;3%nat]+c [2%nat;3%nat;2%nat]+c [3%nat;2%nat;2%nat].
Proof. unfold aab. cbn [ip Nat.add]. rewrite RtoC_minus,hf_c,RtoC_minus. rewrite <- !H by lia. rewrite r3_9,r3_15,r3_3. match goal with |- _ = ?y => transitivity ((h2+h2)*(y+c [3%nat;3%nat;3%nat])-c [3%nat;3%nat;3%nat]) end. ring. rewrite hh. ring. Qed.
Lemma abb_23 : RtoC (abbR i 2%nat 3%nat) = c [2%nat;3%nat;3%nat]+c [3%nat;2%nat;3%nat]+c [3%nat;3%nat;2%nat].
Proof. unfold abb. cbn [ip Nat.add]. rewrite RtoC_minus,hf_c,RtoC_plus. rewrite <- !H by lia. rewrite r3_9,r3_15,r3_2. match goal with |- _ = ?y => transitivity ((h2+h2)*(y+c [2%nat;2%nat;2%nat])-c [2%nat;2%nat;2%nat]) end. ring. rewrite hh. ring. Qed.
Lemma pol3 : forall X, pw 3 (cq3 v i) (lt_ X) = pw 3 c (lt_ X).
Proof. intro X. cbn [pw]. rewrite !S4_c. unfold cq3,q3. cbn [Nat.eqb Nat.ltb Nat.leb it]. rewrite !RtoC_minus,!RtoC_plus. rewrite ?aab_01,?aab_02,?aab_03,?aab_12,?aab_13,?aab_23,?abb_01,?abb_02,?abb_03,?abb_12,?abb_13,?abb_23. rewrite <- !H by lia. rewrite ?r3_0,?r3_1,?r3_2,?r3_3,?r3_16,?r3_17,?r3_18,?r3_19. ring. Qed.
End Pol.
Theorem dev_dir (P:vec->vec)(v:nat->nat->nat->R) : AnV P -> (forall X, P (tr X) = P X) -> (forall i m, (i<4)%nat -> (m<20)%nat -> J3 (fun s => P (ray m s) i) (Jt 0 (v 1%nat i m) (v 2%nat i m) (v 3%nat i m))) ->
 forall i, (i<4)%nat -> EQ 4 (fun X => lr (P X) i) (fun X => lr (lp v X) i+pw 2 (cq2 v i) (lr X)+pw 3 (cq3 v i) (lr X)).
Proof. intros HA HT HJ i Hi. destruct (jets_mots P v HA HT HJ i Hi) as [q [E H]]. apply (EQ_ext 4 (fun X => RtoC (P X i)) (fun X => sC 3 (fun k => pw k (q k) (lt_ X)))); auto. intro X.
 change (lr X) with (lt_ X). rewrite (pol2 v i (q 2%nat)) by (intros m Hm; apply H; [auto|lia]). rewrite (pol3 v i (q 3%nat)) by (intros m Hm; apply H; [auto|lia]). cbn [sC]. f_equal. f_equal.
 pose proof (proj1 (H 0%nat ltac:(lia))) as z. change (pw 0 (q 0%nat) (lt_ X)) with (pw 0 (q 0%nat) (lt_ (dd 0))). rewrite z.
 pose proof (proj2 (H 0%nat ltac:(lia)) 1%nat ltac:(lia)) as h0. pose proof (proj2 (H 1%nat ltac:(lia)) 1%nat ltac:(lia)) as h1. pose proof (proj2 (H 2%nat ltac:(lia)) 1%nat ltac:(lia)) as h2'. pose proof (proj2 (H 3%nat ltac:(lia)) 1%nat ltac:(lia)) as h3.
 cbn [pw] in *. rewrite S4_c in *. unfold lt_,dd in h0,h1,h2',h3. cbn [nth dirz] in h0,h1,h2',h3. unfold lr,lp,lt_. rewrite !RtoC_plus,!RtoC_mult. rewrite <- h0,<- h1,<- h2',<- h3. ring. Qed.
