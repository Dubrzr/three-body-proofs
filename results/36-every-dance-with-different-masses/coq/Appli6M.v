(* Resultat VI : ce que donne un vol accepte : une application de la boite dans elle-meme, contractante, dont les points fixes sont des vols. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool FunctionalExtensionality. From Bignums Require Import BigZ. From Coquelicot Require Import Coquelicot.
Require Import Num SuiteM FlotM CodeM JetsM PenteM DJetsM MajoM ArcM ValeurM PassesM EtatM PointM BoutsM BoutsOkM FinOkM Code6M Depart6M Vol6M Fam6M Lien6M Contr6M Unic6M.
Import ListNotations. Open Scope R_scope.
Definition own (z z':v4) (t:R) (i:i5) : R := match i with F1 => z K1 | F2 => z K2 | F3 => z' K3 | F4 => z' K4 | F5 => t end.
Definition cib (w:v4) (i:i5) : R := match i with F1 => w K1 | F2 => w K2 | F3 => w K3 | F4 => w K4 | F5 => 0 end.
(* un vol : de l'etat S6 w a un alignement de type k dont les coordonnees locales sont w', sans autre alignement *)
Definition passe (mu:ms) (tm:R) (k:nat) (w w':v4) (T:R) := 0<w K1 /\ 0<w K2 /\ 0<gam mu w /\ exists y, tm<=T /\ 0<T /\ arc mu T (S6 mu w) y [3%nat;k] /\ bon y /\ 0<daire y /\ forall i, arr k y i = cib w' i.
Record contr (N:v4->v4->R->i5->R) := {
 c_lip : forall z z' t u u' s de, bx z -> bx z' -> Rabs t<=1 -> bx u -> bx u' -> Rabs s<=1 -> 0<=de -> (forall j, Rabs (z j-u j)<=de) -> (forall j, Rabs (z' j-u' j)<=de) -> Rabs (t-s)<=de -> forall i, Rabs (N z z' t i-N u u' s i)<=63/64*de;
 c_in : forall z z' t, bx z -> bx z' -> Rabs t<=1 -> forall i, Rabs (N z z' t i)<=1 }.
Section L.
Variables P Sc : BigZ.t. Hypotheses (HS:(zz Sc = zz P-24)%Z)(HP:(40<=zz P)%Z).
Notation inb := (inb P Sc). Notation un := (un P).
Variable mu:ms. Hypothesis M0 : pos_ms mu. Variable Ko : kon. Hypothesis HKo : konok P Sc mu Ko. Variable cz:pa->pa->BigZ.t. Hypothesis Hcz : presque mu cz.
Variables iM iD : nat.
Variables (N0:nat) (n10 m90 d60:BigZ.t). Hypotheses (Hn0:zz n10 = (3*Z.of_nat (S N0))%Z)(H90:zz m90 = (9^Z.of_nat (S N0))%Z)(H60:zz d60 = (6*Z.of_nat (S N0))%Z).
Variables (N:nat) (n1 m9 d6:BigZ.t). Hypotheses (Hn:zz n1 = (3*Z.of_nat (S N))%Z)(H9:zz m9 = (9^Z.of_nat (S N))%Z)(H6:zz d6 = (6*Z.of_nat (S N))%Z).
Variables (A A':pos) (V:vol6) (kc L kb:BigZ.t).
Theorem lien_thm : lien_ok P Sc Ko cz iM iD N0 n10 m90 d60 N n1 m9 d6 A A' V kc L kb = true -> 0<hr (fst (v_h0 V)) (snd (v_h0 V)) /\ exists (Nw:v4->v4->R->i5->R) (TT:R->R), contr Nw /\
 (forall z z' t, bx z -> bx z' -> Rabs t<=1 -> (forall i, Nw z z' t i = own z z' t i) -> passe mu (hr (fst (v_h0 V)) (snd (v_h0 V))) (v_k V) (carte P A z) (carte P A' z') (TT t)) /\
 (* reciproque : un vrai vol, de meme duree, entre deux points des boites est un point fixe *)
 (forall z z' t f d, bx z -> bx z' -> Rabs t<=1 -> 0<d -> sol mu f (-d) (TT t+d) -> f 0 = S6 mu (carte P A z) -> 0<TT t -> (forall i, arr (v_k V) (f (TT t)) i = cib (carte P A' z') i) -> forall i, Nw z z' t i = own z z' t i).
Proof. unfold lien_ok. destruct (vol_calc P Sc Ko cz iM iD N0 n10 m90 d60 N n1 m9 d6 A A' V) as [[[r0 M] Ms]|] eqn:E; [|discriminate]. rewrite !andb_true_iff. intros [[HC HI] [[[[[k1 k2] k3] k4] k5] k6]].
 destruct (vol_ok P Sc HS HP mu M0 Ko HKo cz Hcz iM iD N0 n10 m90 d60 Hn0 H90 H60 N n1 m9 d6 Hn H9 H6 A A' V r0 M Ms E) as [EA0 [LS0 [F [T0 [hf [hf0 [Tm [T00 [C0 [CX [CS [CA CE]]]]]]]]]]]].
 apply leb_le in k1,k2,k3,k6. change (zz 0%bigZ) with 0%Z in *. assert (EA: forall j, (0<=zz (ep A j)<=zz L)%Z). { intro j. split; auto. pose proof (et4_ok _ k4 j) as q. now apply leb_le in q. }
 assert (EA': forall j, (0<=zz (ep A' j)<=zz L)%Z). { intro j. pose proof (et4_ok _ k5 j) as q. rewrite andb_true_iff in q. destruct q as [q1 q2]. apply leb_le in q1,q2. auto. }
 set (cR := fun i k => IZR (zz (v_C V i k))/IZR (2^zz kc)). set (k := v_k V) in *. set (sg := sg6 V) in *. set (s0 := s0R P V) in *.
 set (res := fun z z' t i => arr k (F z (s0+t*sg)) i-cib (carte P A' z') i). set (Nw := fun z z' t i => own z z' t i-s5 (fun j => cR i j*res z z' t j)).
 pose proof (un0 P HP) as U. pose proof (p2z _ k1) as Kp. assert (u0: 0<IZR (2^(zz P+zz kc+zz L))) by (apply p2z; lia).
 (* ecart de N entre deux points *)
 assert (LIP: forall z z' t u u' s de, bx z -> bx z' -> Rabs t<=1 -> bx u -> bx u' -> Rabs s<=1 -> 0<=de -> (forall j, Rabs (z j-u j)<=de) -> (forall j, Rabs (z' j-u' j)<=de) -> Rabs (t-s)<=de -> forall i, Rabs (Nw z z' t i-Nw u u' s i)*IZR (2^(zz P+zz kc+zz L))<=IZR (zz (ligne P A A' V kc L M Ms i))*de).
 { intros z z' t u u' s de Hz Hz' Ht Hu Hu' Hs d0 D1 D2 D3 i. destruct (CX z u t Hz Hu Ht) as [T [HT ET]]. destruct (CS u t s Hu Ht Hs) as [Ts [HTs ETs]].
   pose proof (ligne_ok P Sc HP A A' V kc L k1 LS0 k6 EA EA' M Ms i T Ts (fun j => z j-u j) (fun j => z' j-u' j) (t-s) de HT HTs d0 D1 D2 D3) as Q.
   match type of Q with Rabs ?x*_<=_ => replace (Nw z z' t i-Nw u u' s i) with x; [exact Q|] end.
   assert (R1: forall j, res z z' t j-res u u' s j = s4 (fun l => T l j*(ta (ep A) l*(z l-u l)))+Ts j*(sg*(t-s))-s4 (fun l => IZR (zz (rg A' j l))/un*(ta (ep A') l*(z' l-u' l)))).
   { intro j. unfold res. specialize (ET j). specialize (ETs j). assert (CB: cib (carte P A' z') j-cib (carte P A' u') j = s4 (fun l => IZR (zz (rg A' j l))/un*(ta (ep A') l*(z' l-u' l)))). { destruct j; cbn [cib rg]; try apply carte_diff. unfold s4. change (zz 0%bigZ) with 0%Z. field. lra. } lra. }
   transitivity (own z z' t i-own u u' s i-s5 (fun j => cR i j*(res z z' t j-res u u' s j))); [|unfold Nw,s5; ring]. unfold s5. rewrite !R1. fold (cR i F1) (cR i F2) (cR i F3) (cR i F4) (cR i F5). unfold s4.
   destruct i; cbn [own dx dy d5]; change (zz 0%bigZ) with 0%Z; change (zz 1%bigZ) with 1%Z; fold sg; ring. }
 assert (CL: forall i, IZR (zz (ligne P A A' V kc L M Ms i))<=63/64*IZR (2^(zz P+zz kc+zz L)) /\ IZR (zz (ligne P A A' V kc L M Ms i))+IZR (zz (dev6 (v_C V i) 0 r0))*IZR (2^zz L)<=IZR (2^(zz P+zz kc+zz L))).
 { intro i. pose proof (et5_ok _ HC i) as q. cbv beta zeta in q. rewrite andb_true_iff in q. destruct q as [q1 q2]. apply leb_le in q1,q2. assert (L0: (0<=zz L)%Z) by (destruct (EA K1); lia).
   rewrite !BigZ.spec_mul,shl in q1 by (rewrite !BigZ.spec_add; lia). rewrite BigZ.spec_add,!shl in q2 by (rewrite ?BigZ.spec_add; lia). change (zz 1%bigZ) with 1%Z in *. change (zz 64%bigZ) with 64%Z in *. change (zz 63%bigZ) with 63%Z in *. rewrite Z.mul_1_l,!BigZ.spec_add in *.
   apply IZR_le in q1,q2. rewrite !mult_IZR in q1. rewrite plus_IZR,mult_IZR in q2. split; lra. }
 split. apply Tm. exists Nw,(fun t => T0+hf*(s0+t*sg)). split; [|split].
 - constructor.
   + intros z z' t u u' s de Hz Hz' Ht Hu Hu' Hs d0 D1 D2 D3 i. pose proof (LIP z z' t u u' s de Hz Hz' Ht Hu Hu' Hs d0 D1 D2 D3 i) as Q. destruct (CL i) as [c1 _]. apply Rmult_le_reg_r with (IZR (2^(zz P+zz kc+zz L))); auto. eapply Rle_trans; [exact Q|]. replace (63/64*de*IZR (2^(zz P+zz kc+zz L))) with (63/64*IZR (2^(zz P+zz kc+zz L))*de) by ring. now apply Rmult_le_compat_r.
   + intros z z' t Hz Hz' Ht i. assert (z0: Rabs 0<=1) by (rewrite Rabs_R0; lra). pose proof (LIP z z' t o4 o4 0 1 Hz Hz' Ht bx0 bx0 z0 Rle_0_1 ltac:(intro; unfold o4; rewrite Rminus_0_r; apply Hz) ltac:(intro; unfold o4; rewrite Rminus_0_r; apply Hz') ltac:(rewrite Rminus_0_r; exact Ht) i) as Q. destruct (CL i) as [_ c2].
     assert (R0: forall j, inb (res o4 o4 0 j) (r0 j)). { intro j. unfold res. rewrite Rmult_0_l,Rplus_0_r. replace (cib (carte P A' o4) j) with (cF P A' j). apply C0. destruct j; cbn [cib cF]; rewrite ?carte_o; reflexivity. }
     pose proof (dev6_ok P Sc HP kc k1 (v_C V i) 0 0 0%bigZ (res o4 o4 0) r0 R0 (Z.le_refl 0) eq_refl) as D. rewrite Z.add_0_r in D. change (IZR (2^0)) with 1 in D. rewrite Rinv_1,Rmult_1_r in D.
     assert (N00: Nw o4 o4 0 i = 0-s5 (fun j => cR i j*res o4 o4 0 j)). { unfold Nw. f_equal. destruct i; reflexivity. } fold (cR i) in D. change (Rabs (0-s5 (fun j => cR i j*res o4 o4 0 j))*IZR (2^(zz P+zz kc))<=IZR (zz (dev6 (v_C V i) 0 r0))) in D. rewrite <- N00 in D.
     assert (L0: (0<=zz L)%Z) by (destruct (EA K1); lia). pose proof (p2z _ L0) as pl. assert (EU: IZR (2^(zz P+zz kc+zz L)) = IZR (2^(zz P+zz kc))*IZR (2^zz L)) by (apply p2a; lia). apply (Rmult_le_compat_r (IZR (2^zz L))) in D; [|lra]. rewrite Rmult_assoc,<- EU in D.
     apply Rmult_le_reg_r with (IZR (2^(zz P+zz kc+zz L))); auto. rewrite Rmult_1_l. replace (Nw z z' t i) with ((Nw z z' t i-Nw o4 o4 0 i)+Nw o4 o4 0 i) by ring. eapply Rle_trans. apply Rmult_le_compat_r. lra. apply Rabs_triang. rewrite Rmult_plus_distr_r. lra.
 - intros z z' t Hz Hz' Ht Fx. assert (R0: forall i, res z z' t i = 0). { apply (inv_ok V kc kb k1 k2 HI (res z z' t)). intro i. pose proof (Fx i) as q. unfold Nw in q. change (s5 (fun j => cR i j*res z z' t j) = 0). lra. }
   destruct (CA z t Hz Ht) as [s0p [w1 [w2 [g0 [By Ar]]]]]. pose proof (R0 F5) as A0. unfold res in A0. cbn [arr cib] in A0. rewrite Rminus_0_r in A0. destruct (Ar A0) as [a1 a2]. assert (0<hf*(s0+t*sg)) by now apply Rmult_lt_0_compat.
   split; auto. split; auto. split; auto. exists (F z (s0+t*sg)). split. lra. split. lra. split; auto. split; auto. split; auto. intro i. pose proof (R0 i) as q. unfold res in q. lra.
 - cbv beta. intros z z' t f d Hz Hz' Ht d0 Sf f0 Tp Ar i. destruct (CE z t Hz Ht) as [g [e [e0 [Sg [g0 gT]]]]]. set (T := T0+hf*(s0+t*sg)) in *. set (r := Rmin d e). assert (rr0: 0<r /\ r<=d /\ r<=e) by (unfold r; split; [now apply Rmin_pos|split; [apply Rmin_l|apply Rmin_r]]).
   assert (EFG: f T = g T). { apply (unicite mu f g (-r) (T+r) 0). eapply sol_inc; [| |exact Sf]; lra. eapply sol_inc; [| |exact Sg]; lra. lra. now rewrite f0,g0. lra. }
   assert (R0: forall j, res z z' t j = 0). { intro j. unfold res. fold k in Ar. rewrite <- gT,<- EFG,Ar. ring. } unfold Nw. unfold s5. rewrite !R0. ring. Qed.
End L.
