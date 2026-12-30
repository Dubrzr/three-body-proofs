(* La contraction, pour une lecture quelconque AR de l'etat d'arrivee. Repris de Appli6. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool FunctionalExtensionality. From Bignums Require Import BigZ. From Coquelicot Require Import Coquelicot.
Require Import Num Suite Flot Code Jets Pente DJets Majo Arc Valeur Passes Etat Point Bouts BoutsOk FinOk Code6 Depart6 Vol6 Fam6 Lien6 Contr6 Appli6.
Import ListNotations. Open Scope R_scope.
Section L.
Variables P Sc : BigZ.t. Hypotheses (HS:(zz Sc = zz P-24)%Z)(HP:(40<=zz P)%Z).
Notation inb := (inb P Sc). Notation un := (un P).
Variables (A A':pos) (V:vol6) (kc L kb:BigZ.t).
Definition cRE (i k:i5) := IZR (zz (v_C V i k))/IZR (2^zz kc).
Definition NwE (AR:v4->R->i5->R) (z z':v4) (t:R) (i:i5) := own z z' t i-s5 (fun j => cRE i j*(AR z (s0R P V+t*sg6 V) j-cib (carte P A' z') j)).
Theorem contracte_gen (AR:v4->R->i5->R) r0 M Ms : contracte P A A' V kc L r0 M Ms = true -> inversible V kc kb = true ->
 (BigZ.leb 0 kc && BigZ.leb 0 kb && BigZ.leb 0 L && et4 (fun j => BigZ.leb (ep A j) L) && et4 (fun j => BigZ.leb 0 (ep A' j) && BigZ.leb (ep A' j) L) && BigZ.leb (v_ls V) L) = true ->
 (forall j, (0<=zz (ep A j))%Z) -> (0<=zz (v_ls V))%Z ->
 (forall i, inb (AR o4 (s0R P V) i-cF P A' i) (r0 i)) ->
 (forall z z' t, bx z -> bx z' -> Rabs t<=1 -> exists T:i4->i5->R, (forall j i, inb (T j i) (M j i)) /\ forall i, AR z (s0R P V+t*sg6 V) i-AR z' (s0R P V+t*sg6 V) i = s4 (fun j => T j i*(ta (ep A) j*(z j-z' j)))) ->
 (forall z t t', bx z -> Rabs t<=1 -> Rabs t'<=1 -> exists Ts:i5->R, (forall i, inb (Ts i) (Ms i)) /\ forall i, AR z (s0R P V+t*sg6 V) i-AR z (s0R P V+t'*sg6 V) i = Ts i*(sg6 V*(t-t'))) ->
 contr (NwE AR) /\ forall z z' t, bx z -> bx z' -> Rabs t<=1 -> (forall i, NwE AR z z' t i = own z z' t i) -> forall i, AR z (s0R P V+t*sg6 V) i = cib (carte P A' z') i.
Proof. intros HC HI KK EA0 LS0 C0 CX CS. rewrite !andb_true_iff in KK. destruct KK as [[[[[k1 k2] k3] k4] k5] k6].
 apply leb_le in k1,k2,k3,k6. change (zz 0%bigZ) with 0%Z in *. assert (EA: forall j, (0<=zz (ep A j)<=zz L)%Z). { intro j. split; auto. pose proof (et4_ok _ k4 j) as q. now apply leb_le in q. }
 assert (EA': forall j, (0<=zz (ep A' j)<=zz L)%Z). { intro j. pose proof (et4_ok _ k5 j) as q. rewrite andb_true_iff in q. destruct q as [q1 q2]. apply leb_le in q1,q2. auto. }
 set (cR := fun i k => IZR (zz (v_C V i k))/IZR (2^zz kc)). set (sg := sg6 V) in *. set (s0 := s0R P V) in *.
 set (res := fun z z' t i => AR z (s0+t*sg) i-cib (carte P A' z') i). set (Nw := fun z z' t i => own z z' t i-s5 (fun j => cR i j*res z z' t j)).
 change (NwE AR) with Nw. pose proof (un0 P HP) as U. pose proof (p2z _ k1) as Kp. assert (u0: 0<IZR (2^(zz P+zz kc+zz L))) by (apply p2z; lia).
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
 split.
 - constructor.
   + intros z z' t u u' s de Hz Hz' Ht Hu Hu' Hs d0 D1 D2 D3 i. pose proof (LIP z z' t u u' s de Hz Hz' Ht Hu Hu' Hs d0 D1 D2 D3 i) as Q. destruct (CL i) as [c1 _]. apply Rmult_le_reg_r with (IZR (2^(zz P+zz kc+zz L))); auto. eapply Rle_trans; [exact Q|]. replace (63/64*de*IZR (2^(zz P+zz kc+zz L))) with (63/64*IZR (2^(zz P+zz kc+zz L))*de) by ring. now apply Rmult_le_compat_r.
   + intros z z' t Hz Hz' Ht i. assert (z0: Rabs 0<=1) by (rewrite Rabs_R0; lra). pose proof (LIP z z' t o4 o4 0 1 Hz Hz' Ht bx0 bx0 z0 Rle_0_1 ltac:(intro; unfold o4; rewrite Rminus_0_r; apply Hz) ltac:(intro; unfold o4; rewrite Rminus_0_r; apply Hz') ltac:(rewrite Rminus_0_r; exact Ht) i) as Q. destruct (CL i) as [_ c2].
     assert (R0: forall j, inb (res o4 o4 0 j) (r0 j)). { intro j. unfold res. rewrite Rmult_0_l,Rplus_0_r. replace (cib (carte P A' o4) j) with (cF P A' j). apply C0. destruct j; cbn [cib cF]; rewrite ?carte_o; reflexivity. }
     pose proof (dev6_ok P Sc HP kc k1 (v_C V i) 0 0 0%bigZ (res o4 o4 0) r0 R0 (Z.le_refl 0) eq_refl) as D. rewrite Z.add_0_r in D. change (IZR (2^0)) with 1 in D. rewrite Rinv_1,Rmult_1_r in D.
     assert (N00: Nw o4 o4 0 i = 0-s5 (fun j => cR i j*res o4 o4 0 j)). { unfold Nw. f_equal. destruct i; reflexivity. } fold (cR i) in D. change (Rabs (0-s5 (fun j => cR i j*res o4 o4 0 j))*IZR (2^(zz P+zz kc))<=IZR (zz (dev6 (v_C V i) 0 r0))) in D. rewrite <- N00 in D.
     assert (L0: (0<=zz L)%Z) by (destruct (EA K1); lia). pose proof (p2z _ L0) as pl. assert (EU: IZR (2^(zz P+zz kc+zz L)) = IZR (2^(zz P+zz kc))*IZR (2^zz L)) by (apply p2a; lia). apply (Rmult_le_compat_r (IZR (2^zz L))) in D; [|lra]. rewrite Rmult_assoc,<- EU in D.
     apply Rmult_le_reg_r with (IZR (2^(zz P+zz kc+zz L))); auto. rewrite Rmult_1_l. replace (Nw z z' t i) with ((Nw z z' t i-Nw o4 o4 0 i)+Nw o4 o4 0 i) by ring. eapply Rle_trans. apply Rmult_le_compat_r. lra. apply Rabs_triang. rewrite Rmult_plus_distr_r. lra.
 - intros z z' t Hz Hz' Ht Fx. assert (R0: forall i, res z z' t i = 0). { apply (inv_ok V kc kb k1 k2 HI (res z z' t)). intro i. pose proof (Fx i) as q. change (Nw z z' t i = own z z' t i) in q. unfold Nw in q. change (s5 (fun j => cR i j*res z z' t j) = 0). lra. }
   intro i. pose proof (R0 i) as q. unfold res in q. lra. Qed.
End L.
