(* Dans le passe, une danse suit K de plus en plus pres. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool. From Bignums Require Import BigZ. From Coquelicot Require Import Coquelicot.
Require Import Num Suite Reste Prog Pentes Calc CalcOk CalcOk2 Cartes Etape Etape2 Etape3 Lien LienOk LienOk2 LienOk3 Controle ControleOk ControleOk2 Cones Cones2 Phys Passage Passage2 Passage3 Passage5 Passage6 Noeuds Chaine Chemins Colle Etoile Unique Morceau Vie Retour Rythme Palin Manege.
Import ListNotations. Open Scope R_scope.
Section A.
Variables (l:list maillon) (kb:BigZ.t). Hypothesis HK:(0<=zz kb)%Z. Notation ro := (rho kb).
Variables (a:nat->(nat->(nat->R)->(nat->R)->R)*((nat->R)->R->list R)) (HO:outil l kb a).
Hypotheses (HB:forall i, (i<length l)%nat -> b14 (nth i l nul) = true) (TK:(saut l 0 1+saut l 1 2+saut l 2 3+saut l 3 4+saut l 4 5+saut l 5 6+saut l 6 7+saut l 7 0 = 1)%nat) (A0:arc l 0 = 0).
Variables (idx:nat->nat) (sn:nat->bool) (my:BigZ.t) (M T:nat).
Hypotheses (OJ:forall j, okj l idx sn my j = true) (OM:milieu l idx sn my = true) (M1:(1<=M)%nat) (H8:forall m, idx (M+m)%nat = (7-m mod 8)%nat) (S8:forall m, sz sn (M+m)%nat = sK (Nat.even (m/8))) (CT:compte l idx (M+7) = S T) (OT:Nat.odd T = true).
Notation eP := (eP idx sn my). Notation JP := (JP idx).
Lemma m8 h i : (i<8)%nat -> ((8*h+i) mod 8 = i /\ (8*h+i)/8 = h)%nat.
Proof. intro Hi. replace (8*h+i)%nat with (i+h*8)%nat by lia. rewrite Nat.mod_add,Nat.div_add,Nat.mod_small,Nat.div_small by lia. lia. Qed.
Lemma ih h i : (i<8)%nat -> idx (M+(8*h+i))%nat = (7-i)%nat. Proof. intro Hi. rewrite H8. now rewrite (proj1 (m8 h i Hi)). Qed.
Lemma compte_h h : compte l idx (M+7+8*h) = (S T+h)%nat.
Proof. induction h. now rewrite Nat.mul_0_r,Nat.add_0_r,CT,Nat.add_0_r. replace (M+7+8*S h)%nat with (S (S (S (S (S (S (S (S (M+7+8*h)))))))))%nat by lia. cbn [compte]. rewrite IHh.
 replace (idx (S (S (S (S (S (S (S (S (M+7+8*h)))))))))) with 0%nat by (replace (S (S (S (S (S (S (S (S (M+7+8*h)))))))))%nat with (M+(8*(h+1)+7))%nat by lia; rewrite ih; lia).
 replace (idx (S (S (S (S (S (S (S (M+7+8*h))))))))) with 1%nat by (replace (S (S (S (S (S (S (S (M+7+8*h))))))))%nat with (M+(8*(h+1)+6))%nat by lia; rewrite ih; lia).
 replace (idx (S (S (S (S (S (S (M+7+8*h)))))))) with 2%nat by (replace (S (S (S (S (S (S (M+7+8*h)))))))%nat with (M+(8*(h+1)+5))%nat by lia; rewrite ih; lia).
 replace (idx (S (S (S (S (S (M+7+8*h))))))) with 3%nat by (replace (S (S (S (S (S (M+7+8*h))))))%nat with (M+(8*(h+1)+4))%nat by lia; rewrite ih; lia).
 replace (idx (S (S (S (S (M+7+8*h)))))) with 4%nat by (replace (S (S (S (S (M+7+8*h)))))%nat with (M+(8*(h+1)+3))%nat by lia; rewrite ih; lia).
 replace (idx (S (S (S (M+7+8*h))))) with 5%nat by (replace (S (S (S (M+7+8*h))))%nat with (M+(8*(h+1)+2))%nat by lia; rewrite ih; lia).
 replace (idx (S (S (M+7+8*h)))) with 6%nat by (replace (S (S (M+7+8*h)))%nat with (M+(8*(h+1)+1))%nat by lia; rewrite ih; lia).
 replace (idx (S (M+7+8*h))) with 7%nat by (replace (S (M+7+8*h))%nat with (M+(8*(h+1)+0))%nat by lia; rewrite ih; lia).
 replace (idx (M+7+8*h)) with 0%nat by (replace (M+7+8*h)%nat with (M+(8*h+7))%nat by lia; rewrite ih; lia). lia. Qed.
Lemma tpP h : tp l eP 0 (-Z.of_nat (M+8*S h))%Z = -(2*PI*INR (T+S h)).
Proof. replace (M+8*S h)%nat with (S (M+7+8*h)) by lia. rewrite (tp_arc l HB idx sn my OJ OM). rewrite compte_h. replace (M+7+8*h)%nat with (M+(8*h+7))%nat by lia. rewrite ih by lia. cbn [Nat.sub]. rewrite A0. replace (S T+h)%nat with (T+S h)%nat by lia. ring. Qed.
Variables (XP XK:Z->nat->R) (qP qK:R->nat->R).
Hypotheses (SP:suivi kb a eP JP XP) (SKK:suivi kb a eK JK XK) (QP:forall k r, (r<4)%nat -> qP (tp l eP 0 k) r = debut l (eP k) (XP k) r) (QK:forall k r, (r<4)%nat -> qK (tp l eK 0 k) r = debut l (eK k) (XK k) r)
 (TKm:forall m, tp l eK 0 (8*m)%Z = 2*PI*IZR m) (RP:regle l eP JP) (RK:regle l eK JK).
Lemma proches h i : (i<4)%nat -> Rabs (XP (-Z.of_nat (M+8*S h))%Z i-XK (8*(-Z.of_nat (T+S h)))%Z i)<=(63/64)^h*(2*ro).
Proof. intro Hi. set (d:=(Z.of_nat M-8*Z.of_nat T)%Z). pose proof (decal kb a d eK JK XK SKK) as D.
 assert (RD: regle l (fun k => eK (k+d)%Z) (fun k => JK (k+d)%Z)) by (intro k; apply RK).
 pose proof (queue l kb HK a HO eP JP _ _ XP _ (-Z.of_nat M)%Z RP RD SP D) as Q. replace (8*(-Z.of_nat (T+S h)))%Z with (-Z.of_nat (M+8*S h)+d)%Z by (unfold d; lia). apply Q; [|lia|exact Hi].
 intros k Hk. set (m:=Z.to_nat (-1-k-Z.of_nat M)). assert (E1: idx (Z.to_nat (-1-k)) = ik (k+d)). { replace (Z.to_nat (-1-k)) with (M+m)%nat by lia. rewrite H8. replace (k+d)%Z with (-1-(Z.of_nat m+Z.of_nat T*8))%Z by (unfold d; lia). rewrite ik_o. f_equal. unfold ik. rewrite Z.mod_add by lia. rewrite <- (Nat2Z.id (m mod 8)). f_equal. now rewrite Nat2Z.inj_mod. }
 unfold Palin.eP. destruct (Z_lt_dec k 0); [|lia]. unfold arz,eK. cbn [num ret]. split; [exact E1|]. split; [reflexivity|]. intro i'. unfold Palin.JP,JK,jj,jK. destruct (Z_lt_dec k (-1)); [|lia]. replace (S (Z.to_nat (-2-k))) with (Z.to_nat (-1-k)) by lia. now rewrite E1. Qed.
Theorem rapproche r : (r<4)%nat -> is_lim_seq (fun n => qP (-(2*PI*INR n)) r-qK (-(2*PI*INR n)) r) 0.
Proof. intro Hr. pose proof (ro0 kb HK) as R0. set (F:=mF (nth 0 l nul)). set (C:=2*ro*(Rabs (vr (cB F 0 r))+Rabs (vr (cB F 1 r))+Rabs (vr (cB F 2 r))+Rabs (vr (cB F 3 r)))).
 assert (B: forall h, Rabs (qP (-(2*PI*INR (T+S h))) r-qK (-(2*PI*INR (T+S h))) r)<=C*(63/64)^h).
 { intro h. rewrite <- tpP at 1. rewrite QP by exact Hr. replace (-(2*PI*INR (T+S h))) with (tp l eK 0 (8*(-Z.of_nat (T+S h)))%Z) by (rewrite TKm,opp_IZR,<- INR_IZR_INZ; ring). rewrite QK by exact Hr.
   set (x:=XP (-Z.of_nat (M+8*S h))%Z). set (y:=XK (8*(-Z.of_nat (T+S h)))%Z). assert (P: forall i, (i<4)%nat -> Rabs (x i-y i)<=(63/64)^h*(2*ro)) by (intros i Hi; now apply proches).
   assert (EE: eP (-Z.of_nat (M+8*S h))%Z = eK (8*(-Z.of_nat (T+S h)))%Z). { unfold Palin.eP. destruct (Z_lt_dec (-Z.of_nat (M+8*S h)) 0); [|lia]. replace (Z.to_nat (-1- -Z.of_nat (M+8*S h))) with (M+(8*h+7))%nat by lia. rewrite ih,S8,(proj2 (m8 h 7 ltac:(lia))) by lia. unfold eK. replace (8*(-Z.of_nat (T+S h)))%Z with (0+(-Z.of_nat (T+S h))*8)%Z by lia. destruct (mod8 (-Z.of_nat (T+S h)) 0 ltac:(lia)) as [W1 W2]. unfold ik. rewrite W1,W2. change (Z.to_nat 0) with 0%nat. replace (7-7)%nat with 0%nat by lia.
     assert (EV: Z.even (-Z.of_nat (T+S h)) = Nat.even h). { rewrite Z.even_opp. rewrite <- (Nat2Z.id h) at 2. replace (Z.of_nat (T+S h)) with (Z.of_nat T+1+Z.of_nat h)%Z by lia. rewrite !Z.even_add. rewrite Nat2Z.id. assert (ET: Z.even (Z.of_nat T) = false). { rewrite <- Z.negb_odd. unfold Nat.odd in OT. destruct (Z.odd (Z.of_nat T)) eqn:O; auto. exfalso. rewrite <- Z.negb_even in O. apply negb_false_iff in O. apply Z.even_spec in O. destruct O as [u Hu]. assert (Nat.even T = true) by (apply Nat.even_spec; exists (Z.to_nat u); lia). rewrite H in OT. discriminate. }
       rewrite ET. cbn. destruct (Z.even (Z.of_nat h)) eqn:O; symmetry. apply Z.even_spec in O. destruct O as [u Hu]. apply Nat.even_spec. exists (Z.to_nat u). lia. destruct (Nat.even h) eqn:O2; auto. exfalso. apply Nat.even_spec in O2. destruct O2 as [u Hu]. assert (Z.even (Z.of_nat h) = true) by (apply Z.even_spec; exists (Z.of_nat u); lia). congruence. }
     now rewrite EV. }
   rewrite EE. assert (NK: num (eK (8*(-Z.of_nat (T+S h)))%Z) = 0%nat). { unfold eK. cbn [num arz]. unfold ik. replace (8*(-Z.of_nat (T+S h)))%Z with (0+(-Z.of_nat (T+S h))*8)%Z by lia. now rewrite (proj1 (mod8 (-Z.of_nat (T+S h)) 0 ltac:(lia))). }
   set (e:=eK (8*(-Z.of_nat (T+S h)))%Z) in *. assert (RE: ret e = false) by reflexivity. unfold debut,lien_. rewrite RE,NK. fold F.
   assert (SG: Rabs (signe e r) = 1). { unfold signe. rewrite RE. destruct (signesK (8*(-Z.of_nat (T+S h)))%Z) as [S1 S2]. fold e in S1,S2. assert (G: forall u, un u -> Rabs (u*1) = 1) by (intros u [-> | ->]; rewrite Rmult_1_r; unfold Rabs; destruct (Rcase_abs _); lra). destruct r as [|[|[|r]]]; now apply G. }
   replace (signe e r*pt F x r-signe e r*pt F y r) with (signe e r*((x 0%nat-y 0%nat)*vr (cB F 0 r)+(x 1%nat-y 1%nat)*vr (cB F 1 r)+(x 2%nat-y 2%nat)*vr (cB F 2 r)+(x 3%nat-y 3%nat)*vr (cB F 3 r))) by (unfold pt; ring). rewrite Rabs_mult,SG,Rmult_1_l.
   assert (Z: forall i, (i<4)%nat -> Rabs ((x i-y i)*vr (cB F i r))<=(63/64)^h*(2*ro)*Rabs (vr (cB F i r))) by (intros i Hi; rewrite Rabs_mult; apply Rmult_le_compat_r; [apply Rabs_pos|now apply P]).
   pose proof (Z 0%nat ltac:(lia)). pose proof (Z 1%nat ltac:(lia)). pose proof (Z 2%nat ltac:(lia)). pose proof (Z 3%nat ltac:(lia)). eapply Rle_trans. eapply Rle_trans. apply Rabs_triang. apply Rplus_le_compat_r. eapply Rle_trans. apply Rabs_triang. apply Rplus_le_compat_r. apply Rabs_triang.
   unfold C. replace (2*ro*(Rabs (vr (cB F 0 r))+Rabs (vr (cB F 1 r))+Rabs (vr (cB F 2 r))+Rabs (vr (cB F 3 r)))*(63/64)^h) with ((63/64)^h*(2*ro)*Rabs (vr (cB F 0 r))+(63/64)^h*(2*ro)*Rabs (vr (cB F 1 r))+(63/64)^h*(2*ro)*Rabs (vr (cB F 2 r))+(63/64)^h*(2*ro)*Rabs (vr (cB F 3 r))) by ring. lra. }
 apply (is_lim_seq_incr_n _ (T+1)). apply is_lim_seq_abs_0. assert (G: is_lim_seq (fun h => C*(63/64)^h) 0). { replace (Finite 0) with (Rbar_mult C 0) by (cbn; f_equal; ring). apply is_lim_seq_scal_l. apply is_lim_seq_geom. rewrite Rabs_pos_eq; lra. }
 apply (is_lim_seq_le_le (fun _ => 0) _ (fun h => C*(63/64)^h)); [|apply is_lim_seq_const|exact G]. intro h. split. apply Rabs_pos. replace (h+(T+1))%nat with (T+S h)%nat by lia. apply B. Qed.
End A.
