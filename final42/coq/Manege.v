(* L'orbite K : huit liens parcourus sans fin. K(E+2PI) = -K(E), et K(-E) est l'image de K(E). *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool. From Bignums Require Import BigZ. From Coquelicot Require Import Coquelicot.
Require Import Num Suite Reste Prog Pentes Calc CalcOk CalcOk2 Cartes Etape Etape2 Etape3 Lien LienOk LienOk2 LienOk3 Controle ControleOk ControleOk2 Cones Cones2 Phys Passage Passage2 Passage3 Passage5 Passage6 Noeuds Chaine Chemins Colle Etoile Unique Morceau Vie Retour Rythme Palin.
Import ListNotations. Open Scope R_scope.
Section Dec.
Variables (kb:BigZ.t) (a:nat->(nat->(nat->R)->(nat->R)->R)*((nat->R)->R->list R)).
Lemma decal d e J X : suivi kb a e J X -> suivi kb a (fun k => e (k+d)%Z) (fun k => J (k+d)%Z) (fun k => X (k+d)%Z).
Proof. intros [B F]. split. intro k. apply B. intros k i Hi. pose proof (F (k+d)%Z i Hi) as K. replace (k+1+d)%Z with (k+d+1)%Z by lia. exact K. Qed.
Lemma suivi_e e J e' J' X : (forall k, num (e k) = num (e' k) /\ ret (e k) = ret (e' k) /\ forall i, J k i = J' k i) -> suivi kb a e J X -> suivi kb a e' J' X.
Proof. intros S [B F]. split; [exact B|]. intros k i Hi. destruct (S k) as (S1&S2&S3). rewrite <- (F k i Hi). unfold NN,N0. rewrite S1,S2,S3. assert (Q: J k = J' k) by (apply FunctionalExtensionality.functional_extensionality; exact S3). now rewrite Q. Qed.
End Dec.
Definition sK (b:bool) : BigZ.t := if b then 1%bigZ else (-1)%bigZ.
Definition suiv (i:nat) := if Nat.eqb i 7 then 0%nat else S i.
Definition jK (i:nat) := if Nat.eqb i 7 then Jm else J1.
Definition ik (k:Z) := Z.to_nat (k mod 8).
Lemma ik_lt k : (ik k<8)%nat. Proof. unfold ik. pose proof (Z.mod_pos_bound k 8 ltac:(lia)). lia. Qed.
Lemma dec8 k : exists q m, (0<=m<8)%Z /\ k = (m+q*8)%Z /\ (k mod 8 = m)%Z /\ (k/8 = q)%Z.
Proof. exists (k/8)%Z,(k mod 8)%Z. pose proof (Z.mod_pos_bound k 8 ltac:(lia)). pose proof (Z.div_mod k 8 ltac:(lia)). repeat split; lia. Qed.
Lemma mod8 q m : (0<=m<8)%Z -> ((m+q*8) mod 8 = m /\ (m+q*8)/8 = q)%Z.
Proof. intro H. rewrite Z.mod_add,Z.div_add,Z.mod_small,Z.div_small by lia. lia. Qed.
Lemma ik_s k : ik (k+1) = suiv (ik k) /\ Z.even ((k+1)/8) = if Nat.eqb (ik k) 7 then negb (Z.even (k/8)) else Z.even (k/8).
Proof. destruct (dec8 k) as (q&m&Hm&E&E1&E2). unfold ik,suiv. rewrite E1,E2. destruct (Z.eq_dec m 7) as [->|N].
 - replace (k+1)%Z with (0+(q+1)*8)%Z by lia. destruct (mod8 (q+1) 0 ltac:(lia)) as [A B]. rewrite A,B. cbn [Nat.eqb]. split; [reflexivity|]. change (Z.to_nat 7) with 7%nat. cbn [Nat.eqb]. rewrite Z.even_add. now destruct (Z.even q).
 - replace (k+1)%Z with ((m+1)+q*8)%Z by lia. destruct (mod8 q (m+1) ltac:(lia)) as [A B]. rewrite A,B. destruct (Nat.eqb_spec (Z.to_nat m) 7); [lia|]. split; [lia|reflexivity]. Qed.
Lemma ik_o k : ik (-1-k) = (7-ik k)%nat.
Proof. destruct (dec8 k) as (q&m&Hm&E&E1&_). unfold ik. rewrite E1. replace (-1-k)%Z with ((7-m)+(-q-1)*8)%Z by lia. destruct (mod8 (-q-1) (7-m) ltac:(lia)) as [A _]. rewrite A. lia. Qed.
Lemma ik_m k : (ik k = 0%nat /\ ik (-k) = 0%nat /\ Z.even ((-k)/8) = Z.even (k/8)) \/ ((1<=ik k)%nat /\ ik (-k) = (8-ik k)%nat /\ Z.even ((-k)/8) = negb (Z.even (k/8))).
Proof. destruct (dec8 k) as (q&m&Hm&E&E1&E2). unfold ik. rewrite E1,E2. destruct (Z.eq_dec m 0) as [->|N]; [left|right].
 - replace (-k)%Z with (0+(-q)*8)%Z by lia. destruct (mod8 (-q) 0 ltac:(lia)) as [A B]. rewrite A,B. repeat split; auto. apply Z.even_opp.
 - replace (-k)%Z with ((8-m)+(-q-1)*8)%Z by lia. destruct (mod8 (-q-1) (8-m) ltac:(lia)) as [A B]. rewrite A,B. repeat split; try lia. replace (-q-1)%Z with (-(q+1))%Z by lia. rewrite Z.even_opp,Z.even_add. now destruct (Z.even q). Qed.
Section K.
Variables (l:list maillon) (kb:BigZ.t). Hypothesis HK:(0<=zz kb)%Z. Notation ro := (rho kb).
Variables (a:nat->(nat->(nat->R)->(nat->R)->R)*((nat->R)->R->list R)) (HO:outil l kb a).
Hypotheses (HT:forall i, (i<length l)%nat -> 0<duree (mm l i)) (HB:forall i, (i<length l)%nat -> b14 (nth i l nul) = true) (LK:(8<=length l)%nat).
Definition nd (i:nat) := mF (nth i l nul).
Definition okK (i:nat) := raccb l i 1 1 false (suiv i) (sK (negb (Nat.eqb i 7))) (sK (negb (Nat.eqb i 7))) false (jK i) && raccb l i (-1)%bigZ (-1)%bigZ false (suiv i) (sK (Nat.eqb i 7)) (sK (Nat.eqb i 7)) false (jK i) && rythb l i false (suiv i) false.
(* image dans le miroir : le noeud 8-i se deduit du noeud i, a un decalage p/q pres *)
Definition gm (r:nat) : BigZ.t := match r with 0%nat | 3%nat => 1%bigZ | _ => (-1)%bigZ end.
Definition mirb (i:nat) (d:list BigZ.t*BigZ.t) : bool := let (p,q) := d in BigZ.ltb 0%bigZ q && tout4 (fun j => BigZ.leb (BigZ.shiftl (BigZ.abs (nth j p 0%bigZ)) (6+kb)%bigZ) q) &&
 tout4 (fun r => eqz (-(gm r*cc (nd (8-i)) r*q))%bigZ (cc (nd i) r*q+(bb (nd i) 0 r*nth 0 p 0+bb (nd i) 1 r*nth 1 p 0+bb (nd i) 2 r*nth 2 p 0+bb (nd i) 3 r*nth 3 p 0))%bigZ && tout4 (fun j => eqz (-(gm r*bb (nd (8-i)) (3-j) r))%bigZ (Jm j*bb (nd i) j r)%bigZ)).
Definition mir0 : bool := tout4 (fun r => eqz (gm r*cc (nd 0) r)%bigZ (cc (nd 0) r) && tout4 (fun j => eqz (gm r*bb (nd 0) (3-j) r)%bigZ (bb (nd 0) j r))).
Variable dl : list (list BigZ.t*BigZ.t).
Definition dn (i:nat) := nth (i-1) dl ([],0%bigZ).
Hypotheses (OK:forall i, (i<8)%nat -> okK i = true) (DK:eqz (mW (nth 0 l nul)) 0%bigZ && mI (nth 0 l nul) = true) (TK:(saut l 0 1+saut l 1 2+saut l 2 3+saut l 3 4+saut l 4 5+saut l 5 6+saut l 6 7+saut l 7 0 = 1)%nat)
 (SK:forall i, (i<8)%nat -> eqz (mW (nth (7-i) l nul)) (-fz (nth i l nul))%bigZ && eqz (fz (nth (7-i) l nul)) (-mW (nth i l nul))%bigZ = true) (M0:mir0 = true) (MI:forall i, (1<=i<8)%nat -> mirb i (dn i) = true).
Definition eK (k:Z) := arz (ik k) (sK (Z.even (k/8))) (sK (Z.even (k/8))) false.
Definition JK (k:Z) (i:nat) : R := IZR (zz (jK (ik k) i)).
Lemma okK_e i : (i<8)%nat -> raccb l i 1 1 false (suiv i) (sK (negb (Nat.eqb i 7))) (sK (negb (Nat.eqb i 7))) false (jK i) = true /\ raccb l i (-1)%bigZ (-1)%bigZ false (suiv i) (sK (Nat.eqb i 7)) (sK (Nat.eqb i 7)) false (jK i) = true /\ rythb l i false (suiv i) false = true.
Proof. intro Hi. pose proof (OK i Hi) as H. unfold okK in H. apply andb_prop in H as [H H3]. apply andb_prop in H as [H1 H2]. repeat split; assumption. Qed.
Lemma ikl k : (ik k<length l)%nat. Proof. pose proof (ik_lt k). lia. Qed.
Lemma regleK : regle l eK JK.
Proof. intro k. split. apply ikl. unfold JK,jK. destruct (Nat.eqb _ _); [apply Jm_pm|apply J1_pm]. Qed.
Lemma cheminK : chemin l eK JK.
Proof. intro k. destruct (regleK k) as [H1 H2]. split; [exact H1|]. split; [exact H2|]. intros x r Hr. destruct (okK_e (ik k) (ik_lt k)) as (R1&R2&_). destruct (ik_s k) as [E1 E2]. unfold eK. rewrite E1,E2. destruct (Z.even (k/8)); cbn [negb].
 - replace (if Nat.eqb (ik k) 7 then false else true) with (negb (Nat.eqb (ik k) 7)) by (now destruct (Nat.eqb (ik k) 7)). exact (raccb_ok l _ _ _ _ _ _ _ _ _ R1 x r Hr).
 - replace (if Nat.eqb (ik k) 7 then true else false) with (Nat.eqb (ik k) 7) by (now destruct (Nat.eqb (ik k) 7)). exact (raccb_ok l _ _ _ _ _ _ _ _ _ R2 x r Hr). Qed.
Lemma sK_un b : un (IZR (zz (sK b))). Proof. destruct b; [left|right]; reflexivity. Qed.
Lemma signesK : signes_ eK. Proof. intro k. split; apply sK_un. Qed.
Lemma rythmeK : rythme l eK.
Proof. intro k. unfold eK. rewrite (proj1 (ik_s k)). apply rythb_ok. apply HB,ikl. apply HB. rewrite <- (proj1 (ik_s k)). apply ikl. apply (okK_e (ik k) (ik_lt k)). Qed.
Lemma dk : mW (nth 0 l nul) = mW (nth 0 l nul) /\ vr (mW (nth 0 l nul)) = 0 /\ mI (nth 0 l nul) = true.
Proof. apply andb_prop in DK as [A B]. repeat split; auto. rewrite (vrz _ _ (eqz_ok _ _ A)). unfold vr. change (zz 0%bigZ) with 0%Z. unfold Rdiv. ring. Qed.
Lemma arc0 : arc l 0 = 0. Proof. destruct dk as (_&A&B). unfold arc. rewrite A,B,atan_0. cbn [ph]. ring. Qed.
Lemma phaseK : meme 0 (deb l (eK 0)).
Proof. destruct dk as (_&A&B). unfold deb,debph,eK,Wk,Ik,mm. change (ik 0) with 0%nat. cbn [ret num arz]. rewrite A,B,atan_0. cbn [ph]. replace (2*0+0) with 0 by ring. split; reflexivity. Qed.
(* un tour dure 2PI *)
Lemma laK k : laps l (eK k) = arc l (suiv (ik k))-arc l (ik k)+2*PI*INR (saut l (ik k) (suiv (ik k))).
Proof. unfold eK. apply arc_s. apply HB,ikl. apply (okK_e (ik k) (ik_lt k)). Qed.
Lemma tour m : tp l eK 0 (8*m+8)%Z = tp l eK 0 (8*m)%Z+2*PI.
Proof. assert (I: forall i, (0<=i<8)%Z -> ik (8*m+i) = Z.to_nat i). { intros i Hi. unfold ik. replace (8*m+i)%Z with (i+m*8)%Z by lia. now rewrite (proj1 (mod8 m i Hi)). }
 assert (T: forall i, (0<=i<8)%Z -> tp l eK 0 (8*m+(i+1))%Z = tp l eK 0 (8*m+i)%Z+(arc l (suiv (Z.to_nat i))-arc l (Z.to_nat i)+2*PI*INR (saut l (Z.to_nat i) (suiv (Z.to_nat i))))). { intros i Hi. replace (8*m+(i+1))%Z with (8*m+i+1)%Z by lia. rewrite tp_s,laK. now rewrite I. }
 pose proof (T 0%Z ltac:(lia)) as T0. pose proof (T 1%Z ltac:(lia)) as T1. pose proof (T 2%Z ltac:(lia)) as T2. pose proof (T 3%Z ltac:(lia)) as T3. pose proof (T 4%Z ltac:(lia)) as T4. pose proof (T 5%Z ltac:(lia)) as T5. pose proof (T 6%Z ltac:(lia)) as T6. pose proof (T 7%Z ltac:(lia)) as T7. clear T.
 change (0+1)%Z with 1%Z in *. change (1+1)%Z with 2%Z in *. change (2+1)%Z with 3%Z in *. change (3+1)%Z with 4%Z in *. change (4+1)%Z with 5%Z in *. change (5+1)%Z with 6%Z in *. change (6+1)%Z with 7%Z in *. change (7+1)%Z with 8%Z in *. rewrite Z.add_0_r in T0.
 change (Z.to_nat 0) with 0%nat in *. change (Z.to_nat 1) with 1%nat in *. change (Z.to_nat 2) with 2%nat in *. change (Z.to_nat 3) with 3%nat in *. change (Z.to_nat 4) with 4%nat in *. change (Z.to_nat 5) with 5%nat in *. change (Z.to_nat 6) with 6%nat in *. change (Z.to_nat 7) with 7%nat in *.
 change (suiv 0) with 1%nat in *. change (suiv 1) with 2%nat in *. change (suiv 2) with 3%nat in *. change (suiv 3) with 4%nat in *. change (suiv 4) with 5%nat in *. change (suiv 5) with 6%nat in *. change (suiv 6) with 7%nat in *. change (suiv 7) with 0%nat in *.
 pose proof (f_equal INR TK) as S. rewrite !plus_INR in S. cbn [INR] in S. assert (S': 2*PI*(INR (saut l 0 1)+INR (saut l 1 2)+INR (saut l 2 3)+INR (saut l 3 4)+INR (saut l 4 5)+INR (saut l 5 6)+INR (saut l 6 7)+INR (saut l 7 0)) = 2*PI) by (rewrite S; ring). lra. Qed.
Lemma tpK m : tp l eK 0 (8*m)%Z = 2*PI*IZR m.
Proof. assert (A: forall n, tp l eK 0 (8*Z.of_nat n)%Z = 2*PI*IZR (Z.of_nat n)). { induction n. change (8*Z.of_nat 0)%Z with 0%Z. rewrite tp0. cbn. ring. replace (8*Z.of_nat (S n))%Z with (8*Z.of_nat n+8)%Z by lia. rewrite tour,IHn. replace (Z.of_nat (S n)) with (Z.of_nat n+1)%Z by lia. rewrite plus_IZR. ring. }
 assert (B: forall n, tp l eK 0 (8*(-Z.of_nat n))%Z = 2*PI*IZR (-Z.of_nat n)). { induction n. change (8*(-Z.of_nat 0))%Z with 0%Z. rewrite tp0. cbn. ring. pose proof (tour (-Z.of_nat (S n))) as T. replace (8*(-Z.of_nat (S n))+8)%Z with (8*(-Z.of_nat n))%Z in T by lia. rewrite IHn in T. replace (-Z.of_nat (S n))%Z with (-Z.of_nat n-1)%Z in * by lia. rewrite minus_IZR in *. lra. }
 destruct (Z_lt_dec m 0). replace m with (-Z.of_nat (Z.to_nat (-m)))%Z by lia. apply B. replace m with (Z.of_nat (Z.to_nat m)) by lia. apply A. Qed.
Lemma laps_o k : laps l (eK (-1-k)) = laps l (eK k).
Proof. unfold laps,lap,Wk,Tk,mm,eK. cbn [num arz]. rewrite ik_o. pose proof (ik_lt k) as I. set (i:=ik k) in *. rewrite <- !fz_ok by (apply HB; lia). pose proof (SK i I) as S. apply andb_prop in S as [S1 S2]. rewrite (vrz _ _ (eqz_ok _ _ S1)),(vrz _ _ (eqz_ok _ _ S2)),!vr_opp,!atan_opp. ring. Qed.
Lemma tp_o k : tp l eK 0 (-k)%Z = -tp l eK 0 k.
Proof. assert (A: forall n, tp l eK 0 (-Z.of_nat n)%Z = -tp l eK 0 (Z.of_nat n)). { induction n. cbn [Z.of_nat Z.opp]. rewrite tp0. ring. pose proof (tp_s l eK 0 (-Z.of_nat (S n))) as H. replace (-Z.of_nat (S n)+1)%Z with (-Z.of_nat n)%Z in H by lia. replace (Z.of_nat (S n)) with (Z.of_nat n+1)%Z at 2 by lia. rewrite tp_s. replace (-Z.of_nat (S n))%Z with (-1-Z.of_nat n)%Z in * by lia. rewrite laps_o in H. lra. }
 destruct (Z_lt_dec k 0). replace k with (-Z.of_nat (Z.to_nat (-k)))%Z by lia. rewrite A,Z.opp_involutive. ring. replace k with (Z.of_nat (Z.to_nat k)) by lia. apply A. Qed.
(* l'image dans le miroir suit le meme chemin *)
Definition Ym (X:Z->nat->R) (k:Z) (j:nat) : R := if Nat.eqb (ik k) 0 then X (-k)%Z (3-j)%nat else IZR (zz (Jm j))*X (-k)%Z (3-j)%nat+IZR (zz (nth j (fst (dn (ik k))) 0%bigZ))/IZR (zz (snd (dn (ik k)))).
Lemma gm_sgn r : (r<4)%nat -> sgn 1 (-1) (-1) r = IZR (zz (gm r)). Proof. intro H. destruct r as [|[|[|[|r]]]]; try lia; cbn; ring. Qed.
Lemma mir_deb X k r : (r<4)%nat -> sgn 1 (-1) (-1) r*debut l (eK (-k)) (X (-k)%Z) r = debut l (eK k) (Ym X k) r.
Proof. intro Hr. rewrite gm_sgn by exact Hr. unfold debut,lien_,eK,arz,signe. cbn [ret num sx sy]. fold (nd (ik (-k))). fold (nd (ik k)). unfold Ym. destruct (ik_m k) as [(E1&E2&E3)|(E1&E2&E3)].
 - rewrite E1,E2,E3. cbn [Nat.eqb]. pose proof (tout4_ok _ M0 r Hr) as H. cbv beta in H. apply andb_prop in H as [H0 H1]. pose proof (vrz _ _ (eqz_ok _ _ H0)) as C. rewrite vr_mul in C. assert (B: forall j, (j<4)%nat -> IZR (zz (gm r))*vr (bb (nd 0) (3-j) r) = vr (bb (nd 0) j r)) by (intros j Hj; rewrite <- vr_mul; exact (vrz _ _ (eqz_ok _ _ (tout4_ok _ H1 j Hj)))).
   pose proof (B 0%nat ltac:(lia)) as B0. pose proof (B 1%nat ltac:(lia)) as B1. pose proof (B 2%nat ltac:(lia)) as B2. pose proof (B 3%nat ltac:(lia)) as B3. cbn [Nat.sub] in B0,B1,B2,B3. unfold pt. change cC with cc. change cB with bb. cbn [Nat.sub]. set (g:=IZR (zz (gm r))) in *. set (x:=X (-k)%Z).
   assert (P: g*(vr (cc (nd 0) r)+(x 0%nat*vr (bb (nd 0) 0 r)+x 1%nat*vr (bb (nd 0) 1 r)+x 2%nat*vr (bb (nd 0) 2 r)+x 3%nat*vr (bb (nd 0) 3 r))) = vr (cc (nd 0) r)+(x 3%nat*vr (bb (nd 0) 0 r)+x 2%nat*vr (bb (nd 0) 1 r)+x 1%nat*vr (bb (nd 0) 2 r)+x 0%nat*vr (bb (nd 0) 3 r))).
   { transitivity (g*vr (cc (nd 0) r)+(x 0%nat*(g*vr (bb (nd 0) 0 r))+x 1%nat*(g*vr (bb (nd 0) 1 r))+x 2%nat*(g*vr (bb (nd 0) 2 r))+x 3%nat*(g*vr (bb (nd 0) 3 r)))). ring. rewrite C,B0,B1,B2,B3. ring. }
   rewrite <- P. destruct r as [|[|[|[|r]]]]; try lia; ring.
 - rewrite E2,E3. assert (I: (1<=ik k<8)%nat) by (pose proof (ik_lt k); lia). destruct (Nat.eqb_spec (ik k) 0); [lia|]. pose proof (MI (ik k) I) as H. unfold mirb in H. destruct (dn (ik k)) as [p q]. cbn [fst snd]. apply andb_prop in H as [H HR]. apply andb_prop in H as [HQ _]. rewrite BigZ.spec_ltb in HQ. apply Z.ltb_lt in HQ. change (zz 0%bigZ) with 0%Z in HQ. apply IZR_lt in HQ.
   pose proof (tout4_ok _ HR r Hr) as K. cbv beta in K. apply andb_prop in K as [K0 K1]. set (n1:=nd (ik k)) in *. set (n2:=nd (8-ik k)) in *. set (g:=IZR (zz (gm r))) in *.
   assert (B: forall j, (j<4)%nat -> -(g*vr (bb n2 (3-j) r)) = IZR (zz (Jm j))*vr (bb n1 j r)) by (intros j Hj; pose proof (vrz _ _ (eqz_ok _ _ (tout4_ok _ K1 j Hj))) as V; cbv beta in V; rewrite vr_opp,!vr_mul in V; exact V).
   assert (C: -(g*vr (cc n2 r)) = vr (cc n1 r)+(vr (bb n1 0 r)*(IZR (zz (nth 0 p 0%bigZ))/IZR (zz q))+vr (bb n1 1 r)*(IZR (zz (nth 1 p 0%bigZ))/IZR (zz q))+vr (bb n1 2 r)*(IZR (zz (nth 2 p 0%bigZ))/IZR (zz q))+vr (bb n1 3 r)*(IZR (zz (nth 3 p 0%bigZ))/IZR (zz q)))).
   { pose proof (f_equal IZR (eqz_ok _ _ K0)) as V. rewrite BigZ.spec_opp,!BigZ.spec_add,!BigZ.spec_mul,opp_IZR,!plus_IZR,!mult_IZR in V. fold g in V. unfold vr. pose proof u0 as U. apply Rmult_eq_reg_r with (u56*IZR (zz q)); [|nra]. field_simplify; [|lra|lra]. lra. }
   pose proof (B 0%nat ltac:(lia)) as B0. pose proof (B 1%nat ltac:(lia)) as B1. pose proof (B 2%nat ltac:(lia)) as B2. pose proof (B 3%nat ltac:(lia)) as B3. cbn [Nat.sub] in B0,B1,B2,B3. unfold pt. change cC with cc. change cB with bb. cbn [Nat.sub].
   set (x:=X (-k)%Z) in *. set (d0:=IZR (zz (nth 0 p 0%bigZ))/IZR (zz q)) in *. set (d1:=IZR (zz (nth 1 p 0%bigZ))/IZR (zz q)) in *. set (d2:=IZR (zz (nth 2 p 0%bigZ))/IZR (zz q)) in *. set (d3:=IZR (zz (nth 3 p 0%bigZ))/IZR (zz q)) in *.
   assert (P: vr (cc n1 r)+((IZR (zz (Jm 0))*x 3%nat+d0)*vr (bb n1 0 r)+(IZR (zz (Jm 1))*x 2%nat+d1)*vr (bb n1 1 r)+(IZR (zz (Jm 2))*x 1%nat+d2)*vr (bb n1 2 r)+(IZR (zz (Jm 3))*x 0%nat+d3)*vr (bb n1 3 r)) = -(g*(vr (cc n2 r)+(x 0%nat*vr (bb n2 0 r)+x 1%nat*vr (bb n2 1 r)+x 2%nat*vr (bb n2 2 r)+x 3%nat*vr (bb n2 3 r))))).
   { transitivity ((vr (cc n1 r)+(vr (bb n1 0 r)*d0+vr (bb n1 1 r)*d1+vr (bb n1 2 r)*d2+vr (bb n1 3 r)*d3))+(x 3%nat*(IZR (zz (Jm 0))*vr (bb n1 0 r))+x 2%nat*(IZR (zz (Jm 1))*vr (bb n1 1 r))+x 1%nat*(IZR (zz (Jm 2))*vr (bb n1 2 r))+x 0%nat*(IZR (zz (Jm 3))*vr (bb n1 3 r)))). ring. rewrite <- C,<- B0,<- B1,<- B2,<- B3. ring. }
   rewrite P. assert (N: IZR (zz (sK (negb (Z.even (k/8))))) = -IZR (zz (sK (Z.even (k/8))))) by (destruct (Z.even (k/8)); cbn; ring). rewrite !N. destruct r as [|[|[|[|r]]]]; try lia; ring. Qed.
Lemma Ym_bx X k : regle l eK JK -> suivi kb a eK JK X -> bx ro (Ym X k).
Proof. intros HR HS j Hj. pose proof (suivi_64 l kb a HO eK JK X HR HS (-k)%Z (3-j)%nat ltac:(lia)) as B. pose proof (ro0 kb HK) as R0. unfold Ym. destruct (Nat.eqb_spec (ik k) 0) as [Z|N]. lra.
 pose proof (ik_lt k) as IL. pose proof (MI (ik k) ltac:(lia)) as H. unfold mirb in H. destruct (dn (ik k)) as [p q]. cbn [fst snd]. apply andb_prop in H as [H _]. apply andb_prop in H as [HQ HP]. rewrite BigZ.spec_ltb in HQ. apply Z.ltb_lt in HQ. change (zz 0%bigZ) with 0%Z in HQ. pose proof (IZR_lt _ _ HQ) as Q0.
 pose proof (tout4_ok _ HP j Hj) as P. cbv beta in P. rewrite BigZ.spec_leb,BigZ.spec_shiftl,BigZ.spec_abs,BigZ.spec_add in P. apply Z.leb_le in P. change (zz 6%bigZ) with 6%Z in P. rewrite Z.shiftl_mul_pow2,Z.pow_add_r in P by lia. change (2^6)%Z with 64%Z in P. apply IZR_le in P. rewrite !mult_IZR,abs_IZR in P.
 eapply Rle_trans. apply Rabs_triang. assert (E1: Rabs (IZR (zz (Jm j))*X (-k)%Z (3-j)%nat) = Rabs (X (-k)%Z (3-j)%nat)). { rewrite Rabs_mult. replace (Rabs (IZR (zz (Jm j)))) with 1. ring. symmetry. unfold Jm. destruct j as [|[|[|[|j]]]]; try lia; cbn; unfold Rabs; destruct (Rcase_abs _); lra. } rewrite E1.
 assert (E2: Rabs (IZR (zz (nth j p 0%bigZ))/IZR (zz q))<=ro/64). { unfold Rdiv at 1. rewrite Rabs_mult,(Rabs_pos_eq (/IZR (zz q))) by (apply Rlt_le,Rinv_0_lt_compat,Q0). apply Rmult_le_reg_r with (IZR (zz q)); [exact Q0|]. rewrite Rmult_assoc,Rinv_l,Rmult_1_r by lra. unfold rho in *. set (T:=IZR (2^zz kb)) in *. assert (T0: 0<T) by (apply Rnot_le_lt; intro L; destruct L as [L|L]; [apply Rinv_lt_0_compat in L; lra|rewrite L,Rinv_0 in R0; lra]). apply Rmult_le_reg_l with (64*T). lra. replace (64*T*(/T/64*IZR (zz q))) with (IZR (zz q)) by (field; lra). lra. }
 lra. Qed.
Theorem orbite : exists X q, suivi kb a eK JK X /\ etoile q /\ (forall k r, (r<4)%nat -> q (tp l eK 0 k) r = debut l (eK k) (X k) r) /\ (forall r, (r<4)%nat -> q 0 r = pt (nd 0) (X 0%Z) r) /\ (forall E r, (r<4)%nat -> q (E+2*PI) r = -q E r) /\ (forall E r, (r<4)%nat -> q (-E) r = sgn 1 (-1) (-1) r*q E r).
Proof. destruct (suivi_ex l kb HK a HO eK JK regleK) as [X SX]. destruct (vie l kb a HO eK JK X 0 regleK cheminK SX signesK rythmeK phaseK HT) as [q [Q1 Q2]].
 assert (P0: forall r, (r<4)%nat -> q 0 r = pt (nd 0) (X 0%Z) r). { intros r Hr. pose proof (Q2 0%Z r Hr) as E0. rewrite tp0 in E0. rewrite E0. unfold debut,lien_,eK,signe,arz. change (ik 0) with 0%nat. change (Z.even (0/8)) with true. cbn [ret num sx sy sK]. fold (nd 0). destruct r as [|[|[|[|r]]]]; try lia; cbn; ring. }
 exists X,q. split; [exact SX|]. split; [exact Q1|]. split; [exact Q2|]. split; [exact P0|]. split.
 - set (q':=tourne (-1) (-1) 1 (2*PI) q). assert (Et: etoile q'). { apply etoile_sym; auto; try (now right); try (now left). intro t. replace (1*t+2*PI) with (t+2*INR 1*PI) by (cbn [INR]; ring). apply cos_period. }
   assert (P8: forall k i, (i<4)%nat -> X (k+8)%Z i = X k i). { intros k i Hi. pose proof (decal kb a 8 eK JK X SX) as D. apply (suivi_e kb a _ _ eK JK) in D. exact (suivi_un l kb HK a HO eK JK _ X regleK D SX k i Hi). intro k'. unfold eK,JK. cbn [num ret arz]. assert (I: ik (k'+8) = ik k') by (unfold ik; replace (k'+8)%Z with (k'+1*8)%Z by lia; now rewrite Z.mod_add by lia). rewrite I. repeat split. }
   assert (U: forall t r, (r<4)%nat -> q' t r = q t r). { apply (unique q' q 0); auto. intros r Hr. unfold q',tourne. replace (1*0+2*PI) with (tp l eK 0 (8*1)%Z) by (rewrite tpK; ring). rewrite Q2 by exact Hr. rewrite P0 by exact Hr. unfold debut,lien_,eK,signe,arz. change (ik (8*1)) with 0%nat. change (Z.even (8*1/8)) with false. cbn [ret num sx sy sK]. fold (nd 0). rewrite (pt_ext (nd 0) (X (8*1)%Z) (X 0%Z)) by (intros i Hi; exact (P8 0%Z i Hi)). destruct r as [|[|[|[|r]]]]; try lia; cbn; ring. }
   intros E r Hr. pose proof (U E r Hr) as V. unfold q',tourne in V. replace (1*E+2*PI) with (E+2*PI) in V by ring. rewrite <- V. destruct r as [|[|[|[|r]]]]; try lia; cbn [sgn]; ring.
 - set (q':=tourne 1 (-1) (-1) 0 q). assert (Et: etoile q') by (apply etoile_sym; auto; try (now right); try (now left); intro t; replace (-1*t+0) with (-t) by ring; apply cos_neg).
   assert (RT: suivi kb a eK JK (Ym X)). { apply (retour l kb a HO HT eK JK (Ym X) 0 q' regleK cheminK signesK rythmeK phaseK); auto. intro k. apply Ym_bx; auto. apply regleK. intros k r Hr. unfold q',tourne. replace (-1*tp l eK 0 k+0) with (tp l eK 0 (-k)%Z) by (rewrite tp_o; ring). rewrite Q2 by exact Hr. now apply mir_deb. }
   assert (U: forall t r, (r<4)%nat -> q' t r = q t r). { apply (unique q' q 0); auto. intros r Hr. pose proof (Q2 0%Z r Hr) as E0. rewrite tp0 in E0. rewrite E0. unfold q',tourne. replace (-1*0+0) with (tp l eK 0 (-0)%Z) by (rewrite tp_o,tp0; ring). rewrite Q2 by exact Hr. rewrite (mir_deb X 0%Z r Hr). unfold debut. f_equal. cbn [ret eK arz]. apply pt_ext. intros i Hi. exact (suivi_un l kb HK a HO eK JK (Ym X) X regleK RT SX 0%Z i Hi). }
   intros E r Hr. rewrite <- (U E r Hr). unfold q',tourne. replace (-1*E+0) with (-E) by ring. rewrite <- Rmult_assoc. destruct r as [|[|[|[|r]]]]; try lia; cbn [sgn]; ring. Qed.
End K.
