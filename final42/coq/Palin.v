(* Un chemin palindrome du reseau donne une solution symetrique ; l'instant de chaque noeud. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool. From Bignums Require Import BigZ. From Coquelicot Require Import Coquelicot.
Require Import Num Suite Reste Prog Pentes Calc CalcOk CalcOk2 Cartes Etape Etape2 Etape3 Lien LienOk LienOk2 LienOk3 Controle ControleOk ControleOk2 Cones Cones2 Phys Passage Passage2 Passage3 Passage5 Passage6 Noeuds Chaine Chemins Colle Etoile Unique Morceau Vie Retour Rythme.
Import ListNotations. Open Scope R_scope.
Definition Jm (i:nat) : BigZ.t := match i with 0%nat | 3%nat => 1%bigZ | _ => (-1)%bigZ end.
Definition J1 (i:nat) : BigZ.t := 1%bigZ.
Lemma Jm_pm : pm (fun i => IZR (zz (Jm i))). Proof. intros i Hi. unfold Jm. destruct i as [|[|[|[|i]]]]; try lia; [left|right|right|left]; reflexivity. Qed.
Lemma J1_pm : pm (fun i => IZR (zz (J1 i))). Proof. intros i Hi. left. reflexivity. Qed.
Section Pal.
Variables (l:list maillon) (kb:BigZ.t). Hypothesis HK:(0<=zz kb)%Z. Notation ro := (rho kb).
Variables (a:nat->(nat->(nat->R)->(nat->R)->R)*((nat->R)->R->list R)) (HO:outil l kb a).
Hypotheses (HT:forall i, (i<length l)%nat -> 0<duree (mm l i)) (HB:forall i, (i<length l)%nat -> b14 (nth i l nul) = true).
Variables (idx:nat->nat) (sn:nat->bool) (my:BigZ.t).
Definition sz (j:nat) : BigZ.t := if sn j then (-1)%bigZ else 1%bigZ.
Definition jj (j:nat) := if Nat.eqb (idx (S j)) 7 then Jm else J1.
Definition okj (j:nat) : bool := Nat.ltb (idx j) (length l) && raccb l (idx (S j)) (sz (S j)) (sz (S j)) false (idx j) (sz j) (sz j) false (jj j) && raccb l (idx j) (sz j) (my*sz j)%bigZ true (idx (S j)) (sz (S j)) (my*sz (S j))%bigZ true (jj j) && rythb l (idx (S j)) false (idx j) false && rythb l (idx j) true (idx (S j)) true.
Definition milieu : bool := raccb l (idx 0) (sz 0) (sz 0) false (idx 0) (sz 0) (my*sz 0)%bigZ true J1 && rythb l (idx 0) false (idx 0) true && eqz (vfin l (idx 0) false) 0%bigZ && mI (nth (idx 0) l nul).
Hypotheses (OJ:forall j, okj j = true) (OM:milieu = true) (MY:un (IZR (zz my))).
Definition eP (k:Z) : arete := if Z_lt_dec k 0 then arz (idx (Z.to_nat (-1-k))) (sz (Z.to_nat (-1-k))) (sz (Z.to_nat (-1-k))) false else arz (idx (Z.to_nat k)) (sz (Z.to_nat k)) (my*sz (Z.to_nat k))%bigZ true.
Definition JP (k:Z) (i:nat) : R := IZR (zz (if Z_lt_dec k (-1) then jj (Z.to_nat (-2-k)) i else if Z.eq_dec k (-1) then J1 i else jj (Z.to_nat k) i)).
Lemma okj_e j : (idx j<length l)%nat /\ raccb l (idx (S j)) (sz (S j)) (sz (S j)) false (idx j) (sz j) (sz j) false (jj j) = true /\ raccb l (idx j) (sz j) (my*sz j)%bigZ true (idx (S j)) (sz (S j)) (my*sz (S j))%bigZ true (jj j) = true /\ rythb l (idx (S j)) false (idx j) false = true /\ rythb l (idx j) true (idx (S j)) true = true.
Proof. pose proof (OJ j) as H. unfold okj in H. apply andb_prop in H as [H H5]. apply andb_prop in H as [H H4]. apply andb_prop in H as [H H3]. apply andb_prop in H as [H1 H2]. apply Nat.ltb_lt in H1. repeat split; assumption. Qed.
Lemma mil_e : raccb l (idx 0) (sz 0) (sz 0) false (idx 0) (sz 0) (my*sz 0)%bigZ true J1 = true /\ rythb l (idx 0) false (idx 0) true = true /\ eqz (vfin l (idx 0) false) 0%bigZ = true /\ mI (nth (idx 0) l nul) = true.
Proof. pose proof OM as H. unfold milieu in H. apply andb_prop in H as [H H4]. apply andb_prop in H as [H H3]. apply andb_prop in H as [H1 H2]. repeat split; assumption. Qed.
Lemma ok1 j : (idx j<length l)%nat. Proof. apply okj_e. Qed.
Lemma jj_pm j : pm (fun i => IZR (zz (jj j i))). Proof. unfold jj. destruct (Nat.eqb _ _); [apply Jm_pm|apply J1_pm]. Qed.
Lemma JP_pm k : pm (JP k). Proof. intros i Hi. unfold JP. destruct (Z_lt_dec k (-1)). now apply (jj_pm _ i). destruct (Z.eq_dec k (-1)). now apply (J1_pm i). now apply (jj_pm _ i). Qed.
Lemma sz_un j : un (IZR (zz (sz j))). Proof. unfold sz. destruct (sn j); [right|left]; reflexivity. Qed.
Lemma my_un j : un (IZR (zz (my*sz j)%bigZ)). Proof. rewrite BigZ.spec_mul,mult_IZR. destruct MY as [-> | ->],(sz_un j) as [-> | ->]; unfold un; lra. Qed.
Lemma ePm k : (k<0)%Z -> eP k = arz (idx (Z.to_nat (-1-k))) (sz (Z.to_nat (-1-k))) (sz (Z.to_nat (-1-k))) false. Proof. intro H. unfold eP. destruct (Z_lt_dec k 0); auto; lia. Qed.
Lemma ePp k : (0<=k)%Z -> eP k = arz (idx (Z.to_nat k)) (sz (Z.to_nat k)) (my*sz (Z.to_nat k))%bigZ true. Proof. intro H. unfold eP. destruct (Z_lt_dec k 0); auto; lia. Qed.
Lemma regleP : regle l eP JP.
Proof. intro k. split; [|apply JP_pm]. destruct (Z_lt_dec k 0); [rewrite ePm by lia|rewrite ePp by lia]; apply ok1. Qed.
Lemma cheminP : chemin l eP JP.
Proof. intro k. destruct (regleP k) as [H1 H2]. split; [exact H1|]. split; [exact H2|]. intros x r Hr. destruct (Z_lt_dec k (-1)) as [A|A].
 - set (j:=Z.to_nat (-2-k)). rewrite (ePm k),(ePm (k+1)) by lia. replace (Z.to_nat (-1-k)) with (S j) by lia. replace (Z.to_nat (-1-(k+1))) with j by lia. destruct (okj_e j) as (_&R1&R2&R3&R4).
   replace (JP k) with (fun i => IZR (zz (jj j i))). apply (raccb_ok l (idx (S j)) (sz (S j)) (sz (S j)) false (idx j) (sz j) (sz j) false (jj j)); assumption. apply FunctionalExtensionality.functional_extensionality. intro i. unfold JP. destruct (Z_lt_dec k (-1)); auto; lia.
 - destruct (Z.eq_dec k (-1)) as [->|B].
   + rewrite (ePm (-1)),(ePp (-1+1)) by lia. change (Z.to_nat (-1- -1)) with 0%nat. change (Z.to_nat (-1+1)) with 0%nat. destruct mil_e as (R1&R2&R3&R4). change (JP (-1)) with (fun i => IZR (zz (J1 i))). apply (raccb_ok l (idx 0) (sz 0) (sz 0) false (idx 0) (sz 0) (my*sz 0)%bigZ true J1); assumption.
   + set (j:=Z.to_nat k). rewrite (ePp k),(ePp (k+1)) by lia. replace (Z.to_nat (k+1)) with (S j) by lia. fold j. destruct (okj_e j) as (_&R1&R2&R3&R4).
     replace (JP k) with (fun i => IZR (zz (jj j i))). apply (raccb_ok l (idx j) (sz j) (my*sz j)%bigZ true (idx (S j)) (sz (S j)) (my*sz (S j))%bigZ true (jj j)); assumption. apply FunctionalExtensionality.functional_extensionality. intro i. unfold JP. destruct (Z_lt_dec k (-1)); try lia. destruct (Z.eq_dec k (-1)); try lia. reflexivity. Qed.
Lemma signesP : signes_ eP.
Proof. intro k. destruct (Z_lt_dec k 0); [rewrite ePm by lia|rewrite ePp by lia]; cbn [sx sy arz]; split; auto using sz_un,my_un. Qed.
Lemma rythmeP : rythme l eP.
Proof. intro k. destruct (Z_lt_dec k (-1)) as [A|A].
 - set (j:=Z.to_nat (-2-k)). rewrite (ePm k),(ePm (k+1)) by lia. replace (Z.to_nat (-1-k)) with (S j) by lia. replace (Z.to_nat (-1-(k+1))) with j by lia. destruct (okj_e j) as (_&R1&R2&R3&R4). apply rythb_ok; auto; apply HB,ok1.
 - destruct (Z.eq_dec k (-1)) as [->|B].
   + rewrite (ePm (-1)),(ePp (-1+1)) by lia. change (Z.to_nat (-1- -1)) with 0%nat. change (Z.to_nat (-1+1)) with 0%nat. destruct mil_e as (R1&R2&R3&R4). apply rythb_ok; auto; apply HB,ok1.
   + set (j:=Z.to_nat k). rewrite (ePp k),(ePp (k+1)) by lia. replace (Z.to_nat (k+1)) with (S j) by lia. fold j. destruct (okj_e j) as (_&R1&R2&R3&R4). apply rythb_ok; auto; apply HB,ok1. Qed.
Lemma mil0 : Wk l (eP 0)+Tk l (eP 0) = 0 /\ Ik l (eP 0) = true.
Proof. destruct mil_e as (R1&R2&R3&R4). rewrite ePp by lia. change (Z.to_nat 0) with 0%nat. unfold Wk,Tk,Ik,mm. cbn [num arz]. split; [|exact R4]. rewrite <- fz_ok by (apply HB,ok1). pose proof (vrz _ _ (eqz_ok _ _ R3)) as E. unfold vfin in E. cbv zeta in E. rewrite E. unfold vr. change (zz 0%bigZ) with 0%Z. unfold Rdiv. ring. Qed.
Lemma phaseP : meme 0 (deb l (eP 0)).
Proof. destruct mil0 as [A B]. unfold deb,debph. rewrite A,B. assert (R0: ret (eP 0) = true) by (rewrite ePp by lia; reflexivity). rewrite R0. cbn [ph]. rewrite atan_0. replace (-(2*0+0)) with 0 by ring. split; reflexivity. Qed.
Lemma JPs k i : (i<4)%nat -> JP k i = JP (-2-k)%Z (3-i)%nat.
Proof. intro Hi. assert (S: forall j, jj j i = jj j (3-i)%nat) by (intro j; unfold jj; destruct (Nat.eqb _ _); [|reflexivity]; destruct i as [|[|[|[|i]]]]; try lia; reflexivity). unfold JP. destruct (Z_lt_dec k (-1)),(Z_lt_dec (-2-k) (-1)); try lia.
 - destruct (Z.eq_dec (-2-k) (-1)); try lia. now rewrite S.
 - destruct (Z.eq_dec k (-1)); try lia. replace (-2-(-2-k))%Z with k by lia. now rewrite S.
 - destruct (Z.eq_dec k (-1)); try lia. destruct (Z.eq_dec (-2-k) (-1)); try lia. reflexivity. Qed.
Theorem palin : exists X q, suivi kb a eP JP X /\ etoile q /\ (forall k r, (r<4)%nat -> q (tp l eP 0 k) r = debut l (eP k) (X k) r) /\ (forall r, (r<4)%nat -> q 0 r = IZR (zz (sz 0))*pt (mF' (nth (idx 0) l nul)) (X 0%Z) r) /\ (forall E r, (r<4)%nat -> q (-E) r = sgn 1 (IZR (zz my)) (-1) r*q E r).
Proof. destruct (suivi_ex l kb HK a HO eP JP regleP) as [X SX]. destruct (vie l kb a HO eP JP X 0 regleP cheminP SX signesP rythmeP phaseP HT) as [q [Q1 Q2]].
 assert (MX: forall i, (i<4)%nat -> X 0%Z i = X 0%Z (3-i)%nat).
 { intros i Hi. pose proof (miroir l kb HK a HO eP JP X regleP SX) as M. rewrite M at 1; auto.
   - change (-1-0)%Z with (-1)%Z. change (-0)%Z with 0%Z. change (JP (-1) (3-i)%nat) with 1. ring.
   - intro k. destruct (Z_lt_dec k 0). rewrite (ePm k),(ePp (-1-k)) by lia. split; reflexivity. rewrite (ePp k),(ePm (-1-k)) by lia. replace (-1-(-1-k))%Z with k by lia. split; reflexivity.
   - intros k i' Hi'. now apply JPs. }
 set (F:=mF' (nth (idx 0) l nul)). set (s:=IZR (zz (sz 0))).
 assert (P0: forall r, (r<4)%nat -> q 0 r = s*pt F (X 0%Z) r).
 { intros r Hr. pose proof (Q2 0%Z r Hr) as E0. rewrite tp0 in E0. destruct (cheminP (-1)%Z) as (_&_&C). specialize (C (X 0%Z) r Hr). change (-1+1)%Z with 0%Z in C. assert (X1: debut l (eP 0) (fois (JP (-1)) (X 0%Z)) r = debut l (eP 0) (X 0%Z) r).
   { unfold debut. f_equal. destruct (ret (eP 0)); apply pt_ext; intros j Hj; unfold inv4,fois,JP; cbn; ring. }
   rewrite E0,<- X1,<- C. rewrite (ePm (-1)) by lia. change (Z.to_nat (-1- -1)) with 0%nat. unfold fin,lien_,signe,arz. cbn [ret num sx sy]. fold F. f_equal. destruct r as [|[|[|[|r]]]]; try lia; fold s; ring. }
 assert (P1: forall r, (r<4)%nat -> q 0 r = sgn 1 (IZR (zz my)) (-1) r*(s*pt F (X 0%Z) r)).
 { intros r Hr. pose proof (Q2 0%Z r Hr) as E0. rewrite tp0 in E0. rewrite E0,(ePp 0) by lia. change (Z.to_nat 0) with 0%nat. unfold debut,lien_,signe,arz. cbn [ret num sx sy]. fold F. rewrite (pt_ext F (inv4 (X 0%Z)) (X 0%Z)) by (intros i Hi; unfold inv4; symmetry; now apply MX). rewrite BigZ.spec_mul,mult_IZR. fold s. destruct r as [|[|[|[|r]]]]; try lia; cbn [sgn]; ring. }
 exists X,q. split; [exact SX|]. split; [exact Q1|]. split; [exact Q2|]. split; [exact P0|].
 intros E r Hr. set (q':=tourne 1 (IZR (zz my)) (-1) 0 q). assert (Et: etoile q') by (apply etoile_sym; auto; [now left|now right|intro t; replace (-1*t+0) with (-t) by ring; apply cos_neg]).
 assert (U: forall t r, (r<4)%nat -> q' t r = q t r). { apply (unique q' q 0); auto. intros r' Hr'. unfold q',tourne. replace (-1*0+0) with 0 by ring. rewrite (P0 r' Hr') at 1. symmetry. now apply P1. }
 rewrite <- (U E r Hr). unfold q',tourne. replace (-1*E+0) with (-E) by ring. rewrite <- Rmult_assoc. assert (S2: sgn 1 (IZR (zz my)) (-1) r*sgn 1 (IZR (zz my)) (-1) r = 1) by (destruct MY as [-> | ->]; destruct r as [|[|[|r]]]; cbn [sgn]; ring). rewrite S2. ring. Qed.
(* l'instant du noeud -(n+1) : on compte les tours *)
Fixpoint compte (n:nat) : nat := match n with O => O | S n => (compte n+saut l (idx (S n)) (idx n))%nat end.
Lemma tp_arc n : tp l eP 0 (-Z.of_nat (S n)) = arc l (idx n)-2*PI*INR (compte n).
Proof. induction n.
 - pose proof (tp_s l eP 0 (-1)) as H. change (-1+1)%Z with 0%Z in H. rewrite tp0 in H. change (-Z.of_nat 1)%Z with (-1)%Z. assert (L: laps l (eP (-1)) = -arc l (idx 0)). { destruct mil0 as [A B]. rewrite (ePm (-1)) by lia. rewrite (ePp 0) in A,B by lia. change (Z.to_nat (-1- -1)) with 0%nat. change (Z.to_nat 0) with 0%nat in A,B. unfold laps,lap,arc. unfold Wk,Tk,Ik,mm in *. cbn [num arz] in *. rewrite A,B,atan_0. cbn [ph]. ring. }
   cbn [compte INR]. lra.
 - pose proof (tp_s l eP 0 (-Z.of_nat (S (S n)))) as H. replace (-Z.of_nat (S (S n))+1)%Z with (-Z.of_nat (S n))%Z in H by lia. rewrite IHn in H. destruct (okj_e n) as (_&R1&R2&R3&R4).
   assert (L: laps l (eP (-Z.of_nat (S (S n)))) = arc l (idx n)-arc l (idx (S n))+2*PI*INR (saut l (idx (S n)) (idx n))). { rewrite ePm by lia. replace (Z.to_nat (-1- -Z.of_nat (S (S n)))) with (S n) by lia. apply arc_s; auto. apply HB,ok1. }
   rewrite L in H. cbn [compte]. rewrite plus_INR. lra. Qed.
End Pal.
