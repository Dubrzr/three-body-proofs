(* Un pas certifie : centre mince, boite, pentes. Moteur general pour z' = programme(z). *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool. From Bignums Require Import BigZ. From Coquelicot Require Import Coquelicot.
Require Import Num Suite Reste Prog Pentes Calc CalcOk CalcOk2.
Import ListNotations.
Section Code.
Local Open Scope bigZ_scope.
Variables P Sc kb : BigZ.t.
Definition absb (x:bo) := BigZ.abs (bm x)+be x.
Fixpoint largs (SS:list (list bo)) (z:list BigZ.t) := match SS with [] => z | s::SS => largs SS (map2 (fun w x => w+absb x) z s) end.
Definition gros (C:list bo) (SS:list (list bo)) := map2 (fun x w => elarg Sc x (BigZ.succ (BigZ.shiftr w kb))) C (largs SS (map (fun _ => 0) C)).
Record pas_t := Pas { pa:BigZ.t; pb:BigZ.t; pN:nat; pM:nat; pD:nat }.
Record etat_t := Et { eC:list bo; eS:list (list bo) }.
Variables (Q:list op) (outs:list nat).
Definition n1 (N:nat) := BigZ.of_Z (3*Z.of_nat (S N)).
Definition etape (p:pas_t) (e:etat_t) : bool*etat_t*etat_t := let (a,b,N,iM,iD) := p in
 let F := gros (eC e) (eS e) in let B := hauts P F in let Z := major iM a b Q outs B in
 let (V,W) := jet P Sc a b Q outs N F in let VV := map (@rev bo) V in let WV := map (@rev bo) W in
 let C' := fin1 P Sc (n1 N) (fst (jet P Sc a b Q outs N (eC e))) Z in
 let L := map (fun s => let Bd := hauts P s in let w := majorD iD a b Q outs Z Bd in (Calc.okD a b Q outs Z Bd w, (fin1 P Sc (n1 N) (djet P Sc a b Q outs N VV WV s) w, tube P Sc s w))) (eS e) in
 (okM a b Q outs B Z && forallb fst L && BigZ.leb 1 a && BigZ.leb 0 b, Et C' (map (fun x => fst (snd x)) L), Et (tube P Sc F Z) (map (fun x => snd (snd x)) L)).
(* une suite de pas, avec un controle a chaque pas sur l'encadrement valable pendant tout le pas *)
Fixpoint route (l:list (pas_t*(etat_t->etat_t->bool))) (ok:bool) (e:etat_t) : bool*etat_t := match l with [] => (ok,e) | (p,c)::l => let '(o,e',t) := etape p e in route l (ok && o && c e t) e' end.
End Code.
Open Scope R_scope.
(* parametres dans [-2^-kb, 2^-kb]^n *)
Definition rho (kb:BigZ.t) := /IZR (2^zz kb).
Definition boite (kb:BigZ.t) (n:nat) (x:nat->R) := forall i, (i<n)%nat -> -rho kb<=x i<=rho kb.
Definition memes (n:nat) (x x':nat->R) := forall i, (i<n)%nat -> x i = x' i.
Section Ok.
Variables P Sc kb : BigZ.t. Hypotheses (HS:(zz Sc = zz P-24)%Z)(HP:(40<=zz P)%Z)(HK:(0<=zz kb)%Z).
Notation inb := (inb P Sc). Notation un := (un P). Notation boite := (boite kb). Notation ro := (rho kb).
Lemma ro0 : 0<ro. Proof. unfold rho. apply Rinv_0_lt_compat,IZR_lt,p2; auto. Qed.
Lemma ro_sh w : ro*IZR (zz w)<=IZR (zz (BigZ.succ (BigZ.shiftr w kb))). Proof. rewrite BigZ.spec_succ,BigZ.spec_shiftr. unfold rho. rewrite Rmult_comm. now apply succ_div. Qed.
Lemma absb_ok x X : inb x X -> Rabs x*un <= IZR (zz (absb X)).
Proof. intros [H _]. unfold absb. rewrite BigZ.spec_add,BigZ.spec_abs,plus_IZR,abs_IZR. pose proof (un0 P HP). rewrite <- (Rabs_right un) at 1 by lra. rewrite <- Rabs_mult. replace (x*un) with (IZR (zz (bm X))+(x*un-IZR (zz (bm X)))) by ring. eapply Rle_trans. apply Rabs_triang. lra. Qed.
Section Pr.
Variables (Q:list op) (outs:list nat). Notation d := (length outs). Hypothesis WF : wfo Q outs d = true.
Lemma wf1 : valids Q d /\ forall i, (i<d)%nat -> (nth i outs 0%nat<length Q+d)%nat.
Proof. unfold wfo in WF. apply andb_prop in WF. destruct WF as [W _]. apply andb_prop in W. destruct W as [W1 W2]. split. now apply wf_ok. intros i Hi. rewrite forallb_forall in W2. apply Nat.ltb_lt. apply W2. now apply nth_In. Qed.
Variable n : nat. (* nombre de parametres *)
(* z : la famille des etats, selon les parametres x dans [-1,1]^n *)
Definition inv (z:(nat->R)->list R) (e:etat_t) := (forall x, length (z x) = d) /\ (forall x x', memes n x x' -> z x = z x') /\ Forall2 inb (z (fun _ => 0)) (eC e) /\ length (eS e) = n /\
 forall j, (j<n)%nat -> forall x x', boite n x -> boite n x' -> (forall i, (i<n)%nat -> i<>j -> x i = x' i) -> x j <> x' j -> exists k, Forall2 inb k (nth j (eS e) []) /\ length k = d /\ forall i, nth i (z x) 0-nth i (z x') 0 = (x j-x' j)*nth i k 0.
Lemma largs_len SS : forall z, (forall s, In s SS -> length s = length z) -> length (largs SS z) = length z.
Proof. induction SS as [|s SS IH]; intros z H; simpl; auto. rewrite IH. apply map2_len. symmetry. apply H. now left. intros s' Hs. rewrite map2_len. apply H. now right. symmetry. apply H. now left. Qed.
Lemma nth_zero {T} (l:list T) i : nth i (map (fun _ => 0%bigZ) l) 0%bigZ = 0%bigZ. Proof. destruct (nth_in_or_default i (map (fun _ => 0%bigZ) l) 0%bigZ) as [I|I]; auto. apply in_map_iff in I. destruct I as [u [U _]]. now rewrite <- U. Qed.
Fixpoint som_l (SS:list (list bo)) (i:nat) : R := match SS with [] => 0 | s::SS => IZR (zz (absb (nth i s z0)))+som_l SS i end.
Lemma largs_nth SS : forall z i, (forall s, In s SS -> length s = length z) -> (i<length z)%nat -> IZR (zz (nth i (largs SS z) 0%bigZ)) = IZR (zz (nth i z 0%bigZ))+som_l SS i.
Proof. induction SS as [|s SS IH]; intros z i H Hi; cbn [largs som_l]. ring. rewrite IH. rewrite (map2_nth _ 0%bigZ z0) by (auto; symmetry; apply H; now left). cbv beta. rewrite BigZ.spec_add,plus_IZR. rewrite Rplus_assoc. reflexivity.
 intros s' Hs. rewrite map2_len. apply H. now right. symmetry. apply H. now left. rewrite map2_len; auto. symmetry. apply H. now left. Qed.
Definition melange (m:nat) (x:nat->R) (i:nat) := if Nat.ltb i m then x i else 0.
Lemma absb_pos X x : inb x X -> 0<=IZR (zz (absb X)). Proof. intro H. pose proof (absb_ok x X H). pose proof (un0 P HP). pose proof (Rabs_pos x). pose proof (Rmult_le_pos _ _ H2 (Rlt_le _ _ H1)). lra. Qed.
Lemma gros_ok z e x : inv z e -> boite n x -> Forall2 inb (z x) (gros Sc kb (eC e) (eS e)).
Proof. intros (L&D&C&NS&K) Bx. pose proof (F2_len _ _ _ C) as LC. rewrite L in LC.
 destruct (Nat.eq_dec n 0) as [N0|N0].
 { assert (E: eS e = []) by (destruct (eS e); auto; simpl in NS; lia). rewrite (D x (fun _ => 0)) by (intros i Hi; lia). unfold gros. rewrite E. simpl. apply (F2_of _ 0 z0). rewrite L,map2_len; [exact LC|now rewrite map_length]. intros i Hi. rewrite L in Hi. rewrite (map2_nth _ z0 0%bigZ); [|now rewrite map_length|eapply Nat.lt_le_trans; [exact Hi|apply Nat.eq_le_incl; exact LC]].
   apply elarg_ok with (nth i (z (fun _ => 0)) 0); auto. apply (F2_nth _ _ _ 0 z0 i C). now rewrite L. rewrite Rminus_diag_eq,Rabs_R0,Rmult_0_l by auto. eapply Rle_trans; [|apply ro_sh]. match goal with |- _ <= _*IZR (zz ?u) => replace u with 0%bigZ by (symmetry; apply nth_zero) end. change (zz 0%bigZ) with 0%Z. lra. }
 assert (Bm: forall m, boite n (melange m x)). { intros m i Hi. unfold melange. destruct (Nat.ltb i m). auto. pose proof ro0. lra. }
 assert (S1: forall s, In s (eS e) -> length s = d /\ forall i, (i<d)%nat -> 0<=IZR (zz (absb (nth i s z0)))).
 { intros s Hs. destruct (In_nth _ _ [] Hs) as [j [Hj Ej]]. rewrite NS in Hj. destruct (K j Hj (fun i => if Nat.eq_dec i j then ro else 0) (fun _ => 0)) as [k [K1 [K2 _]]]. intros i _. pose proof ro0. destruct (Nat.eq_dec i j); lra. intros i _. pose proof ro0. lra. intros i _ Hij. destruct (Nat.eq_dec i j); [now contradiction Hij|auto]. pose proof ro0. destruct (Nat.eq_dec j j); [lra|now contradiction n0].
   rewrite Ej in K1. pose proof (F2_len _ _ _ K1) as LK. rewrite K2 in LK. split. symmetry. exact LK. intros i Hi. apply (absb_pos _ (nth i k 0)). apply (F2_nth _ _ _ 0 z0 i K1). now rewrite K2. }
 set (som := fix som (m:nat) (i:nat) : R := match m with O => 0 | S m => som m i+IZR (zz (absb (nth i (nth m (eS e) []) z0))) end).
 assert (T: forall m, (m<=n)%nat -> forall i, (i<d)%nat -> Rabs (nth i (z (melange m x)) 0-nth i (z (fun _ => 0)) 0)*un<=ro*som m i).
 { induction m as [|m IH]; intros Hm i Hi. rewrite (D (melange 0 x) (fun _ => 0)) by (intros k _; reflexivity). rewrite Rminus_diag_eq,Rabs_R0 by auto. simpl. lra.
   assert (A: Rabs (nth i (z (melange (S m) x)) 0-nth i (z (melange m x)) 0)*un<=ro*IZR (zz (absb (nth i (nth m (eS e) []) z0)))).
   { destruct (Req_dec (x m) 0) as [X0|X0].
     - rewrite (D (melange (S m) x) (melange m x)). rewrite Rminus_diag_eq,Rabs_R0,Rmult_0_l by auto. apply Rmult_le_pos; [apply Rlt_le,ro0|]. apply S1; auto. apply nth_In. lia. intros k _. unfold melange. destruct (Nat.ltb_spec k (S m)),(Nat.ltb_spec k m); auto; try lia. now replace k with m by lia.
     - assert (V1: melange (S m) x m = x m). { unfold melange. destruct (Nat.ltb_spec m (S m)); auto; lia. } assert (V2: melange m x m = 0). { unfold melange. destruct (Nat.ltb_spec m m); auto; lia. }
       destruct (K m ltac:(lia) (melange (S m) x) (melange m x) (Bm _) (Bm _)) as [k [K1 [K2 K3]]]. intros l _ Hl. unfold melange. destruct (Nat.ltb_spec l (S m)),(Nat.ltb_spec l m); auto; lia. now rewrite V1,V2.
       rewrite K3,V1,V2,Rminus_0_r,Rabs_mult. pose proof (absb_ok _ _ (F2_nth _ _ _ 0 z0 i K1 ltac:(now rewrite K2))) as G. destruct (Bx m ltac:(lia)). assert (Rabs (x m)<=ro) by (apply Rabs_le; lra). pose proof (un0 P HP). pose proof (Rmult_le_pos _ _ (Rabs_pos (nth i k 0)) (Rlt_le _ _ H2)). rewrite Rmult_assoc. apply Rmult_le_compat; auto. apply Rabs_pos. }
   specialize (IH ltac:(lia) i Hi). cbn [som]. replace (nth i (z (melange (S m) x)) 0-nth i (z (fun _ => 0)) 0) with ((nth i (z (melange m x)) 0-nth i (z (fun _ => 0)) 0)+(nth i (z (melange (S m) x)) 0-nth i (z (melange m x)) 0)) by ring. pose proof (un0 P HP). eapply Rle_trans. apply Rmult_le_compat_r. lra. apply Rabs_triang. rewrite Rmult_plus_distr_l. lra. }
 assert (So: forall S0 i m, (forall k, (k<length S0)%nat -> nth k S0 [] = nth (m+k) (eS e) []) -> som m i+som_l S0 i = som (m+length S0)%nat i).
 { induction S0 as [|s S0 IH]; intros i m H; simpl. rewrite Nat.add_0_r. ring. replace (m+S (length S0))%nat with (S m+length S0)%nat by lia. rewrite <- IH. pose proof (H 0%nat ltac:(simpl; lia)) as H0. simpl in H0. rewrite Nat.add_0_r in H0. rewrite H0. cbn [som]. ring. intros k Hk. specialize (H (S k) ltac:(simpl; lia)). simpl in H. rewrite H. f_equal. lia. }
 unfold gros. assert (LL: length (map (fun _ => 0%bigZ) (eC e)) = d) by (rewrite map_length; symmetry; exact LC). assert (HL: forall s, In s (eS e) -> length s = length (map (fun _ => 0%bigZ) (eC e))) by (intros s Hs; etransitivity; [apply (S1 s Hs)|symmetry; exact LL]).
 assert (LC': length (eC e) = length (largs (eS e) (map (fun _ => 0%bigZ) (eC e)))) by (etransitivity; [symmetry; exact LC|]; etransitivity; [symmetry; exact LL|]; symmetry; apply largs_len; exact HL).
 apply (F2_of _ 0 z0). rewrite L,map2_len; [exact LC|exact LC'].
 intros i Hi. rewrite L in Hi. assert (Hi': (i<length (eC e))%nat) by (eapply Nat.lt_le_trans; [exact Hi|apply Nat.eq_le_incl; exact LC]). rewrite (map2_nth _ z0 0%bigZ); [|exact LC'|exact Hi'].
 apply elarg_ok with (nth i (z (fun _ => 0)) 0); auto. apply (F2_nth _ _ _ 0 z0 i C). now rewrite L.
 eapply Rle_trans; [|apply ro_sh]. rewrite largs_nth; [|exact HL|eapply Nat.lt_le_trans; [exact Hi|apply Nat.eq_le_incl; symmetry; exact LL]]. pose proof (T n (Nat.le_refl _) i Hi) as Tn. pose proof (So (eS e) i 0%nat ltac:(reflexivity)) as E. rewrite NS in E. cbn [som] in E. simpl in E. rewrite <- E in Tn. rewrite (D (melange n x) x) in Tn by (intros k Hk; unfold melange; destruct (Nat.ltb_spec k n); auto; lia).
 match goal with |- _ <= _*(IZR (zz ?u)+_) => replace u with 0%bigZ by (symmetry; apply nth_zero) end. change (zz 0%bigZ) with 0%Z. exact Tn. Qed.
End Pr.
End Ok.
