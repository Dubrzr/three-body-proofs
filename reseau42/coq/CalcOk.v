(* Justesse des calculs de Calc.v, premiere partie : les coefficients des valeurs. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool. From Bignums Require Import BigZ. From Coquelicot Require Import Coquelicot.
Require Import Num Suite Reste Prog Pentes Calc.
Import ListNotations. Open Scope R_scope.
Lemma renv_ok {T} (l:list T) : renv l = rev l. Proof. unfold renv. now rewrite <- rev_alt. Qed.
(* f(n-1) , ... , f 0 *)
Fixpoint Rv (f:nat->R) n := match n with O => [] | S n => f n::Rv f n end.
Lemma Rv_rev f n : rev (Rv f n) = map f (seq 0 n).
Proof. induction n. reflexivity. rewrite seq_S. simpl. rewrite map_app,IHn. reflexivity. Qed.
Lemma sp_gen a b : forall n i m, (S n<=m)%nat -> sp (Rv b (S n)) (map a (seq i m)) = sum_f_R0 (fun k => a (i+k)%nat*b (n-k)%nat) n.
Proof. induction n as [|n IH]; intros i m H; destruct m as [|m]; try lia.
 - simpl. rewrite Nat.add_0_r. ring.
 - rewrite decomp_sum by lia. simpl pred. change (seq i (S m)) with (i::seq (S i) m). cbn [Rv map]. change (b n::Rv b n) with (Rv b (S n)). cbn [sp]. rewrite IH by lia. rewrite Nat.add_0_r. f_equal. simpl Nat.sub. ring. apply sum_eq. intros k Hk. simpl. do 2 f_equal. lia. Qed.
Lemma sp_conv a b n m : (n<m)%nat -> sp (Rv b (S n)) (rev (Rv a m)) = PS_mult a b n.
Proof. intro H. rewrite Rv_rev,sp_gen by lia. reflexivity. Qed.
Lemma F2_rev {A B} (Q:A->B->Prop) l L : Forall2 Q l L -> Forall2 Q (rev l) (rev L).
Proof. induction 1; simpl. constructor. apply Forall2_app; auto. Qed.
Lemma F2_len {A B} (Q:A->B->Prop) l L : Forall2 Q l L -> length l = length L. Proof. induction 1; simpl; congruence. Qed.
Lemma F2_nth {A B} (Q:A->B->Prop) l L a b i : Forall2 Q l L -> (i<length l)%nat -> Q (nth i l a) (nth i L b).
Proof. intro H. revert i. induction H as [|x y l L H _ IH]; intros [|i] K; simpl in *; try lia; auto. apply IH. lia. Qed.
Lemma F2_of {A B} (Q:A->B->Prop) a b l : forall L, length l = length L -> (forall i, (i<length l)%nat -> Q (nth i l a) (nth i L b)) -> Forall2 Q l L.
Proof. induction l as [|x l IH]; intros [|y L] E H; simpl in *; try lia; constructor. apply (H 0%nat). lia. apply IH. lia. intros i Hi. apply (H (S i)). lia. Qed.
Lemma F2_imp {A B} (Q Q':A->B->Prop) l L : (forall a b, Q a b -> Q' a b) -> Forall2 Q l L -> Forall2 Q' l L. Proof. intro H. induction 1; constructor; auto. Qed.
Lemma map2_len {A B C} (f:A->B->C) l : forall m, length l = length m -> length (map2 f l m) = length l.
Proof. induction l as [|x l IH]; intros [|y m] E; simpl in *; try lia. now rewrite IH by lia. Qed.
Lemma map2_nth {A B C} (f:A->B->C) a b c l : forall m i, length l = length m -> (i<length l)%nat -> nth i (map2 f l m) c = f (nth i l a) (nth i m b).
Proof. induction l as [|x l IH]; intros [|y m] [|i] E K; simpl in *; try lia; auto. apply IH; lia. Qed.
Definition valid (o:op) d := match o with Mu i j => (i<d)%nat /\ (j<d)%nat | Li _ _ l => forall p, In p l -> (snd p<d)%nat end.
Fixpoint valids (Q:list op) d := match Q with [] => True | o::Q => valid o d /\ valids Q (S d) end.
Lemma wf_ok Q : forall d, wf Q d = true -> valids Q d.
Proof. induction Q as [|o Q IH]; intros d H; simpl; auto. destruct o as [i j|m c l]; simpl in *; apply andb_prop in H; destruct H as [H K]; split; auto.
 - apply andb_prop in H. destruct H as [H L]. apply Nat.ltb_lt in H,L. now split.
 - intros p Hp. rewrite forallb_forall in H. apply Nat.ltb_lt. auto. Qed.
Section Ok.
Variables P Sc : BigZ.t. Hypotheses (HS:(zz Sc = zz P-24)%Z)(HP:(40<=zz P)%Z).
Notation inb := (inb P Sc).
Lemma z0_ok : inb 0 z0. Proof. split; cbn. rewrite Rmult_0_l,Rminus_0_r,Rabs_R0. lra. pose proof (us0 P Sc HS HP). change (BigZ.to_Z 1%bigZ) with 1%Z. lra. Qed.
Lemma tete_ok f n L : Forall2 inb (Rv f (S n)) L -> inb (f n) (tete L). Proof. intro H. inversion H; subst. assumption. Qed.
Lemma conv_ok a b n m A B : (n<m)%nat -> Forall2 inb (Rv a m) A -> Forall2 inb (Rv b (S n)) B -> inb (PS_mult a b n) (dot P Sc B (rev A)).
Proof. intros H HA HB. rewrite <- (sp_conv a b n m H). apply dot_ok; auto. now apply F2_rev. Qed.
Lemma conv_ok' a b n A B : Forall2 inb (Rv a (S n)) A -> Forall2 inb (Rv b (S n)) B -> inb (PS_mult a b n) (dot P Sc B (renv A)).
Proof. intros. rewrite renv_ok. apply conv_ok with (S n); auto. Qed.
Lemma conv_okd a b n m A B : (n<m)%nat -> Forall2 inb (map a (seq 0 m)) A -> Forall2 inb (Rv b (S n)) B -> inb (PS_mult a b n) (dot P Sc B A).
Proof. intros H HA HB. replace (PS_mult a b n) with (sp (Rv b (S n)) (map a (seq 0 m))) by (now rewrite sp_gen by lia). now apply dot_ok. Qed.
Definition okS (n:nat) (f:nat->R) (L:ser) := Forall2 inb (Rv f n) L.
Lemma lcB_ok (E:list ser) l (e:list (nat->R)) n : (forall p, In p l -> inb (nth (snd p) e z_ n) (tete (nth (snd p) E []))) -> forall s M Er, Rabs (s*un P-IZR (zz M))<=IZR (zz Er) ->
 Rabs ((s+lcs l e n)*un P-IZR (zz (fst (lcB E l M Er))))<=IZR (zz (snd (lcB E l M Er))).
Proof. induction l as [|[c i] l IH]; intros H s M Er K; cbn [lcB lcs]. cbn [fst snd]. now rewrite Rplus_0_r. rewrite <- Rplus_assoc. apply IH. intros p Hp. apply H. now right.
 destruct (H (c,i) (or_introl eq_refl)) as [H1 _]. cbn [snd] in H1. rewrite !BigZ.spec_add,!BigZ.spec_mul,BigZ.spec_abs,BigZ.spec_of_Z,!plus_IZR,!mult_IZR,abs_IZR.
 set (x:=nth i e z_ n) in *. set (B:=tete (nth i E [])) in *. replace ((s+IZR c*x)*un P-(IZR (zz M)+IZR c*IZR (zz (bm B)))) with ((s*un P-IZR (zz M))+IZR c*(x*un P-IZR (zz (bm B)))) by ring.
 eapply Rle_trans. apply Rabs_triang. apply Rplus_le_compat; auto. rewrite Rabs_mult. apply Rmult_le_compat_l; auto. apply Rabs_pos. Qed.
Lemma liB_ok m s r : Rabs (s*un P-IZR (zz (fst r)))<=IZR (zz (snd r)) -> inb (/2^m*s) (liB Sc m r).
Proof. destruct r as [M Er]. cbn [fst snd]. intro H. unfold liB. apply mk_ok; auto. assert (D: (0<2^Z.of_nat m)%Z) by (apply p2; lia).
 rewrite BigZ.spec_add,!BigZ.spec_shiftr,!sr,BigZ.spec_of_Z by (rewrite BigZ.spec_of_Z; lia). change (zz 2%bigZ) with 2%Z. apply quot; auto. rewrite <- pow_IZR. pose proof (pow_lt 2 m ltac:(lra)).
 replace (/2^m*s*un P*2^m-IZR (zz M)) with (s*un P-IZR (zz M)) by (field; lra). exact H. Qed.
Lemma co_ok o e E n : valid o (length e) -> Forall2 (okS (S n)) e E -> inb (so o e n) (co P Sc (Nat.eqb n 0) o E).
Proof. intros V H. destruct o as [i j|m c l]; cbn [so co valid] in *.
 - destruct V as [Vi Vj]. rewrite PSm_com. apply conv_ok'; [apply (F2_nth _ _ _ z_ [] j H Vj)|apply (F2_nth _ _ _ z_ [] i H Vi)].
 - apply liB_ok. apply lcB_ok. intros p Hp. apply tete_ok. apply (F2_nth _ _ _ z_ [] _ H). auto.
   unfold cst. destruct n as [|n]; cbn [Nat.eqb].
   + rewrite BigZ.spec_shiftl,Z.shiftl_mul_pow2 by lia. rewrite BigZ.spec_of_Z,mult_IZR. fold (un P). rewrite Rminus_diag_eq,Rabs_R0; auto. change (zz 0%bigZ) with 0%Z. lra.
   + change (zz 0%bigZ) with 0%Z. rewrite Rmult_0_l,Rminus_0_r,Rabs_R0. lra. Qed.
Fixpoint PW (Q:list op) (e:list (nat->R)) (W:list ser) n := match Q,W with [],_ => True | o::Q,w::W => okS n (so o e) w /\ PW Q (so o e::e) W n | _,[] => False end.
Lemma PW_0 Q : forall e, PW Q e (map (fun _ => []) Q) 0. Proof. induction Q; intro e; simpl; auto. split; auto. constructor. Qed.
Lemma passe_ok Q : forall e E W n, valids Q (length e) -> Forall2 (okS (S n)) e E -> PW Q e W n -> PW Q e (fst (passe P Sc (Nat.eqb n 0) Q W E)) (S n) /\ Forall2 (okS (S n)) (runs Q e) (snd (passe P Sc (Nat.eqb n 0) Q W E)).
Proof. induction Q as [|o Q IH]; intros e E W n V H K; cbn [passe]. simpl. auto. destruct V as [V1 V2]. destruct W as [|w W]; [destruct K|]. destruct K as [K1 K2]. cbn [hd tl].
 assert (N: okS (S n) (so o e) (co P Sc (Nat.eqb n 0) o E::w)) by (constructor; auto; now apply co_ok).
 destruct (IH (so o e::e) ((co P Sc (Nat.eqb n 0) o E::w)::E) W n V2 (Forall2_cons _ _ N H) K2) as [I1 I2]. destruct (passe P Sc (Nat.eqb n 0) Q W ((co P Sc (Nat.eqb n 0) o E::w)::E)) as [R' E']. cbn [fst snd] in *. split; auto. split; auto. Qed.
Variables a b : BigZ.t. Hypotheses (a0:(0<=zz a)%Z)(b0:(0<=zz b)%Z).
Definition hr := IZR (zz a)/IZR (2^zz b).
Lemma hr0 : 0<=hr. Proof. apply Rmult_le_pos. now apply IZR_le. apply Rlt_le,Rinv_0_lt_compat,IZR_lt,p2; auto. Qed.
Lemma lin1_ok x X k n : zz k = Z.of_nat (S n) -> inb x X -> inb (hr*x/INR (S n)) (lin Sc a b 1 X k).
Proof. intros E H. assert (K0:(0<zz k)%Z). { rewrite E. lia. } pose proof (lin_ok P Sc HS HP a b 1%bigZ x X k a0 b0 K0 H) as L. change (zz 1%bigZ) with 1%Z in L. rewrite Rmult_1_l,E,<- INR_IZR_INZ in L. exact L. Qed.
Section Val.
Variables (Q:list op) (outs:list nat). Variable y:list R. Hypothesis Ly : length outs = length y. Notation d := (length y).
Hypothesis VQ : valids Q d. Hypothesis VO : forall i, (i<d)%nat -> (nth i outs 0%nat<length Q+d)%nat.
Notation Fs := (Fs Q outs hr y). Notation F := (F Q outs hr y).
Lemma Fs_len : length Fs = d. Proof. unfold Prog.Fs. now rewrite map_length,seq_length. Qed.
Lemma runs_len Q0 : forall e, length (runs Q0 e) = (length Q0+length e)%nat. Proof. induction Q0 as [|o Q0 IH]; intro e; simpl; auto. rewrite IH. simpl. lia. Qed.
Lemma avance_ok n E V k : zz k = Z.of_nat (S n) -> Forall2 (okS (S n)) Fs V -> Forall2 (okS (S n)) (runs Q Fs) E -> Forall2 (okS (S (S n))) Fs (avance Sc a b E k V outs).
Proof. intros Ek H K. pose proof (F2_len _ _ _ H) as LV. rewrite Fs_len in LV. unfold avance. apply (F2_of _ z_ []). rewrite map2_len; [|rewrite Ly; symmetry; exact LV]. rewrite Fs_len. exact LV.
 intros i Hi. rewrite Fs_len in Hi. rewrite (map2_nth _ [] 0%nat); [|rewrite Ly; symmetry; exact LV|eapply Nat.lt_le_trans; [exact Hi|apply Nat.eq_le_incl; exact LV]]. constructor.
 - rewrite nth_Fs,F_S by auto. apply lin1_ok; auto. apply tete_ok. apply (F2_nth _ _ _ z_ [] _ K). rewrite runs_len,Fs_len. auto.
 - apply (F2_nth _ _ _ z_ [] i H). now rewrite Fs_len. Qed.
Lemma jets_ok m : forall n k V W, zz k = Z.of_nat (S n) -> Forall2 (okS (S n)) Fs V -> PW Q Fs W n -> let r := jets P Sc a b Q outs m (Nat.eqb n 0) k V W in Forall2 (okS (S (n+m))) Fs (fst r) /\ PW Q Fs (snd r) (n+m).
Proof. induction m as [|m IH]; intros n k V W Ek H K; cbn [jets]. rewrite Nat.add_0_r. now split.
 destruct (passe_ok Q Fs V W n) as [P1 P2]; auto. rewrite Fs_len. exact VQ. destruct (passe P Sc (Nat.eqb n 0) Q W V) as [W' E]. cbn [fst snd] in *.
 replace (n+S m)%nat with (S n+m)%nat by lia. apply (IH (S n) (BigZ.succ k)). rewrite BigZ.spec_succ. lia. now apply avance_ok. exact P1. Qed.
Theorem jet_ok st N : Forall2 inb y st -> let r := jet P Sc a b Q outs N st in Forall2 (okS (S N)) Fs (fst r) /\ PW Q Fs (snd r) N.
Proof. intro H. unfold jet. apply (jets_ok N 0%nat 1%bigZ). reflexivity. pose proof (F2_len _ _ _ H) as L. apply (F2_of _ z_ []). now rewrite Fs_len,map_length.
 intros i Hi. rewrite Fs_len in Hi. rewrite nth_Fs. rewrite (nth_indep _ [] [z0]) by (rewrite map_length; lia). rewrite (map_nth (fun x => [x]) st z0 i). constructor; [|constructor]. rewrite F_0. apply (F2_nth _ _ _ 0 z0 i H Hi). apply PW_0. Qed.
End Val.
End Ok.
