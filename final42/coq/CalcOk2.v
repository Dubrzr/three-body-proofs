(* Justesse des calculs de Calc.v, seconde partie : pentes, majorants, valeurs finales, tubes. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool. From Bignums Require Import BigZ. From Coquelicot Require Import Coquelicot.
Require Import Num Suite Reste Prog Pentes Calc CalcOk.
Import ListNotations. Open Scope R_scope.
Notation vz l := (map vq l).
Lemma vq0 : vq 0%bigZ = 0. Proof. unfold vq. change (zz 0%bigZ) with 0%Z. unfold Rdiv. ring. Qed.
Lemma nth_vq l i : nth i (vz l) 0 = vq (nth i l 0%bigZ). Proof. rewrite <- vq0. apply map_nth. Qed.
Lemma vq_scal c x : vq (BigZ.of_Z (Z.abs c)*x)%bigZ = Rabs (IZR c)*vq x. Proof. unfold vq. rewrite BigZ.spec_mul,BigZ.spec_of_Z,mult_IZR,abs_IZR. unfold Rdiv. ring. Qed.
Lemma vq_shr x m : vq x/2^m <= vq (BigZ.succ (BigZ.shiftr x (BigZ.of_Z (Z.of_nat m)))).
Proof. unfold vq. rewrite BigZ.spec_succ,BigZ.spec_shiftr,BigZ.spec_of_Z. pose proof (succ_div (zz x) (Z.of_nat m) ltac:(lia)) as H. rewrite <- pow_IZR in H. pose proof q0. pose proof (pow_lt 2 m ltac:(lra)).
 replace (IZR (zz x)/IZR (2^40)/2^m) with (IZR (zz x)/2^m/IZR (2^40)) by (field; split; lra). apply Rmult_le_compat_r; auto. apply Rlt_le,Rinv_0_lt_compat; auto. Qed.
Definition dom (m:list R) (e:list BigZ.t) := forall i, 0<=nth i m 0<=vq (nth i e 0%bigZ).
Lemma lcM_ok l m e : dom m e -> forall acc, vq acc+lcm l m<=vq (lcM l e acc).
Proof. intro H. induction l as [|[c i] l IH]; intro acc; cbn [lcm lcM]. lra. eapply Rle_trans; [|apply IH]. rewrite vq_add,vq_scal. destruct (H i) as [_ K]. pose proof (Rmult_le_compat_l _ _ _ (Rabs_pos (IZR c)) K). lra. Qed.
Lemma lcm_pos l m e : dom m e -> 0<=lcm l m. Proof. intro H. induction l as [|[c i] l IH]; cbn [lcm]. lra. destruct (H i) as [K _]. pose proof (Rmult_le_pos _ _ (Rabs_pos (IZR c)) K). lra. Qed.
Lemma dom_cons m e x X : 0<=x<=vq X -> dom m e -> dom (x::m) (X::e). Proof. intros H K [|i]; cbn [nth]; auto. Qed.
Lemma moB_ok o m e : dom m e -> 0<=mo o m<=vq (moB o e).
Proof. intro H. destruct o as [i j|q c l]; cbn [mo moB].
 - destruct (H i),(H j). split. now apply Rmult_le_pos. now apply mq_le.
 - pose proof (lcm_pos l m e H) as L. pose proof (Rabs_pos (IZR c)). split. apply Rmult_le_pos. apply Rlt_le,p2p. lra. eapply Rle_trans; [|apply vq_shr]. unfold Rdiv. rewrite Rmult_comm. apply Rmult_le_compat_r. apply Rlt_le,p2p.
   eapply Rle_trans; [|apply lcM_ok; exact H]. apply Rplus_le_compat_r. unfold vq. rewrite BigZ.spec_shiftl,Z.shiftl_mul_pow2 by (cbn; lia). rewrite BigZ.spec_of_Z. change (zz 40%bigZ) with 40%Z. rewrite mult_IZR,abs_IZR. pose proof q0. right. field. lra. Qed.
Lemma runB_ok Q : forall m e, dom m e -> dom (runm Q m) (runB Q e). Proof. induction Q as [|o Q IH]; intros m e H; cbn [runm runB]; auto. apply IH. apply dom_cons; auto. now apply moB_ok. Qed.
Lemma modB_ok o m w e f : dom m e -> dom w f -> 0<=mod_ o m w<=vq (modB o e f).
Proof. intros H K. destruct o as [i j|q c l]; cbn [mod_ modB].
 - destruct (H i),(H j),(K i),(K j). split. pose proof (Rmult_le_pos (nth i w 0) (nth j m 0) ltac:(auto) ltac:(auto)). pose proof (Rmult_le_pos (nth j w 0) (nth i m 0) ltac:(auto) ltac:(auto)). lra. rewrite vq_add. apply Rplus_le_compat; now apply mq_le.
 - pose proof (lcm_pos l w f K) as L. split. apply Rmult_le_pos; auto. apply Rlt_le,p2p. eapply Rle_trans; [|apply vq_shr]. unfold Rdiv. rewrite Rmult_comm. apply Rmult_le_compat_r. apply Rlt_le,p2p. eapply Rle_trans; [|apply lcM_ok; exact K]. rewrite vq0. lra. Qed.
Lemma rundB_ok Q : forall m w e f, dom m e -> dom w f -> dom (runmd Q m w) (rundB Q e f). Proof. induction Q as [|o Q IH]; intros m w e f H K; cbn [runmd rundB]; auto. apply IH; apply dom_cons; auto. now apply moB_ok. now apply modB_ok. Qed.
Lemma leL_ok x : forall y, leL x y = true -> length x = length y /\ forall i, vq (nth i x 0%bigZ)<=vq (nth i y 0%bigZ).
Proof. induction x as [|u x IH]; intros [|v y] H; simpl in H; try discriminate. split; auto. intros [|i]; lra. apply andb_prop in H. destruct H as [H K]. destruct (IH y K) as [L M]. split. simpl. now rewrite L. intros [|i]; cbn [nth]; auto. apply vq_mon. now apply leb_le. Qed.
Lemma posL_ok x : posL x = true -> dom (vz x) x.
Proof. intros H i. rewrite nth_vq. split; [|lra]. destruct (Nat.ltb_spec i (length x)) as [L|L]; [|rewrite nth_overflow,vq0 by lia; lra]. unfold posL in H. rewrite forallb_forall in H. specialize (H _ (nth_In x 0%bigZ L)). apply leb_le in H. change (zz 0%bigZ) with 0%Z in H.
 unfold vq. apply Rmult_le_pos. now apply IZR_le. apply Rlt_le,Rinv_0_lt_compat,q0. Qed.
Section Ok2.
Variables P Sc : BigZ.t. Hypotheses (HS:(zz Sc = zz P-24)%Z)(HP:(40<=zz P)%Z).
Notation inb := (inb P Sc). Notation okS := (okS P Sc).
Definition okD n (f:nat->R) (L:ser) := exists m, (n<m)%nat /\ Forall2 inb (map f (seq 0 m)) L.
Lemma okS_D m n f L : okS m f L -> (n<m)%nat -> okD n f (rev L). Proof. intros H K. exists m. split; auto. rewrite <- Rv_rev. now apply F2_rev. Qed.
Lemma cod_ok o e e' k E H n : valid o (length e) -> length e' = length e -> length k = length e -> Forall2 (okD n) e E -> Forall2 (okD n) e' E -> Forall2 (okS (S n)) k H -> inb (sod o e e' k n) (cod P Sc o E H).
Proof. intros V L1 L2 A A' K. destruct o as [i j|m c l]; cbn [sod cod valid] in *.
 - destruct V as [Vi Vj]. apply plus_ok; auto; rewrite PSm_com.
   + pose proof (F2_nth _ _ _ z_ [] j A Vj) as X. red in X. destruct X as [m [M1 M2]]. apply (conv_okd P Sc HS HP _ _ n m); auto. apply (F2_nth _ _ _ z_ [] i K). now rewrite L2.
   + pose proof (F2_nth _ _ _ z_ [] i A' ltac:(now rewrite L1)) as X. red in X. destruct X as [m [M1 M2]]. apply (conv_okd P Sc HS HP _ _ n m); auto. apply (F2_nth _ _ _ z_ [] j K). now rewrite L2.
 - apply liB_ok; auto. replace (lcs l k n) with (0+lcs l k n) by ring. apply (lcB_ok P Sc H l k n). intros p Hp. eapply tete_ok. apply (F2_nth _ _ _ z_ [] _ K). rewrite L2. auto. change (zz 0%bigZ) with 0%Z. rewrite Rmult_0_l,Rminus_0_r,Rabs_R0. lra. Qed.
Fixpoint PV (Q:list op) (e:list (nat->R)) (W:list ser) n := match Q,W with [],_ => True | o::Q,w::W => okD n (so o e) w /\ PV Q (so o e::e) W n | _,[] => False end.
Fixpoint PWD (Q:list op) (e e' k:list (nat->R)) (W:list ser) n := match Q,W with [],_ => True | o::Q,w::W => okS n (sod o e e' k) w /\ PWD Q (so o e::e) (so o e'::e') (sod o e e' k::k) W n | _,[] => False end.
Lemma PWD_0 Q : forall e e' k, PWD Q e e' k (map (fun _ => []) Q) 0. Proof. induction Q; intros; simpl; auto. split; auto. constructor. Qed.
Lemma PW_V Q : forall e W m n, PW P Sc Q e W m -> (n<m)%nat -> PV Q e (map (@rev bo) W) n.
Proof. induction Q as [|o Q IH]; intros e W m n H L; cbn [PV]; auto. destruct W as [|w W]; cbn [PW map] in *. destruct H. destruct H as [H K]. split. now apply (okS_D m). now apply (IH _ _ m). Qed.
Lemma passeD_ok Q : forall e e' k E H WV W n, valids Q (length e) -> length e' = length e -> length k = length e -> Forall2 (okD n) e E -> Forall2 (okD n) e' E -> PV Q e WV n -> PV Q e' WV n -> Forall2 (okS (S n)) k H -> PWD Q e e' k W n ->
 PWD Q e e' k (fst (passeD P Sc Q WV E W H)) (S n) /\ Forall2 (okS (S n)) (rund Q e e' k) (snd (passeD P Sc Q WV E W H)).
Proof. induction Q as [|o Q IH]; intros e e' k E H WV W n V L1 L2 A A' B B' K D; cbn [passeD]. simpl. auto. destruct V as [V1 V2]. destruct W as [|w W]; [destruct D|]. destruct D as [D1 D2]. destruct WV as [|v WV]; [destruct B|]. destruct B as [G1 G2]. destruct B' as [G1' G2']. cbn [hd tl].
 assert (N: okS (S n) (sod o e e' k) (cod P Sc o E H::w)) by (constructor; auto; now apply cod_ok).
 match goal with |- context [passeD P Sc Q WV ?A1 W ?B1] => destruct (IH (so o e::e) (so o e'::e') (sod o e e' k::k) A1 B1 WV W n V2 ltac:(simpl; now rewrite L1) ltac:(simpl; now rewrite L2) (Forall2_cons _ _ G1 A) (Forall2_cons _ _ G1' A') G2 G2' (Forall2_cons _ _ N K) D2) as [I1 I2]; destruct (passeD P Sc Q WV A1 W B1) as [R' H'] end.
 cbn [fst snd] in *. split; [split; [exact N|exact I1]|exact I2]. Qed.
Variables a b : BigZ.t. Hypotheses (a0:(0<=zz a)%Z)(b0:(0<=zz b)%Z).
Notation hr := (hr a b).
(* somme finale et reste *)
Lemma sl_Rv f n : sl (Rv f (S n)) = sum_f_R0 f n. Proof. induction n as [|n IH]. simpl. ring. rewrite tech5,<- IH. cbn [Rv sl]. ring. Qed.
Lemma vq_un z : (IZR (zz z)/IZR (2^40))*un P = IZR (zz (BigZ.shiftl z (P-40))). 
Proof. rewrite BigZ.spec_shiftl,Z.shiftl_mul_pow2 by (rewrite BigZ.spec_sub; change (zz 40%bigZ) with 40%Z; lia). rewrite BigZ.spec_sub. change (zz 40%bigZ) with 40%Z. unfold un. replace (2^zz P)%Z with (2^40*2^(zz P-40))%Z by (rewrite <- Z.pow_add_r by lia; f_equal; lia). rewrite !mult_IZR. pose proof q0. field. lra. Qed.
Lemma p8Z n : (/8)^n = /IZR (2^(3*Z.of_nat n)). Proof. rewrite pow_inv. f_equal. replace (3*Z.of_nat n)%Z with (Z.of_nat (3*n)) by lia. rewrite <- pow_IZR,pow_mult. f_equal. simpl. lra. Qed.
Lemma fin1_ok N n1 (fs:list (nat->R)) V Z : zz n1 = (3*Z.of_nat (S N))%Z -> Forall2 (okS (S N)) fs V -> length Z = length fs -> (forall i, borne (nth i fs z_) (vq (nth i Z 0%bigZ))) -> Forall2 inb (map (fun f => PSeries f 1) fs) (fin1 P Sc n1 V Z).
Proof. intros E H LZ B. pose proof (F2_len _ _ _ H) as LV. unfold fin1. assert (LL: length V = length Z) by (rewrite LZ; symmetry; exact LV). apply (F2_of _ 0 z0). rewrite map_length,map2_len; auto.
 intros i Hi. rewrite map_length in Hi. rewrite (map2_nth _ [] 0%bigZ); [|exact LL|eapply Nat.lt_le_trans; [exact Hi|apply Nat.eq_le_incl; exact LV]]. rewrite (nth_indep _ 0 (PSeries z_ 1)) by (now rewrite map_length). rewrite (map_nth (fun f => PSeries f 1) fs z_ i). set (f:=nth i fs z_). set (z:=nth i Z 0%bigZ).
 apply elarg_ok with (0+sum_f_R0 f N); auto.
 - rewrite <- sl_Rv. apply som_ok; auto. apply (F2_nth _ _ _ z_ [] i H Hi). change (zz 0%bigZ) with 0%Z. rewrite Rmult_0_l,Rminus_0_r,Rabs_R0. lra.
 - assert (S8: Rabs 1<8) by (rewrite Rabs_R1; lra). pose proof (reste f (vq z) 1 N (B i) S8) as R. rewrite (sum_eq (fun k => f k*1^k) f N) in R by (intros; rewrite pow1; ring). rewrite Rplus_0_l. rewrite Rabs_R1 in R. unfold Rdiv in R at 1. rewrite Rmult_1_l,p8Z in R.
   pose proof (un0 P HP) as U. apply Rle_trans with (/IZR (2^(3*Z.of_nat (S N)))*vq z*un P). apply Rmult_le_compat_r; lra. rewrite Rmult_assoc. unfold vq. rewrite vq_un. rewrite BigZ.spec_succ,BigZ.spec_shiftr,E. rewrite Rmult_comm. apply succ_div. lia. Qed.
Lemma tube_ok x X z y : inb x X -> Rabs (y-x)<=(vq z-Rabs x)/8 -> inb y (elarg Sc X (BigZ.succ (BigZ.shiftr (BigZ.shiftl z (P-40)-BigZ.abs (bm X)+be X) 3))).
Proof. intros H K. apply elarg_ok with x; auto. pose proof (un0 P HP) as U. destruct H as [H _]. apply Rle_trans with ((vq z-Rabs x)/8*un P). apply Rmult_le_compat_r; lra. rewrite BigZ.spec_succ,BigZ.spec_shiftr. change (zz 3%bigZ) with 3%Z.
 eapply Rle_trans; [|apply succ_div; lia]. change (IZR (2^3)) with 8. rewrite BigZ.spec_add,BigZ.spec_sub,BigZ.spec_abs,plus_IZR,minus_IZR,abs_IZR,<- vq_un. unfold vq.
 assert (A: Rabs (IZR (zz (bm X)))<=Rabs x*un P+IZR (zz (be X))). { rewrite <- (Rabs_right (un P)) at 1 by lra. rewrite <- Rabs_mult. replace (IZR (zz (bm X))) with (x*un P-(x*un P-IZR (zz (bm X)))) by ring. eapply Rle_trans. apply Rabs_triang. rewrite Rabs_Ropp. lra. } lra. Qed.
End Ok2.
