(* Le concurrent complet : d'un depart permis au triangle y, en suivant le detour universel ; deux cotes gagnent, le troisieme ne change pas. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool Classical. From Coquelicot Require Import Coquelicot.
Require Import Outil26 Gen5 Base30 Chaine30 Conc30 Exis30 Lisse30 Euler30 Flot30 Conv30 Etat30 Limite30 Rot30 Donnee30 Taille30 Triple30 Lcb30 Paire30 Relev35 Cout35 Depart35 Detour35 Detreel35 Piece35 Pres35. Open Scope R_scope.
(* les noeuds *)
Definition va (s c:nat->Z) (j:Z) := (800*c (seg_ j)+s (seg_ j)*(j*j*j))%Z.
Lemma continu_ : forallb (fun q => let j := ju q in (800*cx (seg_ j)+sx (seg_ j)*((j+1)*(j+1)*(j+1)) =? va sx cx (j+1))%Z && (800*cy (seg_ j)+sy (seg_ j)*((j+1)*(j+1)*(j+1)) =? va sy cy (j+1))%Z) (seq 0 190) = true.
Proof. vm_compute. reflexivity. Qed.
Lemma continu q : (q<190)%nat -> (800*cx (seg_ (ju q))+sx (seg_ (ju q))*((ju q+1)*(ju q+1)*(ju q+1)))%Z = va sx cx (ju q+1) /\ (800*cy (seg_ (ju q))+sy (seg_ (ju q))*((ju q+1)*(ju q+1)*(ju q+1)))%Z = va sy cy (ju q+1).
Proof. intro H. pose proof continu_ as C. rewrite forallb_forall in C. specialize (C q ltac:(apply in_seq; lia)). cbv zeta in C. apply andb_true_iff in C. destruct C as [A B]. split; now apply Z.eqb_eq. Qed.
Lemma sommes : zsom 190 (fun q => sx (seg_ (ju q))*(2*ju q+1))%Z = 32006000%Z /\ zsom 190 (fun q => sy (seg_ (ju q))*(2*ju q+1))%Z = 29972000%Z /\ zsom 190 (fun q => (sx (seg_ (ju q))*sx (seg_ (ju q))+sy (seg_ (ju q))*sy (seg_ (ju q)))*(3*(ju q*ju q)+3*ju q+1))%Z = 111115618000000%Z.
Proof. vm_compute. repeat split. Qed.
Lemma zsom_som n f : IZR (zsom n f) = som n (fun q => IZR (f q)). Proof. induction n as [|n IH]; cbn [zsom som]. reflexivity. now rewrite plus_IZR,IH. Qed.
Definition uq (n:nat) := IZR (ju n)/200.
Lemma uq_S n : uq (S n) = IZR (ju n+1)/200. Proof. unfold uq,ju. do 2 f_equal. lia. Qed.
Definition A1 q := IZR (sx (seg_ (ju q)))/10000. Definition A2 q := IZR (sy (seg_ (ju q)))/10000. Definition K1_ q := IZR (cx (seg_ (ju q)))/100000000. Definition K2_ q := IZR (cy (seg_ (ju q)))/100000000.
Lemma val_noeud q : (q<190)%nat -> K1_ q+A1 q*uq q^3 = IZR (va sx cx (ju q))/80000000000 /\ K2_ q+A2 q*uq q^3 = IZR (va sy cy (ju q))/80000000000 /\ K1_ q+A1 q*uq (S q)^3 = IZR (va sx cx (ju (S q)))/80000000000 /\ K2_ q+A2 q*uq (S q)^3 = IZR (va sy cy (ju (S q)))/80000000000.
Proof. intro H. destruct (continu q H) as [a b]. replace (ju (S q)) with (ju q+1)%Z by (unfold ju; lia). rewrite <- a,<- b. rewrite uq_S. unfold K1_,K2_,A1,A2,uq,va. rewrite !plus_IZR,!mult_IZR,!plus_IZR. repeat split; field. Qed.
Section C.
Variables m1 m2 m3 : R. Hypotheses (M1 : 0<m1) (M2 : 0<m2) (M3 : 0<m3).
Notation Kq := (Kq m1 m2 m3). Notation W := (W m1 m2 m3). Notation Ms := (Ms m1 m2 m3). Notation mu := (mu m1 m2 m3). Notation attl := (attl m1 m2 m3). Notation S3 := (S3 m1 m2 m3).
Lemma S3_le f g : (forall e, (e<3)%nat -> f e<=g e) -> S3 f<=S3 g.
Proof. intro H. unfold Piece35.S3. pose proof (mu0 m1 m2 m3 M1 M2 M3 0) as a. pose proof (mu0 m1 m2 m3 M1 M2 M3 1) as b. pose proof (mu0 m1 m2 m3 M1 M2 M3 2) as c. pose proof (Rmult_le_compat_l _ _ _ (Rlt_le _ _ a) (H 0%nat ltac:(lia))). pose proof (Rmult_le_compat_l _ _ _ (Rlt_le _ _ b) (H 1%nat ltac:(lia))). pose proof (Rmult_le_compat_l _ _ _ (Rlt_le _ _ c) (H 2%nat ltac:(lia))). lra. Qed.
Section P.
Variables (h l Tc C0 kp d0 d1:R) (z:vec). Hypotheses (h0 : 0<=h) (l0 : 0<l) (T0 : 0<Tc) (EC : C0*(Ms*Tc) = l*l) (ET : 9*Tc = 2*C0*l) (k2 : kp*kp = 1).
Notation dde := (dde d0 d1). Notation pos := (pos l kp d0 d1 z). Notation nh := (nh kp d0 d1 z). Notation ke := (ke kp d0 d1 z). Notation nz := (nz z).
Lemma pos_v c1 c2 a1 a2 u : ext4 (pos c1 c2 a1 a2 u) (pos (c1+a1*u^3) (c2+a2*u^3) 0 0 u). Proof. intros i Hi. revert i Hi. apply q4; cbn [Piece35.pos]; ring. Qed.
Variable B : nat->nat->R.
Hypothesis HB : forall q e u, (q<190)%nat -> (e<3)%nat -> uq q<=u<=uq (S q) -> 0<nh e (K1_ q) (K2_ q) (A1 q) (A2 q) u /\ 2/3*u^2/nh e (K1_ q) (K2_ q) (A1 q) (A2 q) u<=B e q.
Notation nd n := (pos (IZR (va sx cx (ju n))/80000000000) (IZR (va sy cy (ju n))/80000000000) 0 0 (uq n)).
Definition Ki e q := ke e (A1 q) (A2 q) (uq (S q))-ke e (A1 q) (A2 q) (uq q).
Lemma uq0 n : 1/20<=uq n. Proof. unfold uq,ju. rewrite plus_IZR,<- INR_IZR_INZ. pose proof (pos_INR n). lra. Qed.
Lemma duq n : uq (S n)-uq n = 1/200. Proof. rewrite uq_S. unfold uq. rewrite plus_IZR. field. Qed.
Theorem marche X : rel X -> ext4 X (nd 0%nat) -> forall n, (n<=190)%nat -> exists Z, rel Z /\ ext4 Z (nd n) /\ attl h X Z (C0*S3 (fun e => 2/3*nz e*(uq n-uq 0)+som n (B e)/200+som n (Ki e))+h*Tc*(uq n^3-uq 0^3)+0).
Proof. intros RX EX. induction n as [|n IH]; intro Hn.
 - exists X. split; auto. split; auto. replace (C0*S3 (fun e => 2/3*nz e*(uq 0-uq 0)+som 0 (B e)/200+som 0 (Ki e))+h*Tc*(uq 0^3-uq 0^3)+0) with 0 by (unfold Piece35.S3; cbn [som]; field).
   (* rester sur place ne coute rien : on prend un temps aussi court que l'on veut *)
   intros eta et0. pose proof (Ms0 m1 m2 m3 M1 M2 M3) as sp. assert (w0: 0<=W 0 X). { unfold Base30.W,tr. assert (Q: forall e, (e<3)%nat -> 0<=mu e*(/ns e X+0*/ns e X^2)) by (intros e He; rewrite Rmult_0_l,Rplus_0_r; apply Rmult_le_pos; [apply Rlt_le; now apply mu0|apply Rlt_le,Rinv_0_lt_compat; now apply (RX e He)]). pose proof (Q 0%nat ltac:(lia)). pose proof (Q 1%nat ltac:(lia)). pose proof (Q 2%nat ltac:(lia)). lra. } set (ta := eta/(2*(W 0 X+h+1))). assert (ta0: 0<ta) by (apply Rdiv_lt_0_compat; lra).
   assert (K0: Kq (fun _ => 0) = 0) by (unfold Base30.Kq,tr; cbn [s1 s2]; field; lra). assert (At: attl h X X (0/ta+ta*(W 0 X+h))). { replace (0/ta+ta*(W 0 X+h)) with ((0/ta+ta*(W 0 X+h))*(1-0)+(0-0)) by ring. apply (attl_chemin m1 m2 m3 M1 M2 M3 h 0 1 (fun _ => X) (fun _ _ => 0) (fun _ => ta) (fun _ => 0) (fun _ => 0)); auto; try lra. intros; apply (is_derive_const (V:=R_NormedModule)). intros; apply continuous_const. intros; apply continuous_const. intros; apply continuous_const. intros; apply (is_derive_const (V:=R_NormedModule)). intros u _. rewrite K0. right. ring. }
   destruct (At (eta/2) ltac:(lra)) as [d [d00 Hd]]. exists d. split; auto. intros dl Hdl. apply (atteint_le m1 m2 m3 dl h _ _ (0/ta+ta*(W 0 X+h)+eta/2)); auto. assert (ta*(W 0 X+h)<=eta/2). { apply Rle_trans with (ta*(W 0 X+h+1)). apply Rmult_le_compat_l; lra. right. unfold ta. field. lra. } unfold Rdiv at 1. lra.
 - destruct (IH ltac:(lia)) as [Z [RZ [EZ AZ]]]. destruct (val_noeud n ltac:(lia)) as [v1 [v2 [v3 v4]]]. pose proof (uq0 n) as u0. pose proof (duq n) as du.
   destruct (piece m1 m2 m3 M1 M2 M3 h l Tc C0 kp d0 d1 z h0 l0 T0 EC ET k2 (K1_ n) (K2_ n) (A1 n) (A2 n) (uq n) (uq (S n)) (fun e => B e n) Z ltac:(lra) (fun e He u Hu => HB n e u ltac:(lia) He Hu) RZ) as [Z' [RZ' [EZ' AZ']]].
   { intros i Hi. rewrite (EZ i Hi),(pos_v (K1_ n) (K2_ n) (A1 n) (A2 n) (uq n) i Hi),v1,v2. reflexivity. }
   exists Z'. split; auto. split. { intros i Hi. rewrite (EZ' i Hi),(pos_v (K1_ n) (K2_ n) (A1 n) (A2 n) (uq (S n)) i Hi),v3,v4. reflexivity. }
   eapply attl_le. 2: exact (attl_tr m1 m2 m3 h _ _ _ _ _ AZ AZ'). right. rewrite du. replace (uq (S n)-uq 0) with (uq n-uq 0+1/200) by lra. cbn [som]. unfold Piece35.S3. change (ke 0 (A1 n) (A2 n) (uq (S n))-ke 0 (A1 n) (A2 n) (uq n)) with (Ki 0 n). change (ke 1 (A1 n) (A2 n) (uq (S n))-ke 1 (A1 n) (A2 n) (uq n)) with (Ki 1 n). change (ke 2 (A1 n) (A2 n) (uq (S n))-ke 2 (A1 n) (A2 n) (uq n)) with (Ki 2 n). field. Qed.
End P.
End C.
