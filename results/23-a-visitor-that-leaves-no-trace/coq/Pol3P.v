(* Justesse des modeles polynomiaux a trois parametres. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool. From Bignums Require Import BigN BigZ. From Coquelicot Require Import Coquelicot.
Require Import Num Gen1 Gen2 Gen3 Gen4 ModCode ModRing Pol3. Import ListNotations. Open Scope R_scope.
(* sommes, queues, termes perdus *)
Lemma iza x y : iz (x+y)%bigZ = iz x+iz y. Proof. now rewrite BigZ.spec_add,plus_IZR. Qed.
Lemma izm x y : iz (x*y)%bigZ = iz x*iz y. Proof. now rewrite BigZ.spec_mul,mult_IZR. Qed.
Lemma iz0 : iz 0%bigZ = 0. Proof. reflexivity. Qed.
Lemma tot_c c l : iz (tot (c::l)) = iz c+iz (tot l). Proof. apply iza. Qed.
Lemma tot_a x : forall y, iz (tot (add1 x y)) = iz (tot x)+iz (tot y).
Proof. induction x as [|c x IH]; intros [|d y]; cbn [add1]; rewrite ?tot_c,?IH,?iza; change (iz (tot [])) with 0; ring. Qed.
Lemma skip_a n : forall x y, skipn n (add1 x y) = add1 (skipn n x) (skipn n y).
Proof. induction n as [|n IH]; intros [|c x] [|d y]; cbn [skipn add1]; auto. destruct (skipn n x); reflexivity. Qed.
Notation Tt n B := (iz (tot (skipn n B))). Notation Dd n A B := (iz (perdu n A B)).
Lemma T_a n x y : Tt n (add1 x y) = Tt n x+Tt n y. Proof. now rewrite skip_a,tot_a. Qed.
Lemma T_0 n y : Tt n (0%bigZ::y) = Tt (pred n) y. Proof. destruct n as [|n]; cbn [skipn pred]; auto. rewrite tot_c,iz0. ring. Qed.
Lemma D_c n c A B : Dd n (c::A) B = iz c*Tt n B+Dd (pred n) A B. Proof. cbn [perdu]. now rewrite iza,izm. Qed.
Lemma D_al x : forall n y B, Dd n (add1 x y) B = Dd n x B+Dd n y B.
Proof. induction x as [|c x IH]; intros n [|d y] B; cbn [add1]; rewrite ?D_c,?IH,?iza; change (Dd n [] B) with 0; ring. Qed.
Lemma D_ar A : forall n x y, Dd n A (add1 x y) = Dd n A x+Dd n A y.
Proof. induction A as [|a A IH]; intros n x y. change (0 = 0+0). ring. rewrite !D_c,IH,T_a. ring. Qed.
Lemma D_0l n A B : Dd n (0%bigZ::A) B = Dd (pred n) A B. Proof. rewrite D_c,iz0. ring. Qed.
Lemma D_0r A : forall n B, Dd n A (0%bigZ::B) = Dd (pred n) A B.
Proof. induction A as [|a A IH]; intros n B. reflexivity. now rewrite !D_c,IH,T_0. Qed.
Lemma D_O A B : Dd 0 A B = iz (tot A)*iz (tot B).
Proof. induction A as [|a A IH]. change (0 = 0*iz (tot B)). ring. rewrite D_c,tot_c. cbn [pred skipn]. rewrite IH. ring. Qed.
Lemma D_nr n A : Dd n A [] = 0. Proof. revert n. induction A as [|a A IH]; intro n. reflexivity. rewrite D_c,IH. replace (Tt n []) with 0 by (now destruct n). ring. Qed.
Definition pz (l:P1) := forall c, In c l -> 0<=iz c.
Lemma pz_c c l : pz (c::l) <-> 0<=iz c /\ pz l. Proof. split. intro H. split. apply H. now left. intros d Hd. apply H. now right. intros [H K] d [<-|Hd]; auto. Qed.
Lemma tot_p l : pz l -> 0<=iz (tot l). Proof. induction l as [|c l IH]; intro H. apply Rle_refl. apply pz_c in H as [H1 H2]. rewrite tot_c. specialize (IH H2). lra. Qed.
Lemma skip_p n : forall l, pz l -> pz (skipn n l). Proof. induction n as [|n IH]; intros [|c l] H; cbn [skipn]; auto. apply IH. now apply pz_c in H. Qed.
Lemma T_p n l : pz l -> 0<=Tt n l. Proof. intro H. now apply tot_p,skip_p. Qed.
Lemma D_p A : forall n B, pz A -> pz B -> 0<=Dd n A B.
Proof. induction A as [|a A IH]; intros n B H K. apply Rle_refl. apply pz_c in H as [H1 H2]. rewrite D_c. pose proof (T_p n B K). specialize (IH (pred n) B H2 K). assert (0<=iz a*Tt n B) by now apply Rmult_le_pos. lra. Qed.
Lemma add_p x : forall y, pz x -> pz y -> pz (add1 x y).
Proof. induction x as [|c x IH]; intros [|d y] H K; cbn [add1]; auto. apply pz_c in H as [H1 H2]. apply pz_c in K as [K1 K2]. apply pz_c. split; [rewrite iza; lra|auto]. Qed.
Lemma z_p l : pz l -> pz (0%bigZ::l). Proof. intro H. apply pz_c. split; auto. apply Rle_refl. Qed.
Lemma iabs c : iz (BigZ.abs c) = Rabs (iz c). Proof. now rewrite BigZ.spec_abs,abs_IZR. Qed.
Lemma N1_p l : pz (N1 l). Proof. intros c H. unfold N1 in H. apply in_map_iff in H as [d [<- _]]. rewrite iabs. apply Rabs_pos. Qed.
Lemma N2_p l : pz (N2 l). Proof. induction l as [|r l IH]; cbn [N2]. intros c []. apply add_p. apply N1_p. now apply z_p. Qed.
Lemma N3_p l : pz (N3 l). Proof. induction l as [|r l IH]; cbn [N3]. intros c []. apply add_p. apply N2_p. now apply z_p. Qed.
Section Sem.
Variables a b c : R. Hypotheses (Ha:Rabs a<=1)(Hb:Rabs b<=1)(Hc:Rabs c<=1).
Notation er1 := (er1 b). Notation er2 := (er2 a b).
Fixpoint er3 (l:P3) : R := match l with r::l => er2 r+c*er3 l | [] => 0 end.
Lemma b1 l : Rabs (er1 l)<=iz (tot (N1 l)).
Proof. induction l as [|x l IH]; cbn [ModRing.er1]. rewrite Rabs_R0. apply Rle_refl. change (N1 (x::l)) with (BigZ.abs x::N1 l). rewrite tot_c,iabs. eapply Rle_trans; [apply Rabs_triang|]. pose proof (mb b _ _ Hb IH). lra. Qed.
Lemma b2 l : Rabs (er2 l)<=iz (tot (N2 l)).
Proof. induction l as [|x l IH]; cbn [ModRing.er2 N2]. rewrite Rabs_R0. apply Rle_refl. rewrite tot_a,tot_c,iz0. eapply Rle_trans; [apply Rabs_triang|]. pose proof (mb a _ _ Ha IH). pose proof (b1 x). lra. Qed.
Lemma b3 l : Rabs (er3 l)<=iz (tot (N3 l)).
Proof. induction l as [|x l IH]; cbn [er3 N3]. rewrite Rabs_R0. apply Rle_refl. rewrite tot_a,tot_c,iz0. eapply Rle_trans; [apply Rabs_triang|]. pose proof (mb c _ _ Hc IH). pose proof (b2 x). lra. Qed.
Lemma pr_le x y X Y : Rabs x<=X -> Rabs y<=Y -> Rabs (x*y)<=X*Y. Proof. intros H K. rewrite Rabs_mult. apply Rmult_le_compat; auto using Rabs_pos. Qed.
Lemma axpy3 k y : forall acc, Rabs (er1 acc+iz k*er1 y-er1 (axpy k y acc))<=Rabs (iz k)*Tt (length acc) (N1 y).
Proof. induction y as [|d y IH]; intros acc; cbn [axpy ModRing.er1].
 - replace (er1 acc+iz k*0-er1 acc) with 0 by ring. rewrite Rabs_R0. apply Rmult_le_pos. apply Rabs_pos. apply T_p,N1_p.
 - destruct acc as [|x acc].
   + cbn [ModRing.er1 length skipn]. replace (0+iz k*(iz d+b*er1 y)-0) with (iz k*er1 (d::y)) by (cbn [ModRing.er1]; ring). apply pr_le. lra. apply b1.
   + cbn [ModRing.er1 length]. change (N1 (d::y)) with (BigZ.abs d::N1 y). cbn [skipn]. rewrite iza,izm. replace (iz x+b*er1 acc+iz k*(iz d+b*er1 y)-(iz x+iz k*iz d+b*er1 (axpy k y acc))) with (b*(er1 acc+iz k*er1 y-er1 (axpy k y acc))) by ring. apply mb; auto. Qed.
Lemma rm3 x y : forall acc, Rabs (er1 acc+er1 x*er1 y-er1 (rm x y acc))<=Dd (length acc) (N1 x) (N1 y).
Proof. induction x as [|k x IH]; intro acc; cbn [rm ModRing.er1].
 - replace (er1 acc+0*er1 y-er1 acc) with 0 by ring. rewrite Rabs_R0. apply Rle_refl.
 - change (N1 (k::x)) with (BigZ.abs k::N1 x). rewrite D_c,iabs. pose proof (axpy_len k y acc) as E. pose proof (axpy3 k y acc) as K. destruct (axpy k y acc) as [|h t].
   + destruct acc; [|discriminate]. cbn [ModRing.er1 length pred skipn] in *. rewrite D_O. replace (0+(iz k+b*er1 x)*er1 y-0) with (iz k*er1 y+b*(er1 x*er1 y)) by ring. eapply Rle_trans; [apply Rabs_triang|]. apply Rplus_le_compat. apply pr_le. lra. apply b1. apply mb; auto. apply pr_le; apply b1.
   + destruct acc as [|e acc]; [discriminate|]. cbn [length] in E. injection E as E. cbn [ModRing.er1 length pred] in *. rewrite <- E in K |- *. specialize (IH t).
     replace (iz e+b*er1 acc+(iz k+b*er1 x)*er1 y-(iz h+b*er1 (rm x y t))) with ((iz e+b*er1 acc+iz k*er1 y-(iz h+b*er1 t))+b*(er1 t+er1 x*er1 y-er1 (rm x y t))) by ring.
     eapply Rle_trans; [apply Rabs_triang|]. pose proof (mb b _ _ Hb IH) as J. lra. Qed.
Lemma paxpy3 r g : forall n acc, forme n acc -> Rabs (er2 acc+er1 r*er2 g-er2 (paxpy r g acc))<=Dd n (N1 r) (N2 g).
Proof. induction g as [|x g IH]; intros n acc F; cbn [paxpy ModRing.er2 N2].
 - replace (er2 acc+er1 r*0-er2 acc) with 0 by ring. rewrite Rabs_R0,D_nr. lra.
 - destruct acc as [|e acc].
   + destruct n; [|destruct F]. rewrite D_O,tot_a,tot_c,iz0. cbn [ModRing.er2]. replace (0+er1 r*(er1 x+a*er2 g)-0) with (er1 r*er2 (x::g)) by (cbn [ModRing.er2]; ring). apply pr_le. apply b1. eapply Rle_trans; [apply b2|]. cbn [N2]. rewrite tot_a,tot_c,iz0. lra.
   + destruct n as [|n]; [destruct F|]. destruct F as [F1 F2]. cbn [ModRing.er2]. pose proof (rm3 r x e) as K. rewrite F1 in K. specialize (IH n acc F2). rewrite D_ar,D_0r. cbn [pred].
     replace (er1 e+a*er2 acc+er1 r*(er1 x+a*er2 g)-(er1 (rm r x e)+a*er2 (paxpy r g acc))) with ((er1 e+er1 r*er1 x-er1 (rm r x e))+a*(er2 acc+er1 r*er2 g-er2 (paxpy r g acc))) by ring.
     eapply Rle_trans; [apply Rabs_triang|]. pose proof (mb a _ _ Ha IH) as J. lra. Qed.
Lemma pm3 f g : forall n acc, forme n acc -> forme n (pm f g acc) /\ Rabs (er2 acc+er2 f*er2 g-er2 (pm f g acc))<=Dd n (N2 f) (N2 g).
Proof. induction f as [|k f IH]; intros n acc F; cbn [pm ModRing.er2 N2].
 - split; auto. replace (er2 acc+0*er2 g-er2 acc) with 0 by ring. rewrite Rabs_R0. apply Rle_refl.
 - pose proof (paxpy_f k g n acc F) as F'. pose proof (paxpy3 k g n acc F) as K. rewrite D_al,D_0l. destruct (paxpy k g acc) as [|h t].
   + destruct n; [|destruct F']. destruct acc; [|destruct F]. split; [exact I|]. cbn [ModRing.er2 pred] in *. rewrite !D_O in *. replace (0+(er1 k+a*er2 f)*er2 g-0) with (er1 k*er2 g+a*(er2 f*er2 g)) by ring. eapply Rle_trans; [apply Rabs_triang|]. apply Rplus_le_compat. apply pr_le; [apply b1|apply b2]. apply mb; auto. apply pr_le; apply b2.
   + destruct n as [|n]; [destruct F'|]. destruct F' as [F1 F2]. destruct (IH n t F2) as [I1 I2]. split; [split; auto|]. cbn [ModRing.er2 pred] in *.
     replace (er2 acc+(er1 k+a*er2 f)*er2 g-(er1 h+a*er2 (pm f g t))) with ((er2 acc+er1 k*er2 g-(er1 h+a*er2 t))+a*(er2 t+er2 f*er2 g-er2 (pm f g t))) by ring.
     eapply Rle_trans; [apply Rabs_triang|]. pose proof (mb a _ _ Ha I2) as J. lra. Qed.
Fixpoint forme3 (n:nat) (l:P3) : Prop := match n,l with O,[] => True | S m,r::l => forme (S m) r /\ forme3 m l | _,_ => False end.
Lemma qaxpy_f r g : forall n acc, forme3 n acc -> forme3 n (qaxpy r g acc).
Proof. induction g as [|x g IH]; intros n acc F; cbn [qaxpy]; auto. destruct acc as [|e acc]; auto. destruct n as [|n]; [destruct F|]. destruct F as [F1 F2]. split. now apply pm3. now apply IH. Qed.
Lemma qaxpy3 r g : forall n acc, forme3 n acc -> Rabs (er3 acc+er2 r*er3 g-er3 (qaxpy r g acc))<=Dd n (N2 r) (N3 g).
Proof. induction g as [|x g IH]; intros n acc F; cbn [qaxpy er3 N3].
 - replace (er3 acc+er2 r*0-er3 acc) with 0 by ring. rewrite Rabs_R0,D_nr. lra.
 - destruct acc as [|e acc].
   + destruct n; [|destruct F]. rewrite D_O,tot_a,tot_c,iz0. cbn [er3]. replace (0+er2 r*(er2 x+c*er3 g)-0) with (er2 r*er3 (x::g)) by (cbn [er3]; ring). apply pr_le. apply b2. eapply Rle_trans; [apply b3|]. cbn [N3]. rewrite tot_a,tot_c,iz0. lra.
   + destruct n as [|n]; [destruct F|]. destruct F as [F1 F2]. cbn [er3]. pose proof (proj2 (pm3 r x (S n) e F1)) as K. specialize (IH n acc F2). rewrite D_ar,D_0r. cbn [pred].
     replace (er2 e+c*er3 acc+er2 r*(er2 x+c*er3 g)-(er2 (pm r x e)+c*er3 (qaxpy r g acc))) with ((er2 e+er2 r*er2 x-er2 (pm r x e))+c*(er3 acc+er2 r*er3 g-er3 (qaxpy r g acc))) by ring.
     eapply Rle_trans; [apply Rabs_triang|]. pose proof (mb c _ _ Hc IH) as J. lra. Qed.
Lemma qm3 f g : forall n acc, forme3 n acc -> forme3 n (qm f g acc) /\ Rabs (er3 acc+er3 f*er3 g-er3 (qm f g acc))<=Dd n (N3 f) (N3 g).
Proof. induction f as [|k f IH]; intros n acc F; cbn [qm er3 N3].
 - split; auto. replace (er3 acc+0*er3 g-er3 acc) with 0 by ring. rewrite Rabs_R0. apply Rle_refl.
 - pose proof (qaxpy_f k g n acc F) as F'. pose proof (qaxpy3 k g n acc F) as K. rewrite D_al,D_0l. destruct (qaxpy k g acc) as [|h t].
   + destruct n; [|destruct F']. destruct acc; [|destruct F]. split; [exact I|]. cbn [er3 pred] in *. rewrite !D_O in *. replace (0+(er2 k+c*er3 f)*er3 g-0) with (er2 k*er3 g+c*(er3 f*er3 g)) by ring. eapply Rle_trans; [apply Rabs_triang|]. apply Rplus_le_compat. apply pr_le; [apply b2|apply b3]. apply mb; auto. apply pr_le; apply b3.
   + destruct n as [|n]; [destruct F'|]. destruct F' as [F1 F2]. destruct (IH n t F2) as [I1 I2]. split; [split; auto|]. cbn [er3 pred] in *.
     replace (er3 acc+(er2 k+c*er3 f)*er3 g-(er2 h+c*er3 (qm f g t))) with ((er3 acc+er2 k*er3 g-(er2 h+c*er3 t))+c*(er3 t+er3 f*er3 g-er3 (qm f g t))) by ring.
     eapply Rle_trans; [apply Rabs_triang|]. pose proof (mb c _ _ Hc I2) as J. lra. Qed.
Lemma vide3_ok n : forme3 n (vide3 n) /\ er3 (vide3 n) = 0.
Proof. induction n as [|n [I1 I2]]; cbn [vide3 forme3 er3]. auto. destruct (vide_ok a b (S n)) as [V1 V2]. split. split; auto. rewrite I2,V2. ring. Qed.
Lemma add3_ok x : forall y, er3 (add3 x y) = er3 x+er3 y. Proof. induction x as [|r x IH]; intros [|s y]; cbn [add3 er3]; try ring. rewrite IH,add2_ok. ring. Qed.
Lemma nb3_c r l : iz (nb3 (r::l)) = iz (nb r)+iz (nb3 l). Proof. apply iza. Qed.
Lemma map3_ap (f:BigZ.t->BigZ.t) ro l : (forall x, Rabs (iz (f x)-ro*iz x)<=1) -> Rabs (er3 (map3 f l)-ro*er3 l)<=iz (nb3 l).
Proof. intro H. unfold map3. induction l as [|r l IH]; cbn [map er3]. replace (0-ro*0) with 0 by ring. rewrite Rabs_R0. apply Rle_refl. rewrite nb3_c.
 replace (er2 (mapc f r)+c*er3 (map (mapc f) l)-ro*(er2 r+c*er3 l)) with ((er2 (mapc f r)-ro*er2 r)+c*(er3 (map (mapc f) l)-ro*er3 l)) by ring. eapply Rle_trans; [apply Rabs_triang|]. pose proof (map2_ap a b Ha Hb f ro r H). pose proof (mb c _ _ Hc IH). lra. Qed.
Lemma map3_ex (f:BigZ.t->BigZ.t) ro l : (forall x, iz (f x) = ro*iz x) -> er3 (map3 f l) = ro*er3 l.
Proof. intro H. unfold map3. induction l as [|r l IH]; cbn [map er3]. ring. rewrite (map2_ex a b f ro r H),IH. ring. Qed.
End Sem.
