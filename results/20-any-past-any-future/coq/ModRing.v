(* Justesse des modeles polynomiaux. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool. From Bignums Require Import BigN BigZ. From Coquelicot Require Import Coquelicot.
Require Import Num Gen1 Gen2 Gen3 Gen4 ModCode. Import ListNotations. Open Scope R_scope.
Notation iz c := (IZR (zz c)).
Section Sem.
Variables (P w:BigZ.t)(L:nat). Hypotheses (HP:(0<=zz P)%Z)(Hw:(0<=zz w)%Z).
Variables a b : R. Hypotheses (Ha:Rabs a<=1)(Hb:Rabs b<=1).
Notation u1 := (Num.un P).
Definition om := IZR (2^zz w).
Lemma om1 : 1<=om. Proof. unfold om. apply IZR_le. pose proof (Z.pow_pos_nonneg 2 (zz w) ltac:(lia) Hw). lia. Qed.
Lemma u10 : 0<u1. Proof. unfold Num.un. apply IZR_lt,Z.pow_pos_nonneg; lia. Qed.
Fixpoint er1 (l:list BigZ.t) : R := match l with c::l => iz c+b*er1 l | [] => 0 end.
Fixpoint er2 (l:list (list BigZ.t)) : R := match l with r::l => er1 r+a*er2 l | [] => 0 end.
Fixpoint W1 (l:list BigZ.t) : R := match l with c::l => Rabs (iz c)+om*W1 l | [] => 0 end.
Fixpoint W2 (l:list (list BigZ.t)) : R := match l with r::l => W1 r+om*W2 l | [] => 0 end.
Lemma W1p l : 0<=W1 l. Proof. pose proof om1. induction l as [|c l IH]; cbn [W1]. lra. pose proof (Rabs_pos (iz c)). nra. Qed.
Lemma W2p l : 0<=W2 l. Proof. pose proof om1. induction l as [|c l IH]; cbn [W2]. lra. pose proof (W1p c). nra. Qed.
Lemma mb x y m : Rabs x<=1 -> Rabs y<=m -> Rabs (x*y)<=m. Proof. intros H K. rewrite Rabs_mult. pose proof (Rabs_pos x). pose proof (Rabs_pos y). nra. Qed.
Lemma er1_W l : Rabs (er1 l)<=W1 l.
Proof. pose proof om1. induction l as [|c l IH]; cbn [er1 W1]. rewrite Rabs_R0. lra. eapply Rle_trans; [apply Rabs_triang|]. pose proof (mb b _ _ Hb IH). pose proof (W1p l). nra. Qed.
Lemma er2_W l : Rabs (er2 l)<=W2 l.
Proof. pose proof om1. induction l as [|c l IH]; cbn [er2 W2]. rewrite Rabs_R0. lra. eapply Rle_trans; [apply Rabs_triang|]. pose proof (mb a _ _ Ha IH). pose proof (W2p l). pose proof (er1_W c). nra. Qed.
Lemma nr1_ok l : Rabs (er1 l)<=iz (nr1 l) /\ (0<=zz (nr1 l))%Z.
Proof. induction l as [|c l [IH I0]]; cbn [er1]. rewrite Rabs_R0. split. apply Rle_refl. apply Z.le_refl. change (nr1 (c::l)) with (BigZ.abs c+nr1 l)%bigZ. rewrite BigZ.spec_add,BigZ.spec_abs. split; [|lia]. rewrite plus_IZR,abs_IZR. eapply Rle_trans; [apply Rabs_triang|]. pose proof (mb b _ _ Hb IH). lra. Qed.
Lemma n1_ok l : Rabs (er2 l)<=iz (n1 l) /\ (0<=zz (n1 l))%Z.
Proof. induction l as [|c l [IH I0]]; cbn [er2]. rewrite Rabs_R0. split. apply Rle_refl. apply Z.le_refl. change (n1 (c::l)) with (nr1 c+n1 l)%bigZ. rewrite BigZ.spec_add. destruct (nr1_ok c). split; [|lia]. rewrite plus_IZR. eapply Rle_trans; [apply Rabs_triang|]. pose proof (mb a _ _ Ha IH). lra. Qed.
Lemma shw s : iz (BigZ.shiftl s w) = om*iz s. Proof. rewrite BigZ.spec_shiftl,Z.shiftl_mul_pow2,mult_IZR by auto. unfold om. ring. Qed.
Lemma nrw_ok l : iz (nrw w l) = W1 l.
Proof. induction l as [|c l IH]. reflexivity. change (nrw w (c::l)) with (BigZ.abs c+BigZ.shiftl (nrw w l) w)%bigZ. rewrite BigZ.spec_add,plus_IZR,shw,IH,BigZ.spec_abs,abs_IZR. reflexivity. Qed.
Lemma nw_ok l : iz (nw w l) = W2 l.
Proof. induction l as [|c l IH]. reflexivity. change (nw w (c::l)) with (nrw w c+BigZ.shiftl (nw w l) w)%bigZ. rewrite BigZ.spec_add,plus_IZR,shw,IH,nrw_ok. reflexivity. Qed.
(* un nombre et son modele *)
Definition inm (x:R) (m:mo) := Rabs (x*u1-er2 (pc m))<=iz (pe m) /\ Rabs (er2 (pc m))<=iz (pn m) /\ W2 (pc m)<=iz (pw m).
Lemma mkm_ok x c e : Rabs (x*u1-er2 c)<=iz e -> inm x (mkm w c e).
Proof. intro H. split; [exact H|]. split; cbn [mkm pc pn pw]. apply n1_ok. rewrite nw_ok. lra. Qed.
Lemma e0 x m : inm x m -> 0<=iz (pe m). Proof. intros [H _]. eapply Rle_trans; [apply Rabs_pos|exact H]. Qed.
(* additions, produits tronques *)
Lemma add1_ok x : forall y, er1 (add1 x y) = er1 x+er1 y. Proof. induction x as [|c x IH]; intros [|d y]; cbn [add1 er1]; try ring. rewrite IH,BigZ.spec_add,plus_IZR. ring. Qed.
Lemma add2_ok x : forall y, er2 (add2 x y) = er2 x+er2 y. Proof. induction x as [|c x IH]; intros [|d y]; cbn [add2 er2]; try ring. rewrite IH,add1_ok. ring. Qed.
Lemma omn n : 0</om^n. Proof. pose proof om1. apply Rinv_0_lt_compat,pow_lt. lra. Qed.
Lemma omS n : om*/om^S n = /om^n. Proof. pose proof om1. pose proof (pow_lt om n ltac:(lra)). simpl. field. split; lra. Qed.
Lemma axpy_len c y : forall acc, length (axpy c y acc) = length acc. Proof. induction y as [|d y IH]; intros [|e acc]; cbn [axpy length]; auto. Qed.
Lemma axpy_ok c y : forall acc, Rabs (er1 acc+iz c*er1 y-er1 (axpy c y acc))<=Rabs (iz c)*W1 y*/om^length acc.
Proof. pose proof (Rabs_pos (iz c)) as C0. induction y as [|d y IH]; intros acc; cbn [axpy er1 W1].
 - replace (er1 acc+iz c*0-er1 acc) with 0 by ring. rewrite Rabs_R0. rewrite Rmult_0_r. lra.
 - pose proof (W1p y) as Y0. pose proof (Rabs_pos (iz d)) as D0. pose proof om1. destruct acc as [|e acc].
   + cbn [er1 length pow]. rewrite Rinv_1,Rmult_1_r. replace (0+iz c*(iz d+b*er1 y)-0) with (iz c*er1 (d::y)) by (cbn [er1]; ring). rewrite Rabs_mult. apply Rmult_le_compat_l; auto. apply (er1_W (d::y)).
   + cbn [er1 length]. rewrite BigZ.spec_add,BigZ.spec_mul,plus_IZR,mult_IZR. replace (iz e+b*er1 acc+iz c*(iz d+b*er1 y)-(iz e+iz c*iz d+b*er1 (axpy c y acc))) with (b*(er1 acc+iz c*er1 y-er1 (axpy c y acc))) by ring.
     eapply Rle_trans; [apply (mb b _ _ Hb (IH acc))|]. pose proof (omn (length acc)) as O1. pose proof (omn (S (length acc))) as O2. rewrite <- omS.
     replace (Rabs (iz c)*W1 y*(om*/om^S (length acc))) with (Rabs (iz c)*(om*W1 y)*/om^S (length acc)) by ring. apply Rmult_le_compat_r. lra. apply Rmult_le_compat_l; auto. lra. Qed.
Lemma rm_len x y : forall acc, length (rm x y acc) = length acc.
Proof. induction x as [|c x IH]; intro acc; cbn [rm]; auto. pose proof (axpy_len c y acc) as E. destruct (axpy c y acc) as [|h t]; cbn [length] in *; auto. now rewrite IH. Qed.
Lemma rm_ok x y : forall acc, Rabs (er1 acc+er1 x*er1 y-er1 (rm x y acc))<=W1 x*W1 y*/om^length acc.
Proof. pose proof (W1p y) as Y0. pose proof om1. induction x as [|c x IH]; intro acc; cbn [rm er1 W1].
 - replace (er1 acc+0*er1 y-er1 acc) with 0 by ring. rewrite Rabs_R0. rewrite !Rmult_0_l. lra.
 - pose proof (W1p x) as X0. pose proof (axpy_len c y acc) as E. pose proof (axpy_ok c y acc) as K. destruct (axpy c y acc) as [|h t].
   + destruct acc; [|discriminate]. cbn [er1 length pow]. rewrite Rinv_1,Rmult_1_r. replace (0+(iz c+b*er1 x)*er1 y-0) with (er1 (c::x)*er1 y) by (cbn [er1]; ring). rewrite Rabs_mult. apply Rmult_le_compat; try apply Rabs_pos; [apply (er1_W (c::x))|apply er1_W].
   + destruct acc as [|e acc]; [discriminate|]. cbn [length] in E. injection E as E. cbn [er1 length] in *. replace (length acc) with (length t) in * by lia. specialize (IH t).
     replace (iz e+b*er1 acc+(iz c+b*er1 x)*er1 y-(iz h+b*er1 (rm x y t))) with ((iz e+b*er1 acc+iz c*er1 y-(iz h+b*er1 t))+b*(er1 t+er1 x*er1 y-er1 (rm x y t))) by ring.
     eapply Rle_trans; [apply Rabs_triang|]. pose proof (mb b _ _ Hb IH) as J. rewrite <- omS in J. lra. Qed.
Fixpoint forme (n:nat) (l:list (list BigZ.t)) : Prop := match n,l with O,[] => True | S m,r::l => length r = n /\ forme m l | _,_ => False end.
Lemma paxpy_f r g : forall n acc, forme n acc -> forme n (paxpy r g acc).
Proof. induction g as [|x g IH]; intros n acc F; cbn [paxpy]; auto. destruct acc as [|e acc]; auto. destruct n as [|n]; [destruct F|]. destruct F as [F1 F2]. split. now rewrite rm_len. now apply IH. Qed.
Lemma paxpy_ok r g : forall n acc, forme n acc -> Rabs (er2 acc+er1 r*er2 g-er2 (paxpy r g acc))<=W1 r*W2 g*/om^n.
Proof. pose proof (W1p r) as R0. pose proof om1. induction g as [|x g IH]; intros n acc F; cbn [paxpy er2 W2].
 - replace (er2 acc+er1 r*0-er2 acc) with 0 by ring. rewrite Rabs_R0. rewrite Rmult_0_r. lra.
 - pose proof (W2p g) as G0. destruct acc as [|e acc].
   + destruct n; [|destruct F]. cbn [er2 pow]. rewrite Rinv_1,Rmult_1_r. replace (0+er1 r*(er1 x+a*er2 g)-0) with (er1 r*er2 (x::g)) by (cbn [er2]; ring). rewrite Rabs_mult. apply Rmult_le_compat; try apply Rabs_pos; [apply er1_W|apply (er2_W (x::g))].
   + destruct n as [|n]; [destruct F|]. destruct F as [F1 F2]. cbn [er2]. pose proof (rm_ok r x e) as K. rewrite F1 in K. specialize (IH n acc F2).
     replace (er1 e+a*er2 acc+er1 r*(er1 x+a*er2 g)-(er1 (rm r x e)+a*er2 (paxpy r g acc))) with ((er1 e+er1 r*er1 x-er1 (rm r x e))+a*(er2 acc+er1 r*er2 g-er2 (paxpy r g acc))) by ring.
     eapply Rle_trans; [apply Rabs_triang|]. pose proof (mb a _ _ Ha IH) as J. rewrite <- omS in J. lra. Qed.
Lemma pm_ok f g : forall n acc, forme n acc -> forme n (pm f g acc) /\ Rabs (er2 acc+er2 f*er2 g-er2 (pm f g acc))<=W2 f*W2 g*/om^n.
Proof. pose proof (W2p g) as G0. pose proof om1. induction f as [|c f IH]; intros n acc F; cbn [pm er2 W2].
 - split; auto. replace (er2 acc+0*er2 g-er2 acc) with 0 by ring. rewrite Rabs_R0. rewrite !Rmult_0_l. lra.
 - pose proof (W2p f) as F0. pose proof (paxpy_f c g n acc F) as F'. pose proof (paxpy_ok c g n acc F) as K. destruct (paxpy c g acc) as [|h t].
   + destruct n; [|destruct F']. destruct acc; [|destruct F]. split; [exact I|]. cbn [er2 pow]. rewrite Rinv_1,Rmult_1_r. replace (0+(er1 c+a*er2 f)*er2 g-0) with (er2 (c::f)*er2 g) by (cbn [er2]; ring). rewrite Rabs_mult. apply Rmult_le_compat; try apply Rabs_pos; [apply (er2_W (c::f))|apply er2_W].
   + destruct n as [|n]; [destruct F'|]. destruct F' as [F1 F2]. destruct (IH n t F2) as [I1 I2]. split; [split; auto|]. cbn [er2] in *.
     replace (er2 acc+(er1 c+a*er2 f)*er2 g-(er1 h+a*er2 (pm f g t))) with ((er2 acc+er1 c*er2 g-(er1 h+a*er2 t))+a*(er2 t+er2 f*er2 g-er2 (pm f g t))) by ring.
     eapply Rle_trans; [apply Rabs_triang|]. pose proof (mb a _ _ Ha I2) as J. rewrite <- omS in J. lra. Qed.
Lemma vide_ok n : forme n (vide n) /\ er2 (vide n) = 0.
Proof. induction n as [|n [I1 I2]]; cbn [vide forme er2]. auto. split; [split; auto; apply (repeat_length _ (S n))|]. rewrite I2. assert (Z: forall k, er1 (repeat 0%bigZ k) = 0). { induction k; cbn [repeat er1]; auto. rewrite IHk. change (iz 0%bigZ) with 0. ring. } rewrite Z. ring. Qed.
(* une operation sur chaque coefficient *)
Lemma nbr_ok l : (0<=zz (nbr l))%Z. Proof. induction l as [|c l IH]. apply Z.le_refl. change (nbr (c::l)) with (nbr l+1)%bigZ. rewrite BigZ.spec_add. change (zz 1%bigZ) with 1%Z. lia. Qed.
Lemma nb_ok l : (0<=zz (nb l))%Z. Proof. induction l as [|c l IH]. apply Z.le_refl. change (nb (c::l)) with (nbr c+nb l)%bigZ. rewrite BigZ.spec_add. pose proof (nbr_ok c). lia. Qed.
Lemma map1_ap (f:BigZ.t->BigZ.t) ro l : (forall c, Rabs (iz (f c)-ro*iz c)<=1) -> Rabs (er1 (map f l)-ro*er1 l)<=iz (nbr l).
Proof. intro H. induction l as [|c l IH]; cbn [map er1]. replace (0-ro*0) with 0 by ring. rewrite Rabs_R0. apply Rle_refl. change (nbr (c::l)) with (nbr l+1)%bigZ. rewrite BigZ.spec_add,plus_IZR. change (iz 1%bigZ) with 1.
 replace (iz (f c)+b*er1 (map f l)-ro*(iz c+b*er1 l)) with ((iz (f c)-ro*iz c)+b*(er1 (map f l)-ro*er1 l)) by ring. eapply Rle_trans; [apply Rabs_triang|]. pose proof (H c). pose proof (mb b _ _ Hb IH). lra. Qed.
Lemma map2_ap (f:BigZ.t->BigZ.t) ro l : (forall c, Rabs (iz (f c)-ro*iz c)<=1) -> Rabs (er2 (mapc f l)-ro*er2 l)<=iz (nb l).
Proof. intro H. unfold mapc. induction l as [|c l IH]; cbn [map er2]. replace (0-ro*0) with 0 by ring. rewrite Rabs_R0. apply Rle_refl. change (nb (c::l)) with (nbr c+nb l)%bigZ. rewrite BigZ.spec_add,plus_IZR.
 replace (er1 (map f c)+a*er2 (map (map f) l)-ro*(er1 c+a*er2 l)) with ((er1 (map f c)-ro*er1 c)+a*(er2 (map (map f) l)-ro*er2 l)) by ring. eapply Rle_trans; [apply Rabs_triang|]. pose proof (map1_ap f ro c H). pose proof (mb a _ _ Ha IH). lra. Qed.
Lemma map2_ex (f:BigZ.t->BigZ.t) ro l : (forall c, iz (f c) = ro*iz c) -> er2 (mapc f l) = ro*er2 l.
Proof. intro H. assert (G: forall r, er1 (map f r) = ro*er1 r). { induction r as [|c r IH]; cbn [map er1]. ring. rewrite H,IH. ring. } unfold mapc. induction l as [|r l IH]; cbn [map er2]. ring. rewrite G,IH. ring. Qed.
Lemma sh1 n c : (0<=zz n)%Z -> Rabs (iz (BigZ.shiftr c n)-/IZR (2^zz n)*iz c)<=1.
Proof. intro N. rewrite BigZ.spec_shiftr,Z.shiftr_div_pow2 by auto. pose proof (div_bas (zz c) (2^zz n) ltac:(apply Z.pow_pos_nonneg; lia)) as [B1 B2]. replace (/IZR (2^zz n)*iz c) with (iz c/IZR (2^zz n)) by (unfold Rdiv; ring). apply Rabs_le_between. lra. Qed.
Lemma sh2 n c : (0<=zz n)%Z -> /IZR (2^zz n)*iz c<=iz (BigZ.shiftr c n+1)%bigZ.
Proof. intro N. pose proof (sh1 n c N) as H. apply Rabs_le_between in H. rewrite BigZ.spec_add,plus_IZR. change (iz 1%bigZ) with 1. lra. Qed.
End Sem.
