(* Boules : le reel x est represente par (m,e,a) avec |x 2^P - m| <= e et |m|+e <= a 2^S, S = P-24. Entiers exacts, arrondis explicites. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List. From Bignums Require Import BigZ. From Coquelicot Require Import Coquelicot.
Import ListNotations. Open Scope R_scope.
Notation zz := BigZ.to_Z.
Record bo := Bo { bm:BigZ.t; be:BigZ.t; ba:BigZ.t }.
Section Boules.
Variables P S : BigZ.t.
Section Code. Local Open Scope bigZ_scope.
Definition mk m e := Bo m e (BigZ.succ (BigZ.shiftr (BigZ.abs m+e) S)).
Definition finir M E := mk (BigZ.shiftr M P) (BigZ.shiftr E 24+2).
Fixpoint dota (A B:list bo) (M E:BigZ.t) := match A with [] => finir M E | Bo m e a::A => match B with [] => finir M E | Bo n f b::B => dota A B (M+m*n) (E+(a*f+e*b)) end end.
Definition dot A B := dota A B 0 0.
Definition plus x y := mk (bm x+bm y) (be x+be y).
Definition opp x := Bo (-bm x) (be x) (ba x).
Definition mul x y := dota [x] [y] 0 0.
Definition lin (a b1 c:BigZ.t) (x:bo) (k:BigZ.t) := let d := BigZ.shiftl k b1 in mk (a*(c*bm x)/d) (a*(BigZ.abs c*be x)/d+2).
Definition comb (a b1 c1 c2 c3:BigZ.t) (x1 x2 x3:bo) (k:BigZ.t) := let d := BigZ.shiftl k b1 in
  mk (a*(c1*bm x1+c2*bm x2+c3*bm x3)/d) (a*(BigZ.abs c1*be x1+BigZ.abs c2*be x2+BigZ.abs c3*be x3)/d+2).
Fixpoint som (L:list bo) (M E:BigZ.t) := match L with Bo m e _::L => som L (M+m) (E+e) | [] => mk M E end.
Fixpoint horn (L:list bo) (s:bo) (acc:bo) := match L with c::L => horn L s (plus (mul acc s) c) | [] => acc end.
Definition elarg x r := mk (bm x) (be x+r).
End Code.
Hypothesis HS : (zz S = zz P-24)%Z. Hypothesis HP : (40 <= zz P)%Z.
Definition un := IZR (2^zz P).
Definition us := IZR (2^zz S).
Definition inb (x:R) (b:bo) := Rabs (x*un-IZR (zz (bm b))) <= IZR (zz (be b)) /\ IZR (Z.abs (zz (bm b)))+IZR (zz (be b)) <= IZR (zz (ba b))*us.
Lemma un0 : 0 < un. Proof. unfold un. apply IZR_lt, Z.pow_pos_nonneg; lia. Qed.
Lemma us0 : 0 < us. Proof. unfold us. apply IZR_lt, Z.pow_pos_nonneg; lia. Qed.
Lemma un_us : un = us*IZR (2^24). Proof. unfold un,us. rewrite <- mult_IZR, <- Z.pow_add_r by lia. do 2 f_equal. lia. Qed.
Lemma div_bas (a d:Z) : (0<d)%Z -> IZR (a/d) <= IZR a/IZR d < IZR (a/d)+1.
Proof. intro H. pose proof (Z.div_mod a d ltac:(lia)) as E. pose proof (Z.mod_pos_bound a d H) as [B1 B2]. assert (D: 0<IZR d) by now apply IZR_lt.
 apply IZR_le in B1. apply IZR_lt in B2. rewrite E at 2 3. rewrite plus_IZR,mult_IZR. replace ((IZR d*IZR (a/d)+IZR (a mod d))/IZR d) with (IZR (a/d)+IZR (a mod d)/IZR d) by (field; lra).
 split. assert (0<=IZR (a mod d)/IZR d) by (apply Rmult_le_pos; [lra|apply Rlt_le,Rinv_0_lt_compat; lra]). lra.
 apply Rplus_lt_compat_l. apply (Rmult_lt_reg_r (IZR d)); auto. unfold Rdiv. rewrite Rmult_assoc,Rinv_l; lra. Qed.
Lemma sr (a n:Z) : (0<=n)%Z -> Z.shiftr a n = (a/2^n)%Z. Proof. intro. now apply Z.shiftr_div_pow2. Qed.
Lemma p2 n : (0<=n)%Z -> (0<2^n)%Z. Proof. intro. apply Z.pow_pos_nonneg; lia. Qed.
Lemma mk_ok x m e : Rabs (x*un-IZR (zz m)) <= IZR (zz e) -> inb x (mk m e).
Proof. intro H. unfold mk. split; cbn [bm be ba]; auto. rewrite BigZ.spec_succ,BigZ.spec_shiftr,BigZ.spec_add,BigZ.spec_abs. rewrite sr by lia. rewrite <- plus_IZR.
 pose proof (div_bas (Z.abs (zz m)+zz e) (2^zz S) (p2 (zz S) ltac:(lia))) as [_ B]. unfold us. pose proof us0 as U. unfold us in U. rewrite plus_IZR with (m := 1%Z). apply Rlt_le in B.
 apply Rmult_le_compat_r with (r := IZR (2^zz S)) in B; [|lra]. unfold Rdiv in B. rewrite Rmult_assoc,Rinv_l,Rmult_1_r in B by lra. exact B. Qed.
Lemma e_pos x b : inb x b -> 0 <= IZR (zz (be b)). Proof. intros [H _]. pose proof (Rabs_pos (x*un-IZR (zz (bm b)))). lra. Qed.
Lemma terme x y b c : inb x b -> inb y c -> Rabs (x*y*(un*un)-IZR (zz (bm b)*zz (bm c))) <= IZR (zz (ba b)*zz (be c)+zz (be b)*zz (ba c))*us.
Proof. intros Hx Hy. pose proof (e_pos _ _ Hx) as px. pose proof (e_pos _ _ Hy) as py. destruct Hx as [H1 H2]. destruct Hy as [H3 H4]. rewrite plus_IZR,!mult_IZR. rewrite abs_IZR in H2,H4.
 set (m := IZR (zz (bm b))) in *. set (n := IZR (zz (bm c))) in *. set (e := IZR (zz (be b))) in *. set (f := IZR (zz (be c))) in *. set (a := IZR (zz (ba b))) in *. set (g := IZR (zz (ba c))) in *.
 replace (x*y*(un*un)-m*n) with ((x*un-m)*(y*un)+m*(y*un-n)) by ring. eapply Rle_trans; [apply Rabs_triang|]. rewrite (Rabs_mult (x*un-m) (y*un)),(Rabs_mult m (y*un-n)).
 assert (A: Rabs (y*un) <= g*us). { replace (y*un) with ((y*un-n)+n) by ring. eapply Rle_trans; [apply Rabs_triang|]. lra. }
 assert (B: Rabs m <= a*us) by lra. pose proof (Rabs_pos m). pose proof (Rabs_pos (y*un)). pose proof (Rabs_pos (x*un-m)). pose proof (Rabs_pos (y*un-n)).
 assert (T1: Rabs (x*un-m)*Rabs (y*un) <= e*(g*us)) by (apply Rmult_le_compat; lra). assert (T2: Rabs m*Rabs (y*un-n) <= a*us*f) by (apply Rmult_le_compat; lra). replace ((a*f+e*g)*us) with (e*(g*us)+a*us*f) by ring. lra. Qed.
Lemma finir_ok s M E : Rabs (s*(un*un)-IZR (zz M)) <= IZR (zz E)*us -> inb s (finir M E).
Proof. intro H. unfold finir. apply mk_ok. rewrite BigZ.spec_shiftr,BigZ.spec_add,BigZ.spec_shiftr,!sr by (try lia; compute; congruence).
 change (zz 24%bigZ) with 24%Z. change (zz 2%bigZ) with 2%Z. pose proof un0. pose proof us0.
 pose proof (div_bas (zz M) (2^zz P) (p2 (zz P) ltac:(lia))) as [B1 B2]. pose proof (div_bas (zz E) (2^24) ltac:(lia)) as [C1 C2]. rewrite plus_IZR. fold un in B1,B2.
 assert (K: Rabs (s*un-IZR (zz M)/un) <= IZR (zz E)/IZR (2^24)).
 { replace (s*un-IZR (zz M)/un) with ((s*(un*un)-IZR (zz M))*/un) by (field; lra). rewrite Rabs_mult,(Rabs_right (/un)) by (apply Rle_ge,Rlt_le,Rinv_0_lt_compat; auto).
   apply Rmult_le_reg_r with un; auto. rewrite Rmult_assoc,Rinv_l,Rmult_1_r by lra. eapply Rle_trans; [exact H|]. rewrite un_us. apply Req_le. field. apply Rgt_not_eq,IZR_lt; lia. }
 apply Rabs_le_between in K. apply Rabs_le_between. lra. Qed.
Fixpoint sp (l l':list R) := match l,l' with x::l,y::l' => x*y+sp l l' | _,_ => 0 end.
Lemma dota_ok A : forall B l l' s M E, Forall2 inb l A -> Forall2 inb l' B -> Rabs (s*(un*un)-IZR (zz M)) <= IZR (zz E)*us -> inb (s+sp l l') (dota A B M E).
Proof. induction A as [|[m e a] A IH]; intros B l l' s M E HA HB H.
 - inversion HA; subst. simpl. rewrite Rplus_0_r. now apply finir_ok.
 - inversion HA as [|x ? l1 ? Hx Hl]; subst. destruct B as [|[n f b] B].
   + inversion HB; subst. simpl. rewrite Rplus_0_r. now apply finir_ok.
   + inversion HB as [|y ? l2 ? Hy Hl']; subst. cbn [dota sp]. rewrite <- Rplus_assoc. apply IH; auto. pose proof (terme _ _ _ _ Hx Hy) as T. cbn [bm be ba] in T. rewrite !BigZ.spec_add,!BigZ.spec_mul,!plus_IZR. rewrite plus_IZR in T.
     replace ((s+x*y)*(un*un)-(IZR (zz M)+IZR (zz m*zz n))) with ((s*(un*un)-IZR (zz M))+(x*y*(un*un)-IZR (zz m*zz n))) by ring. eapply Rle_trans; [apply Rabs_triang|]. lra. Qed.
Lemma dot_ok A B l l' : Forall2 inb l A -> Forall2 inb l' B -> inb (sp l l') (dot A B).
Proof. intros HA HB. unfold dot. rewrite <- (Rplus_0_l (sp l l')). apply dota_ok; auto. change (zz 0%bigZ) with 0%Z. rewrite Rmult_0_l,Rminus_0_r,Rabs_R0. lra. Qed.
Lemma mul_ok x y b c : inb x b -> inb y c -> inb (x*y) (mul b c).
Proof. intros. replace (x*y) with (0+sp [x] [y]) by (simpl; ring). unfold mul. apply dota_ok; auto. change (zz 0%bigZ) with 0%Z. rewrite Rmult_0_l,Rminus_0_r,Rabs_R0. lra. Qed.
Lemma plus_ok x y b c : inb x b -> inb y c -> inb (x+y) (plus b c).
Proof. intros [H _] [K _]. unfold plus. apply mk_ok. rewrite !BigZ.spec_add,!plus_IZR. replace ((x+y)*un-(IZR (zz (bm b))+IZR (zz (bm c)))) with ((x*un-IZR (zz (bm b)))+(y*un-IZR (zz (bm c)))) by ring.
 eapply Rle_trans; [apply Rabs_triang|]. lra. Qed.
Lemma opp_ok x b : inb x b -> inb (-x) (opp b).
Proof. intros [H K]. split; simpl; rewrite BigZ.spec_opp. - rewrite opp_IZR. replace (-x*un- -IZR (zz (bm b))) with (-(x*un-IZR (zz (bm b)))) by ring. now rewrite Rabs_Ropp. - now rewrite Z.abs_opp. Qed.
Lemma elarg_ok x y b r : inb x b -> Rabs (y-x)*un <= IZR (zz r) -> inb y (elarg b r).
Proof. intros [H _] K. unfold elarg. apply mk_ok. rewrite BigZ.spec_add,plus_IZR. replace (y*un-IZR (zz (bm b))) with ((y-x)*un+(x*un-IZR (zz (bm b)))) by ring. eapply Rle_trans; [apply Rabs_triang|]. rewrite Rabs_mult,(Rabs_right un) by (pose proof un0; lra). lra. Qed.
(* division par un entier apres combinaison lineaire a coefficients entiers *)
Lemma quot (v:R) (n f d:Z) : (0<d)%Z -> Rabs (v*IZR d-IZR n) <= IZR f -> Rabs (v-IZR (n/d)) <= IZR (f/d+2).
Proof. intros D H. pose proof (div_bas n d D) as [A1 A2]. pose proof (div_bas f d D) as [B1 B2]. rewrite plus_IZR. assert (P0: 0<IZR d) by now apply IZR_lt.
 assert (K: Rabs (v-IZR n/IZR d) <= IZR f/IZR d). { replace (v-IZR n/IZR d) with ((v*IZR d-IZR n)*/IZR d) by (field; lra). rewrite Rabs_mult,(Rabs_right (/IZR d)) by (apply Rle_ge,Rlt_le,Rinv_0_lt_compat; auto). apply Rmult_le_compat_r; auto. apply Rlt_le,Rinv_0_lt_compat; auto. }
 apply Rabs_le_between in K. apply Rabs_le_between. lra. Qed.
Lemma shl k b1 : (0<=zz b1)%Z -> zz (BigZ.shiftl k b1) = (zz k*2^zz b1)%Z. Proof. intro. rewrite BigZ.spec_shiftl. now apply Z.shiftl_mul_pow2. Qed.
Lemma comb_ok a b1 c1 c2 c3 x1 x2 x3 X1 X2 X3 k : (0<=zz a)%Z -> (0<=zz b1)%Z -> (0<zz k)%Z -> inb x1 X1 -> inb x2 X2 -> inb x3 X3 ->
  inb (IZR (zz a)/IZR (2^zz b1)*(IZR (zz c1)*x1+IZR (zz c2)*x2+IZR (zz c3)*x3)/IZR (zz k)) (comb a b1 c1 c2 c3 X1 X2 X3 k).
Proof. intros A B K [H1 _] [H2 _] [H3 _]. unfold comb. apply mk_ok. assert (B': (0<2^zz b1)%Z) by (apply p2; auto). assert (D: (0<zz k*2^zz b1)%Z) by nia.
 rewrite BigZ.spec_add,!BigZ.spec_div,!BigZ.spec_mul,!BigZ.spec_add,!BigZ.spec_mul,!BigZ.spec_abs,shl by auto. change (zz 2%bigZ) with 2%Z. apply quot; auto.
 assert (I1: 0<IZR (zz k)) by now apply IZR_lt. assert (I2: 0<IZR (2^zz b1)) by now apply IZR_lt. assert (I3: 0<=IZR (zz a)) by now apply IZR_le.
 rewrite !mult_IZR,!plus_IZR,!mult_IZR,!abs_IZR. set (m1 := IZR (zz (bm X1))) in *. set (m2 := IZR (zz (bm X2))) in *. set (m3 := IZR (zz (bm X3))) in *.
 set (e1 := IZR (zz (be X1))) in *. set (e2 := IZR (zz (be X2))) in *. set (e3 := IZR (zz (be X3))) in *. set (d1 := IZR (zz c1)) in *. set (d2 := IZR (zz c2)) in *. set (d3 := IZR (zz c3)) in *.
 replace (IZR (zz a)/IZR (2^zz b1)*(d1*x1+d2*x2+d3*x3)/IZR (zz k)*un*(IZR (zz k)*IZR (2^zz b1))-IZR (zz a)*(d1*m1+d2*m2+d3*m3)) with (IZR (zz a)*(d1*(x1*un-m1)+d2*(x2*un-m2)+d3*(x3*un-m3))) by (field; split; lra).
 rewrite Rabs_mult,(Rabs_right (IZR (zz a))) by lra. apply Rmult_le_compat_l; auto. eapply Rle_trans; [apply Rabs_triang|]. eapply Rle_trans; [apply Rplus_le_compat_r,Rabs_triang|]. rewrite !Rabs_mult.
 pose proof (Rmult_le_compat_l _ _ _ (Rabs_pos d1) H1). pose proof (Rmult_le_compat_l _ _ _ (Rabs_pos d2) H2). pose proof (Rmult_le_compat_l _ _ _ (Rabs_pos d3) H3). lra. Qed.
Lemma lin_ok a b1 c x X k : (0<=zz a)%Z -> (0<=zz b1)%Z -> (0<zz k)%Z -> inb x X -> inb (IZR (zz a)/IZR (2^zz b1)*(IZR (zz c)*x)/IZR (zz k)) (lin a b1 c X k).
Proof. intros A B K [H1 _]. unfold lin. apply mk_ok. assert (B': (0<2^zz b1)%Z) by (apply p2; auto). assert (D: (0<zz k*2^zz b1)%Z) by nia.
 rewrite BigZ.spec_add,!BigZ.spec_div,!BigZ.spec_mul,!BigZ.spec_abs,shl by auto. change (zz 2%bigZ) with 2%Z. apply quot; auto.
 assert (I1: 0<IZR (zz k)) by now apply IZR_lt. assert (I2: 0<IZR (2^zz b1)) by now apply IZR_lt. assert (I3: 0<=IZR (zz a)) by now apply IZR_le.
 rewrite !mult_IZR,!abs_IZR. replace (IZR (zz a)/IZR (2^zz b1)*(IZR (zz c)*x)/IZR (zz k)*un*(IZR (zz k)*IZR (2^zz b1))-IZR (zz a)*(IZR (zz c)*IZR (zz (bm X)))) with (IZR (zz a)*(IZR (zz c)*(x*un-IZR (zz (bm X))))) by (field; split; lra).
 rewrite !Rabs_mult,(Rabs_right (IZR (zz a))) by lra. apply Rmult_le_compat_l; auto. apply Rmult_le_compat_l; auto. apply Rabs_pos. Qed.
Fixpoint sl (l:list R) := match l with x::l => x+sl l | [] => 0 end.
Lemma som_ok L : forall l s M E, Forall2 inb l L -> Rabs (s*un-IZR (zz M)) <= IZR (zz E) -> inb (s+sl l) (som L M E).
Proof. induction L as [|[m e a] L IH]; intros l s M E H K. - inversion H; subst. simpl. rewrite Rplus_0_r. now apply mk_ok.
 - inversion H as [|x ? l1 ? H2' Hl]; subst. cbn [som sl]. rewrite <- Rplus_assoc. apply IH; auto. destruct H2' as [H2 _]. cbn [bm be] in H2. rewrite !BigZ.spec_add,!plus_IZR. replace ((s+x)*un-(IZR (zz M)+IZR (zz m))) with ((s*un-IZR (zz M))+(x*un-IZR (zz m))) by ring. eapply Rle_trans; [apply Rabs_triang|]. lra. Qed.
Fixpoint hornR (l:list R) (s acc:R) := match l with c::l => hornR l s (acc*s+c) | [] => acc end.
Lemma horn_ok L : forall l s B r R, Forall2 inb l L -> inb s B -> inb r R -> inb (hornR l s r) (horn L B R).
Proof. induction L as [|c L IH]; intros l s B r R H K J; inversion H; subst; simpl; auto. apply IH; auto. apply plus_ok; auto. now apply mul_ok. Qed.
(* majorants : entiers en virgule fixe 2^40, arrondis vers le haut *)
Section Code2. Local Open Scope bigZ_scope.
Definition haut b := BigZ.succ (BigZ.shiftr (BigZ.abs (bm b)+be b) (P-40)).
Definition mq a b := BigZ.succ (BigZ.shiftr (a*b) 40).
(* 8 h x, avec h = a/2^b *)
Definition hk a b x := BigZ.succ (BigZ.shiftr (8*a*x) b).
End Code2.
Definition vq (z:BigZ.t) := IZR (zz z)/IZR (2^40).
Lemma q0 : 0 < IZR (2^40). Proof. apply IZR_lt; lia. Qed.
Lemma succ_div a n : (0<=n)%Z -> IZR a/IZR (2^n) <= IZR (Z.succ (Z.shiftr a n)).
Proof. intro H. rewrite sr by auto. pose proof (div_bas a (2^n) (p2 _ H)) as [_ B]. unfold Z.succ. rewrite plus_IZR. lra. Qed.
Lemma haut_ok x b : inb x b -> Rabs x <= vq (haut b).
Proof. intro H. pose proof (e_pos _ _ H) as E. destruct H as [H _]. pose proof un0 as U. pose proof q0 as Q. unfold vq,haut. rewrite BigZ.spec_succ,BigZ.spec_shiftr,BigZ.spec_add,BigZ.spec_abs,BigZ.spec_sub. change (zz 40%bigZ) with 40%Z.
 pose proof (succ_div (Z.abs (zz (bm b))+zz (be b)) (zz P-40) ltac:(lia)) as K. rewrite plus_IZR,abs_IZR in K.
 assert (Eun: un = IZR (2^(zz P-40))*IZR (2^40)). { unfold un. rewrite <- mult_IZR,<- Z.pow_add_r by lia. do 2 f_equal; lia. }
 assert (W: 0<IZR (2^(zz P-40))) by (apply IZR_lt,p2; lia).
 assert (A: Rabs x*un <= Rabs (IZR (zz (bm b)))+IZR (zz (be b))). { rewrite <- (Rabs_right un) at 1 by lra. rewrite <- Rabs_mult. replace (x*un) with (IZR (zz (bm b))+(x*un-IZR (zz (bm b)))) by ring. eapply Rle_trans; [apply Rabs_triang|]. lra. }
 apply Rmult_le_reg_r with (IZR (2^40)); auto. unfold Rdiv. rewrite (Rmult_assoc _ (/IZR (2^40))),Rinv_l,Rmult_1_r by lra. eapply Rle_trans; [|exact K]. apply Rmult_le_reg_r with (IZR (2^(zz P-40))); auto.
 unfold Rdiv. rewrite (Rmult_assoc (_+_)),Rinv_l,Rmult_1_r by lra. rewrite Eun in A. lra. Qed.
Lemma vq_mon a b : (zz a<=zz b)%Z -> vq a <= vq b. Proof. intro H. unfold vq. apply Rmult_le_compat_r. apply Rlt_le,Rinv_0_lt_compat,q0. now apply IZR_le. Qed.
Lemma vq_add a b : vq (BigZ.add a b) = vq a+vq b. Proof. unfold vq. rewrite BigZ.spec_add,plus_IZR. unfold Rdiv. ring. Qed.
Lemma mq_ok a b : vq a*vq b <= vq (mq a b).
Proof. pose proof q0 as Q. unfold vq,mq. rewrite BigZ.spec_succ,BigZ.spec_shiftr,BigZ.spec_mul. change (zz 40%bigZ) with 40%Z. pose proof (succ_div (zz a*zz b) 40 ltac:(lia)) as K. rewrite mult_IZR in K.
 replace (IZR (zz a)/IZR (2^40)*(IZR (zz b)/IZR (2^40))) with (IZR (zz a)*IZR (zz b)/IZR (2^40)/IZR (2^40)) by (field; lra). apply Rmult_le_compat_r; auto. apply Rlt_le,Rinv_0_lt_compat; auto. Qed.
Lemma mq_le x y a b : 0<=x -> 0<=y -> x<=vq a -> y<=vq b -> x*y<=vq (mq a b). Proof. intros. eapply Rle_trans; [|apply mq_ok]. apply Rmult_le_compat; auto. Qed.
Lemma hk_ok a b x : (0<=zz b)%Z -> 8*(IZR (zz a)/IZR (2^zz b))*vq x <= vq (hk a b x).
Proof. intro H. pose proof q0 as Q. unfold vq,hk. rewrite BigZ.spec_succ,BigZ.spec_shiftr,!BigZ.spec_mul. change (zz 8%bigZ) with 8%Z. pose proof (succ_div (8*zz a*zz x) (zz b) H) as K. rewrite !mult_IZR in K. assert (0<IZR (2^zz b)) by (apply IZR_lt,p2; auto).
 replace (8*(IZR (zz a)/IZR (2^zz b))*(IZR (zz x)/IZR (2^40))) with (8*IZR (zz a)*IZR (zz x)/IZR (2^zz b)/IZR (2^40)) by (field; split; lra). apply Rmult_le_compat_r; auto. apply Rlt_le,Rinv_0_lt_compat; auto. Qed.
Lemma leb_le a b : BigZ.leb a b = true -> (zz a<=zz b)%Z. Proof. rewrite BigZ.spec_leb. apply Z.leb_le. Qed.
End Boules.
