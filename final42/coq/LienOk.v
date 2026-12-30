(* Justesse du depart d'un lien : la famille des etats initiaux est bien encadree. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool. From Bignums Require Import BigZ. From Coquelicot Require Import Coquelicot.
Require Import Num Suite Reste Prog Pentes Calc CalcOk CalcOk2 Cartes Etape Etape2 Etape3 Lien.
Import ListNotations. Open Scope R_scope.
Lemma HS : (zz Sc = zz P-24)%Z. Proof. reflexivity. Qed.
Lemma HP : (40<=zz P)%Z. Proof. vm_compute. discriminate. Qed.
Notation inb := (inb P Sc).
Definition u56 := un P.
Lemma u56E : u56 = IZR (zz UN). Proof. reflexivity. Qed.
Lemma u0 : 0<u56. Proof. apply (un0 P HP). Qed.
Definition vr (m:BigZ.t) := IZR (zz m)/u56.
Lemma ex_ok m : inb (vr m) (ex m).
Proof. apply (mk_ok P Sc HS HP). fold u56. unfold vr. pose proof u0. replace (IZR (zz m)/u56*u56-IZR (zz m)) with 0 by (field; lra). rewrite Rabs_R0. change (zz 0%bigZ) with 0%Z. lra. Qed.
Lemma mk1 x m : Rabs (x*u56-IZR (zz m))<=1 -> inb x (mk Sc m 1). Proof. intro H. now apply (mk_ok P Sc HS HP). Qed.
Lemma e0_ok W : Rabs (/(1+vr W^2)*u56-IZR (zz (e0 W)))<=1.
Proof. unfold e0,vr. pose proof u0 as U. rewrite BigZ.spec_div,BigZ.spec_add,!BigZ.spec_mul. set (w:=zz W). set (u:=zz UN). assert (E: u56 = IZR u) by apply u56E. rewrite E in *.
 assert (Up: (0<u)%Z) by (apply lt_IZR; lra). assert (D: (0<u*u+w*w)%Z) by nia. pose proof (div_bas (u*(u*u)) (u*u+w*w) D) as B. replace (/(1+(IZR w/IZR u)^2)*IZR u) with (IZR (u*(u*u))/IZR (u*u+w*w)). apply Rabs_le. lra.
 apply IZR_lt in D. rewrite plus_IZR,!mult_IZR in *. pose proof (Rle_0_sqr (IZR w)) as S. unfold Rsqr in S. field. repeat split; nra. Qed.
Definition ee (w:R) := /(1+w^2).
Definition aa (I:bool) (w:R) := if I then ee w else 1-ee w.
Lemma eb_ok W : inb (ee (vr W)) (eb W). Proof. apply mk1,e0_ok. Qed.
Lemma ab_ok I W : inb (aa I (vr W)) (ab I W).
Proof. destruct I; unfold aa,ab. apply eb_ok. apply mk1. rewrite BigZ.spec_sub,minus_IZR,<- u56E. pose proof (e0_ok W) as H. fold (ee (vr W)) in H. replace ((1-ee (vr W))*u56-(u56-IZR (zz (e0 W)))) with (-(ee (vr W)*u56-IZR (zz (e0 W)))) by ring. rewrite Rabs_Ropp. exact H. Qed.
(* racine *)
Definition rr (X Y:R) := /sqrt (X^2+Y^2).
Lemma absb_lo x X : inb x X -> IZR (zz (BigZ.max 0 (BigZ.abs (bm X)-be X)))<=Rabs x*u56.
Proof. intros [H _]. fold u56 in H. rewrite BigZ.spec_max,BigZ.spec_sub,BigZ.spec_abs. change (zz 0%bigZ) with 0%Z. pose proof u0. pose proof (Rmult_le_pos _ _ (Rabs_pos x) (Rlt_le _ _ H0)). apply Z.max_case; [lra|]. rewrite minus_IZR,abs_IZR.
 rewrite <- (Rabs_right u56) at 1 by lra. rewrite <- Rabs_mult. replace (IZR (zz (bm X))) with (x*u56-(x*u56-IZR (zz (bm X)))) by ring. eapply Rle_trans. apply Rplus_le_compat_r. apply Rabs_triang. rewrite Rabs_Ropp. lra. Qed.
Lemma sq_Z (n:Z) : (0<=n)%Z -> IZR (Z.sqrt n)<=sqrt (IZR n)<IZR (Z.sqrt n)+1.
Proof. intro H. destruct (Z.sqrt_spec n H) as [A B]. pose proof (Z.sqrt_nonneg n) as C. apply IZR_le in A,C. apply IZR_lt in B. rewrite mult_IZR in A. rewrite mult_IZR,succ_IZR in B. pose proof (IZR_le 0 n H) as H0. split.
 - rewrite <- (sqrt_square (IZR (Z.sqrt n))) by lra. now apply sqrt_le_1_alt.
 - rewrite <- (sqrt_square (IZR (Z.sqrt n)+1)) by lra. apply sqrt_lt_1_alt. split; lra. Qed.
Lemma gbh_ok X Y Xb Yb l h : inb X Xb -> inb Y Yb -> gbh Xb Yb = (l,h,true) -> 0<X^2+Y^2 /\ IZR (zz l)<=rr X Y*u56<=IZR (zz h).
Proof. intros HX HY E. unfold gbh in E. set (hi:=(absb Xb*absb Xb+absb Yb*absb Yb)%bigZ) in *. set (lx:=BigZ.max 0 (BigZ.abs (bm Xb)-be Xb)) in *. set (ly:=BigZ.max 0 (BigZ.abs (bm Yb)-be Yb)) in *. set (lo:=(lx*lx+ly*ly)%bigZ) in *.
 pose proof (f_equal (fun p => fst (fst p)) E) as El. pose proof (f_equal (fun p => snd (fst p)) E) as Eh. pose proof (f_equal snd E) as Eo. cbn [fst snd] in El,Eh,Eo. clear E. pose proof u0 as U. pose proof (absb_ok P Sc HP _ _ HX) as A1. pose proof (absb_ok P Sc HP _ _ HY) as A2. fold u56 in A1,A2. pose proof (absb_lo _ _ HX) as B1. pose proof (absb_lo _ _ HY) as B2. fold lx in B1. fold ly in B2.
 assert (L1: 0<=IZR (zz lx)). { unfold lx. rewrite BigZ.spec_max. apply IZR_le. change (zz 0%bigZ) with 0%Z. apply Z.le_max_l. } assert (L2: 0<=IZR (zz ly)). { unfold ly. rewrite BigZ.spec_max. apply IZR_le. change (zz 0%bigZ) with 0%Z. apply Z.le_max_l. }
 set (R2:=X^2+Y^2). assert (R2E: R2*(u56*u56) = (Rabs X*u56)*(Rabs X*u56)+(Rabs Y*u56)*(Rabs Y*u56)). { unfold R2. rewrite <- (pow2_abs X),<- (pow2_abs Y). ring. }
 pose proof (Rmult_le_pos _ _ (Rabs_pos X) (Rlt_le _ _ U)) as P1. pose proof (Rmult_le_pos _ _ (Rabs_pos Y) (Rlt_le _ _ U)) as P2.
 assert (Hhi: R2*(u56*u56)<=IZR (zz hi)). { rewrite R2E. unfold hi. rewrite BigZ.spec_add,!BigZ.spec_mul,plus_IZR,!mult_IZR. apply Rplus_le_compat; now apply Rmult_le_compat. }
 assert (Hlo: IZR (zz lo)<=R2*(u56*u56)). { rewrite R2E. unfold lo. rewrite BigZ.spec_add,!BigZ.spec_mul,plus_IZR,!mult_IZR. apply Rplus_le_compat; now apply Rmult_le_compat. }
 assert (Lp: (0<=zz lo)%Z). { apply le_IZR. unfold lo. rewrite BigZ.spec_add,!BigZ.spec_mul,plus_IZR,!mult_IZR. pose proof (Rmult_le_pos _ _ L1 L1). pose proof (Rmult_le_pos _ _ L2 L2). lra. }
 rewrite BigZ.spec_ltb in Eo. apply Z.ltb_lt in Eo. rewrite BigZ.spec_sqrt in Eo. change (zz 0%bigZ) with 0%Z in Eo. pose proof (sq_Z _ Lp) as [S1 _]. pose proof (IZR_lt _ _ Eo) as Eo'.
 assert (Rp: 0<R2). { assert (0<sqrt (IZR (zz lo))) by lra. assert (0<IZR (zz lo)). { destruct (Rle_or_lt (IZR (zz lo)) 0) as [N|N]; auto. rewrite sqrt_neg_0 in H by auto. lra. } assert (0<R2*(u56*u56)) by lra. destruct (Rle_or_lt R2 0) as [N|N]; auto. exfalso. pose proof (Rmult_lt_0_compat _ _ U U). nra. }
 split; auto. assert (Sr: sqrt R2*u56 = sqrt (R2*(u56*u56))). { rewrite sqrt_mult by (try lra; apply Rlt_le,Rmult_lt_0_compat; auto). now rewrite sqrt_square by lra. }
 pose proof (sqrt_lt_R0 _ Rp) as Sp. set (s:=sqrt R2*u56) in *. assert (s0: 0<s) by (now apply Rmult_lt_0_compat).
 assert (G: rr X Y*u56 = u56*u56/s). { unfold rr. fold R2. unfold s. field. split; lra. } rewrite G. pose proof (Rmult_lt_0_compat _ _ U U) as UU. split.
 - rewrite <- El. rewrite BigZ.spec_div,BigZ.spec_add,BigZ.spec_sqrt,BigZ.spec_mul. change (zz 1%bigZ) with 1%Z. assert (Hp: (0<=zz hi)%Z). { apply le_IZR. eapply Rle_trans; [|exact Hhi]. apply Rmult_le_pos; lra. } pose proof (sq_Z _ Hp) as [_ S2]. pose proof (Z.sqrt_nonneg (zz hi)).
   assert (D: (0<Z.sqrt (zz hi)+1)%Z) by lia. destruct (div_bas (zz UN*zz UN) _ D) as [Q _]. eapply Rle_trans. exact Q. rewrite mult_IZR,<- u56E,plus_IZR. unfold Rdiv. apply Rmult_le_compat_l. lra. apply Rinv_le_contravar; auto. rewrite Sr. eapply Rle_trans; [|apply Rlt_le; exact S2]. now apply sqrt_le_1_alt.
 - rewrite <- Eh. rewrite BigZ.spec_add,BigZ.spec_div,BigZ.spec_sqrt,BigZ.spec_mul. change (zz 1%bigZ) with 1%Z. destruct (div_bas (zz UN*zz UN) _ Eo) as [_ Q]. rewrite plus_IZR. apply Rlt_le. eapply Rle_lt_trans; [|exact Q]. rewrite mult_IZR,<- u56E. unfold Rdiv. apply Rmult_le_compat_l. lra. apply Rinv_le_contravar; auto. rewrite Sr. eapply Rle_trans. exact S1. now apply sqrt_le_1_alt. Qed.
Lemma milieu_ok v l h : IZR (zz l)<=v*u56<=IZR (zz h) -> inb v (milieu l h).
Proof. intro H. unfold milieu. apply (mk_ok P Sc HS HP). fold u56. rewrite BigZ.spec_add,!BigZ.spec_div,BigZ.spec_add,BigZ.spec_sub. change (zz 1%bigZ) with 1%Z. change (zz 2%bigZ) with 2%Z. rewrite plus_IZR. destruct (div_bas (zz l+zz h) 2 ltac:(lia)) as [A1 A2]. destruct (div_bas (zz h-zz l) 2 ltac:(lia)) as [_ B2]. rewrite plus_IZR in A1,A2. rewrite minus_IZR in B2.
 assert (C: IZR ((zz h-zz l)/2)>=(IZR (zz h)-IZR (zz l))/2-/2). { pose proof (Z.div_mod (zz h-zz l) 2 ltac:(lia)) as M. pose proof (Z.mod_pos_bound (zz h-zz l) 2 ltac:(lia)) as N. assert (K: (zz h-zz l<=2*((zz h-zz l)/2)+1)%Z) by lia. apply IZR_le in K. rewrite plus_IZR,mult_IZR,minus_IZR in K. lra. }
 assert (D: IZR ((zz l+zz h)/2)>=(IZR (zz l)+IZR (zz h))/2-/2). { pose proof (Z.div_mod (zz l+zz h) 2 ltac:(lia)) as M. pose proof (Z.mod_pos_bound (zz l+zz h) 2 ltac:(lia)) as N. assert (K: (zz l+zz h<=2*((zz l+zz h)/2)+1)%Z) by lia. apply IZR_le in K. rewrite !plus_IZR,mult_IZR in K. lra. }
 apply Rabs_le. lra. Qed.
Lemma gb_ok X Y Xb Yb : inb X Xb -> inb Y Yb -> okg Xb Yb = true -> 0<X^2+Y^2 /\ inb (rr X Y) (gb Xb Yb).
Proof. intros HX HY O. unfold okg,gb in *. destruct (gbh Xb Yb) as [[l h] o] eqn:E. apply andb_prop in O. destruct O as [-> O]. destruct (gbh_ok X Y Xb Yb l h HX HY E) as [A B]. split; auto. now apply milieu_ok. Qed.
Lemma qb_ok X Y X' Y' Xb Yb : inb X Xb -> inb Y Yb -> inb X' Xb -> inb Y' Yb -> okg Xb Yb = true -> inb ((rr X Y)^2*(rr X' Y')^2/(rr X Y+rr X' Y')) (qb Xb Yb).
Proof. intros HX HY HX' HY' O. unfold okg,qb in *. destruct (gbh Xb Yb) as [[l h] o] eqn:E. apply andb_prop in O. destruct O as [-> O]. destruct (gbh_ok X Y Xb Yb l h HX HY E) as [_ B]. destruct (gbh_ok X' Y' Xb Yb l h HX' HY' E) as [_ B'].
 rewrite BigZ.spec_ltb in O. apply Z.ltb_lt in O. change (zz 0%bigZ) with 0%Z in O. pose proof (IZR_lt _ _ O) as Lp. pose proof u0 as U. set (g:=rr X Y) in *. set (g':=rr X' Y') in *. set (L:=IZR (zz l)) in *. set (H:=IZR (zz h)) in *. set (a:=g*u56) in *. set (a':=g'*u56) in *.
 assert (Q: g^2*g'^2/(g+g')*u56 = a^2*a'^2/((u56*u56)*(a+a'))). { assert (0<g) by (apply Rmult_lt_reg_r with u56; auto; fold a; lra). assert (0<g') by (apply Rmult_lt_reg_r with u56; auto; fold a'; lra). pose proof (Rmult_lt_0_compat _ _ H0 U). pose proof (Rmult_lt_0_compat _ _ H1 U). unfold a,a'. field. repeat split; apply Rgt_not_eq; unfold Rgt; lra. }
 assert (UU: 0<u56*u56) by (now apply Rmult_lt_0_compat). assert (Hh: (0<zz h)%Z) by (apply lt_IZR; fold H; lra). apply milieu_ok. rewrite Q. split.
 - rewrite BigZ.spec_div,!BigZ.spec_mul. change (zz 2%bigZ) with 2%Z. assert (D: (0<zz UN*zz UN*(2*zz h))%Z) by (assert ((0<zz UN)%Z) by (apply lt_IZR; rewrite <- u56E; exact U); nia). destruct (div_bas (zz l*zz l*zz l*zz l) _ D) as [K _]. eapply Rle_trans. exact K. rewrite !mult_IZR,<- u56E. fold L H. unfold Rdiv. apply Rmult_le_compat.
   + apply Rlt_le. repeat apply Rmult_lt_0_compat; lra. + apply Rlt_le,Rinv_0_lt_compat. repeat apply Rmult_lt_0_compat; lra.
   + replace (L*L*L*L) with (L^2*L^2) by ring. apply Rmult_le_compat; try apply pow2_ge_0; apply pow_incr; lra.
   + apply Rinv_le_contravar. repeat apply Rmult_lt_0_compat; lra. apply Rmult_le_compat_l; lra.
 - rewrite BigZ.spec_add,BigZ.spec_div,!BigZ.spec_mul. change (zz 2%bigZ) with 2%Z. change (zz 1%bigZ) with 1%Z. assert (D: (0<zz UN*zz UN*(2*zz l))%Z) by (assert ((0<zz UN)%Z) by (apply lt_IZR; rewrite <- u56E; exact U); nia). destruct (div_bas (zz h*zz h*zz h*zz h) _ D) as [_ K]. rewrite plus_IZR. apply Rlt_le. eapply Rle_lt_trans; [|exact K]. rewrite !mult_IZR,<- u56E. fold L H. unfold Rdiv. apply Rmult_le_compat.
   + apply Rmult_le_pos; apply pow2_ge_0. + apply Rlt_le,Rinv_0_lt_compat. repeat apply Rmult_lt_0_compat; lra.
   + replace (H*H*H*H) with (H^2*H^2) by ring. apply Rmult_le_compat; try apply pow2_ge_0; apply pow_incr; lra.
   + apply Rinv_le_contravar. repeat apply Rmult_lt_0_compat; lra. apply Rmult_le_compat_l; lra. Qed.
Lemma rr_sub X Y X' Y' : 0<X^2+Y^2 -> 0<X'^2+Y'^2 -> rr X Y-rr X' Y' = -((rr X Y)^2*(rr X' Y')^2/(rr X Y+rr X' Y'))*((X-X')*(X+X')+(Y-Y')*(Y+Y')).
Proof. intros H H'. unfold rr. pose proof (sqrt_lt_R0 _ H) as S. pose proof (sqrt_lt_R0 _ H') as S'. pose proof (sqrt_sqrt _ (Rlt_le _ _ H)) as E. pose proof (sqrt_sqrt _ (Rlt_le _ _ H')) as E'. set (s:=sqrt (X^2+Y^2)) in *. set (s':=sqrt (X'^2+Y'^2)) in *.
 replace ((X-X')*(X+X')+(Y-Y')*(Y+Y')) with (s*s-s'*s') by (rewrite E,E'; ring). field. repeat split; try lra. Qed.
