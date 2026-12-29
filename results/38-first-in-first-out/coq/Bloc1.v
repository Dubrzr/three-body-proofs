(* Le bloc autour du point de Lagrange : coordonnees, derivees, et ce que le calcul par cases en dit. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool. From Bignums Require Import BigN BigZ. From Coquelicot Require Import Coquelicot.
Require Import Num Gen1 Gen2 Gen3 Gen4 Gen5 Prog Champ Poly Poly2 Pas Flot Compte Repere Pasok Depart Loc Locok1 Locok2 Locok3. Require Ham. Import ListNotations. Open Scope R_scope.
Definition uu (x:vec) (j:nat) := x (2*j)%nat-1.
Definition bb (x:vec) := (x 1%nat+x 3%nat+x 5%nat)/3.
Definition ob (x:vec) j := x (2*j+1)%nat-bb x.
Definition yy (x:vec) j := rq qK*(ob x j-rq qOm*uu x j).
Definition zc (x:vec) j := rq qK*(rq qOp*uu x j-ob x j).
Definition mo3 (p q:nat->R) := (p 0%nat*q 0%nat+p 1%nat*q 1%nat+p 2%nat*q 2%nat)/3.
Definition p3 (p q:nat->R) := p 2%nat*q 2%nat-mo3 p q. Definition pd (p q:nat->R) := p 0%nat*q 0%nat-p 1%nat*q 1%nat.
Definition c3_ (p:nat->R) := p 2%nat. Definition cd_ (p:nat->R) := p 0%nat-p 1%nat.
Definition redr (pr:(nat->R)->(nat->R)->R) (c:(nat->R)->R) (y z:nat->R) e := c z-rq qNA*pr y y-rq qNB*pr y z-rq qNC*pr z z-rq qND*(e*c y).
Definition dredr (pr:(nat->R)->(nat->R)->R) (c:(nat->R)->R) (y z dy dz:nat->R) e mA := c dz-rq qNA*(2*pr y dy)-rq qNB*(pr dy z+pr y dz)-rq qNC*(2*pr z dz)-rq qND*(e*(c dy+2*(mA*c y))).
Definition zr3 x := redr p3 c3_ (yy x) (zc x) (x 8%nat). Definition zrd x := redr pd cd_ (yy x) (zc x) (x 8%nat).
Definition mA (x:vec) := (F x 0%nat+F x 2%nat+F x 4%nat)/3. Definition mB (x:vec) := (F x 1%nat+F x 3%nat+F x 5%nat)/3.
Definition du x j := F x (2*j)%nat-x (2*j)%nat*mA x. Definition dO x j := F x (2*j+1)%nat-mB x.
Definition dy x j := rq qK*(dO x j-rq qOm*du x j). Definition dz x j := rq qK*(rq qOp*du x j-dO x j).
Definition dz3 x := dredr p3 c3_ (yy x) (zc x) (dy x) (dz x) (x 8%nat) (mA x). Definition dzd x := dredr pd cd_ (yy x) (zc x) (dy x) (dz x) (x 8%nat) (mA x).
Definition Kx (x:vec) := Ham.Kh (x 0%nat) (x 1%nat) (x 2%nat) (x 3%nat) (x 4%nat) (x 5%nat) (x 8%nat).
Definition s16 (z:Z) := IZR z/65536.
Record InN (x:vec) : Prop := { N_a : x 0%nat+x 2%nat+x 4%nat = 3; N_6 : x 6%nat = 1; N_7 : x 7%nat = 1; N_y : forall j, (j<3)%nat -> Rabs (yy x j)<=s16 nRho; N_z : Rabs (zc x 2)<=s16 nZm; N_d : Rabs (zrd x)<=s16 nZd; N_e : 0<=x 8%nat<=s16 nE1; N_b : Rabs (bb x-rq qBe)<=1/10; N_K : Kx x = 0 }.
Lemma qKv : rq qK*(rq qOp-rq qOm) = 1. Proof. unfold rq,qK,qOp,qOm. cbn [fst snd]. lra. Qed.
Lemma yz x j : yy x j+zc x j = uu x j. Proof. unfold yy,zc. pose proof qKv as Q. replace (rq qK*(ob x j-rq qOm*uu x j)+rq qK*(rq qOp*uu x j-ob x j)) with (rq qK*(rq qOp-rq qOm)*uu x j) by ring. rewrite Q. ring. Qed.
Lemma oyz x j : rq qOp*yy x j+rq qOm*zc x j = ob x j. Proof. unfold yy,zc. pose proof qKv as Q. replace (rq qOp*(rq qK*(ob x j-rq qOm*uu x j))+rq qOm*(rq qK*(rq qOp*uu x j-ob x j))) with (rq qK*(rq qOp-rq qOm)*ob x j) by ring. rewrite Q. ring. Qed.
Lemma so0 x : ob x 0+ob x 1+ob x 2 = 0. Proof. unfold ob,bb. cbn [Nat.mul Nat.add]. field. Qed.
Lemma su0 x : x 0%nat+x 2%nat+x 4%nat = 3 -> uu x 0+uu x 1+uu x 2 = 0. Proof. unfold uu. cbn [Nat.mul Nat.add]. lra. Qed.
Lemma sy0 x : x 0%nat+x 2%nat+x 4%nat = 3 -> yy x 0+yy x 1+yy x 2 = 0. Proof. intro H. pose proof (so0 x). pose proof (su0 x H). unfold yy. replace (rq qK*(ob x 0-rq qOm*uu x 0)+rq qK*(ob x 1-rq qOm*uu x 1)+rq qK*(ob x 2-rq qOm*uu x 2)) with (rq qK*((ob x 0+ob x 1+ob x 2)-rq qOm*(uu x 0+uu x 1+uu x 2))) by ring. rewrite H0,H1. ring. Qed.
Lemma sz0 x : x 0%nat+x 2%nat+x 4%nat = 3 -> zc x 0+zc x 1+zc x 2 = 0. Proof. intro H. pose proof (su0 x H). pose proof (sy0 x H). pose proof (yz x 0). pose proof (yz x 1). pose proof (yz x 2). lra. Qed.
Section Uv.
Context {n:nat}. Variable X:nat->R. Hypothesis HX : forall i, Rabs (X i)<=1.
Notation dans := (Poly2.dans (n:=n) X). Notation d3 := (Locok1.d3 (n:=n) X).
Let d_ad := Poly2.d_ad X (n:=n). Let d_su := Poly2.d_su X (n:=n). Let d_sc := Poly2.d_sc X (n:=n). Let d_dot := Poly2.d_dot X HX (n:=n). Let d_elar := Poly2.d_elar X (n:=n). Let d_cst := Poly2.d_cst X (n:=n). Let d_00 := Poly2.d_00 X (n:=n). Let d_eq := Poly2.d_eq X (n:=n).
Let d_un := Depart.d_un X (n:=n). Let d_mu := Locok1.d_mu X HX (n:=n). Let d_cm := Locok1.d_cm X HX (n:=n). Let d_crat := Locok1.d_crat X (n:=n). Let d_dot2 := Locok1.d_dot2 X HX (n:=n). Let d_dot3 := Locok1.d_dot3 X HX (n:=n). Let d_sc' := Locok1.d_sc' X (n:=n). Let mone := Locok2.mone X (n:=n).
Notation dt p t := (d3 (p 0%nat) (p 1%nat) (p 2%nat) t).
(* l'etat reconstruit par loc, pour un etat normalise *)
Lemma etat_ok D kb x ty tz3 tzt te tz ta tb bm del : InN x -> dt (yy x) ty -> dans (zc x 2) tz3 -> dans (zrd x) tzt -> dans (x 8%nat) te -> loc D kb ty tz3 tzt te = Some (tz,ta,tb,bm,del) ->
 dt (zc x) tz /\ d3 (x 0%nat) (x 2%nat) (x 4%nat) ta /\ 0<=iz del /\ exists bv, d3 (bv+ob x 0) (bv+ob x 1) (bv+ob x 2) tb /\ dans bv bm /\ Rabs (bb x-bv)*u1<=iz del.
Proof. intros I Hy Hz Ht He E. pose proof (sy0 x (N_a x I)) as Sy. pose proof (sz0 x (N_a x I)) as Sz. set (zd := zc x 0-zc x 1).
 assert (Ez: zd*(1+rq qNB*yy x 2/2+rq qNC*zc x 2) = zrd x-rq qNA*((yy x 0-yy x 1)*yy x 2)-rq qNB*((yy x 0-yy x 1)*zc x 2)/2+rq qND*(x 8%nat*(yy x 0-yy x 1))).
 { unfold zrd,redr,pd,cd_,zd. replace (yy x 2) with (-(yy x 0+yy x 1)) by lra. replace (zc x 2) with (-(zc x 0+zc x 1)) by lra. field. }
 pose proof (loc_ok X HX D kb (yy x 0) (yy x 1) (yy x 2) (zc x 2) (zrd x) (x 8%nat) (bb x) zd ty tz3 tzt te tz ta tb bm del Sy Hy Hz Ht He E Ez) as Q. cbv zeta in Q.
 replace ((zd-zc x 2)/2) with (zc x 0) in Q by (unfold zd; lra). replace (-(zd+zc x 2)/2) with (zc x 1) in Q by (unfold zd; lra). rewrite !oyz,!yz in Q.
 assert (A: forall j, 1+uu x j = x (2*j)%nat) by (intro j; unfold uu; ring). rewrite !A in Q. assert (B: forall j, bb x+ob x j = x (2*j+1)%nat) by (intro j; unfold ob; ring). rewrite !B in Q. cbn [Nat.mul Nat.add] in Q.
 apply Q. pose proof (N_b x I). lra. exact (N_K x I). Qed.
Lemma pr3_ok D p q tp tq : dt p tp -> dt q tq -> dans (p3 p q) (pr3 D tp tq).
Proof. destruct tp as [[a b] c]. destruct tq as [[a' b'] c']. intros [H1 [H2 H3]] [K1 [K2 K3]]. unfold pr3,prm. eapply d_eq. apply d_su. apply d_mu; [exact H3|exact K3]. apply d_cm. reflexivity. apply d_dot3; [exact H1|exact H2|exact H3|exact K1|exact K2|exact K3]. unfold p3,mo3,rq. cbn [fst snd]. field. Qed.
Lemma prd_ok D p q tp tq : dt p tp -> dt q tq -> dans (pd p q) (prd D tp tq).
Proof. destruct tp as [[a b] c]. destruct tq as [[a' b'] c']. intros [H1 [H2 H3]] [K1 [K2 K3]]. unfold prd. eapply d_eq. apply d_dot2; [exact H1|apply mone; exact H2|exact K1|exact K2]. unfold pd. ring. Qed.
Lemma c3_ok p tp : dt p tp -> dans (c3_ p) (c3 tp). Proof. destruct tp as [[a b] c]. intros [H1 [H2 H3]]. exact H3. Qed.
Lemma cd_ok p tp : dt p tp -> dans (cd_ p) (cd tp). Proof. destruct tp as [[a b] c]. intros [H1 [H2 H3]]. now apply d_su. Qed.
Lemma red_ok D pr c tpr tc : (forall p q tp tq, dt p tp -> dt q tq -> dans (pr p q) (tpr tp tq)) -> (forall p tp, dt p tp -> dans (c p) (tc tp)) -> forall y z e ty tz te, dt y ty -> dt z tz -> dans e te -> dans (redr pr c y z e) (red D tpr tc ty tz te).
Proof. intros Hp Hc y z e ty tz te Hy Hz He. unfold redr,red. repeat apply d_su; [now apply Hc|..]; (apply d_cm; [reflexivity|]); [now apply Hp|now apply Hp|now apply Hp|]. apply d_mu. exact He. now apply Hc. Qed.
Lemma dred_ok D pr c tpr tc : (forall p q tp tq, dt p tp -> dt q tq -> dans (pr p q) (tpr tp tq)) -> (forall p tp, dt p tp -> dans (c p) (tc tp)) -> forall y z dy dz e m ty tz tdy tdz te tm_, dt y ty -> dt z tz -> dt dy tdy -> dt dz tdz -> dans e te -> dans m tm_ -> dans (dredr pr c y z dy dz e m) (dred D tpr tc ty tz tdy tdz te tm_).
Proof. intros Hp Hc y z dy dz e m ty tz tdy tdz te tm_ Hy Hz Hdy Hdz He Hm. assert (T: forall v t, dans v t -> dans (2*v) (tsc 2 t)) by (intros v t H; eapply d_sc'; [exact H|reflexivity]). unfold dredr,dred. repeat apply d_su; [now apply Hc|..]; (apply d_cm; [reflexivity|]).
 - apply T. now apply Hp. - apply d_ad; now apply Hp. - apply T. now apply Hp. - apply d_mu. exact He. apply d_ad. now apply Hc. apply T. apply d_mu. exact Hm. now apply Hc. Qed.
Lemma la_ok v T z : dans v T -> BigZ.ltb (ma T) (la (u16 z)) = true -> Rabs v<rq qLa*s16 z.
Proof. intros H E. apply zlt in E. pose proof (Pasok.ma_ok X HX _ _ H) as K. pose proof u1p as U. unfold la in E. rewrite BigZ.spec_div,BigZ.spec_mul,!BigZ.spec_of_Z in E. change (snd qLa) with 10%Z in E. change (fst qLa) with 361%Z in E. pose proof (div_bas (zz (u16 z)*361) 10 ltac:(lia)) as [D _]. rewrite mult_IZR,iz_u16 in D. apply Rmult_lt_reg_r with u1; auto. unfold rq,s16. change (fst qLa) with 361%Z. change (snd qLa) with 10%Z. lra. Qed.
Lemma face1_ok D kb x ty tz3 tzt te : InN x -> dt (yy x) ty -> dans (zc x 2) tz3 -> dans (zrd x) tzt -> dans (x 8%nat) te -> face1 D kb ty tz3 tzt te = true ->
 Rabs (dz3 x+rq qLa*zr3 x)<rq qLa*s16 nZs /\ Rabs (dzd x+rq qLa*zrd x)<rq qLa*s16 nZd /\ mA x<0 /\ Rabs (bb x-rq qBe)<1/10.
Proof. intros I Hy Hz Ht He E. unfold face1 in E. destruct (loc D kb ty tz3 tzt te) as [[[[[tz ta] tb] bm] del]|] eqn:El; [|discriminate]. destruct (etat_ok D kb x _ _ _ _ _ _ _ _ _ I Hy Hz Ht He El) as [Hz' [Ha [Hdel [bv [Hb [Hbm Hbv]]]]]]. clear El.
 destruct ta as [[a1 a2] a3]. destruct tb as [[b1 b2] b3]. cbn [Loc.m3] in E. destruct Ha as [A1 [A2 A3]]. destruct Hb as [B1 [B2 B3]].
 assert (Gb: forall j b, dans (bv+ob x j) b -> dans (x (2*j+1)%nat) (elar b del)). { intros j b H. apply (d_elar _ _ _ _ H). replace (x (2*j+1)%nat-(bv+ob x j)) with (bb x-bv) by (unfold ob; ring). exact Hbv. }
 apply Gb in B1,B2,B3. cbn [Nat.mul Nat.add] in B1,B2,B3. set (L := [a1;elar b1 del;a2;elar b2 del;a3;elar b3 del;un;un;te]) in *.
 assert (HL: forall i, (i<9)%nat -> dans (x i) (nth i L t0)). { intros i Hi. unfold L. cas i 9%nat; try lia; cbn [nth]; auto. rewrite (N_6 x I). exact d_un. rewrite (N_7 x I). exact d_un. }
 pose proof (champT_ok X HX D L x HL) as HF. destruct (champT D L) as [|f0 [|f1 [|f2 [|f3 [|f4 [|f5 rest]]]]]]; try discriminate.
 pose proof (HF 0%nat ltac:(lia)) as F0. pose proof (HF 1%nat ltac:(lia)) as F1. pose proof (HF 2%nat ltac:(lia)) as F2. pose proof (HF 3%nat ltac:(lia)) as F3. pose proof (HF 4%nat ltac:(lia)) as F4. pose proof (HF 5%nat ltac:(lia)) as F5. cbn [nth] in F0,F1,F2,F3,F4,F5. clear HF HL.
 cbv zeta in E. assert (HA: dans (mA x) (moy D (f0,f2,f4))) by (apply (Locok1.d_moy X HX); repeat split; assumption || apply F0 || apply F2 || apply F4). assert (HB: dans (mB x) (moy D (f1,f3,f5))) by (apply (Locok1.d_moy X HX); repeat split; assumption || apply F1 || apply F3 || apply F5).
 set (tA := moy D (f0,f2,f4)) in *. set (tB := moy D (f1,f3,f5)) in *. clearbody tA tB. cbn [z3w Loc.m3] in E.
 set (tdy := (cm D qK (tsu (tsu f1 tB) (cm D qOm (tsu f0 (mu D a1 tA)))),cm D qK (tsu (tsu f3 tB) (cm D qOm (tsu f2 (mu D a2 tA)))),cm D qK (tsu (tsu f5 tB) (cm D qOm (tsu f4 (mu D a3 tA)))))) in *.
 set (tdz := (cm D qK (tsu (cm D qOp (tsu f0 (mu D a1 tA))) (tsu f1 tB)),cm D qK (tsu (cm D qOp (tsu f2 (mu D a2 tA))) (tsu f3 tB)),cm D qK (tsu (cm D qOp (tsu f4 (mu D a3 tA))) (tsu f5 tB)))) in *.
 assert (Hdy: dt (dy x) tdy). { unfold tdy,dy,dO,du. cbn [Nat.mul Nat.add]. split; [|split]; (apply d_cm; [reflexivity|]; apply d_su; [apply d_su; assumption|apply d_cm; [reflexivity|]; apply d_su; [assumption|apply d_mu; assumption]]). }
 assert (Hdz: dt (dz x) tdz). { unfold tdz,dz,dO,du. cbn [Nat.mul Nat.add]. split; [|split]; (apply d_cm; [reflexivity|]; apply d_su; [apply d_cm; [reflexivity|]; apply d_su; [assumption|apply d_mu; assumption]|apply d_su; assumption]). } clearbody tdy tdz.
 apply andb_true_iff in E as [E E4]. apply andb_true_iff in E as [E E3]. apply andb_true_iff in E as [E1 E2].
 split; [|split; [|split]].
 - apply (la_ok _ _ _ (d_ad _ _ _ _ (dred_ok D p3 c3_ (pr3 D) c3 (pr3_ok D) c3_ok _ _ _ _ _ _ _ _ _ _ _ _ Hy Hz' Hdy Hdz He HA) (d_cm D qLa _ _ eq_refl (red_ok D p3 c3_ (pr3 D) c3 (pr3_ok D) c3_ok _ _ _ _ _ _ Hy Hz' He))) E1).
 - apply (la_ok _ _ _ (d_ad _ _ _ _ (dred_ok D pd cd_ (prd D) cd (prd_ok D) cd_ok _ _ _ _ _ _ _ _ _ _ _ _ Hy Hz' Hdy Hdz He HA) (d_cm D qLa _ _ eq_refl (red_ok D pd cd_ (prd D) cd (prd_ok D) cd_ok _ _ _ _ _ _ Hy Hz' He))) E2).
 - apply zlt in E3. change (iz 0%bigZ) with 0 in E3. pose proof (Locok1.sup_ok X HX _ _ HA) as K. pose proof u1p. nra.
 - apply zlt in E4. rewrite zmul,zadd,Un_ok in E4. change (iz 10%bigZ) with 10 in E4. pose proof (Pasok.ma_ok X HX _ _ (d_su _ _ _ _ Hbm (d_crat qBe eq_refl))) as K. pose proof u1p as U. apply Rmult_lt_reg_r with u1; auto. replace (bb x-rq qBe) with ((bb x-bv)+(bv-rq qBe)) by ring. apply Rle_lt_trans with ((Rabs (bb x-bv)+Rabs (bv-rq qBe))*u1). apply Rmult_le_compat_r. lra. apply Rabs_triang. lra. Qed.
Lemma face2_ok D kb x ty tz3 tzt te s : InN x -> dt (yy x) ty -> dans (zc x 2) tz3 -> dans (zrd x) tzt -> dans (x 8%nat) te -> face2 D kb ty tz3 tzt te s = true -> s16 nZs<Rabs (zr3 x).
Proof. intros I Hy Hz Ht He E. unfold face2 in E. destruct (loc D kb ty tz3 tzt te) as [[[[[tz ta] tb] bm] del]|] eqn:El; [|discriminate]. destruct (etat_ok D kb x _ _ _ _ _ _ _ _ _ I Hy Hz Ht He El) as [Hz' _]. clear El. cbv zeta in E.
 pose proof (red_ok D p3 c3_ (pr3 D) c3 (pr3_ok D) c3_ok _ _ _ _ _ _ Hy Hz' He) as H. pose proof u1p as U. fold (zr3 x) in H. destruct s; apply zlt in E; change (iz 0%bigZ) with 0 in E.
 - pose proof (Locok1.sup_ok X HX _ _ (d_su _ _ _ _ (Locok1.d_u16 X nZs) H)) as K. fold (s16 nZs) in K. eapply Rlt_le_trans; [|apply Rle_abs]. nra.
 - pose proof (Locok1.sup_ok X HX _ _ (d_ad _ _ _ _ (Locok1.d_u16 X nZs) H)) as K. fold (s16 nZs) in K. rewrite <- Rabs_Ropp. eapply Rlt_le_trans; [|apply Rle_abs]. nra. Qed.
End Uv.
