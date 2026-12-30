(* La chute : un alignement, puis une suite infinie de triangles presque equilateraux, chacun quatre fois plus petit que le precedent. Le tout dure un temps fini,
   finit en triple collision, et la forme tend vers le triangle equilateral. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool FunctionalExtensionality. From Bignums Require Import BigZ. From Coquelicot Require Import Coquelicot.
Require Import Num Suite Flot Code Arc Sym Bouts Code6 Depart6 Vol6 Appli6 Norm6 Forme6 Unic6 Vols6 Repos9 DepE ArrE TrajE NormE Suivi.
Import ListNotations. Open Scope R_scope.
Definition hk (k:nat) : R := -/(64*4^k). Definition mm (k:nat) : R := /(8*2^k).
Lemma mm0 k : 0<mm k. Proof. unfold mm. apply Rinv_0_lt_compat. pose proof (pow_lt 2 k ltac:(lra)). lra. Qed.
Lemma mmS k : mm (S k) = mm k*(1/2). Proof. unfold mm. pose proof (pow_lt 2 k ltac:(lra)). simpl. field. lra. Qed.
Lemma hkS k : hk (S k) = 1/2*(1/2)*hk k. Proof. unfold hk. pose proof (pow_lt 4 k ltac:(lra)). simpl. field. lra. Qed.
Lemma mm_1 k : mm k<=1. Proof. unfold mm. pose proof (pow_R1_Rle 2 k ltac:(lra)). rewrite <- Rinv_1. apply Rinv_le_contravar; lra. Qed.
Lemma mm3 k : mm k*mm k*mm k<=(1/2)^(S k).
Proof. induction k as [|k IH]. unfold mm. simpl. lra. rewrite mmS. change ((1/2)^S (S k)) with (1/2*(1/2)^S k). pose proof (mm0 k). assert (0<mm k*mm k*mm k) by (repeat apply Rmult_lt_0_compat; auto). lra. Qed.
Lemma equi_g f A B h : sol 1 f A B -> A<0<B -> f 0 = SE h o4 -> forall t, A<t<B -> forall p q, f t p CG = f t q CG.
Proof. intros S H0 E t Ht. assert (cs: (-(1/2))^2+(-hs)^2 = 1) by (replace ((-(1/2))^2+(-hs)^2) with (1/4+hs*hs) by field; rewrite hs2; field).
 assert (S': sol 1 (fun t => rot (-(1/2)) (-hs) (cy3 (f t))) A B) by (apply sol_rot; auto; apply (sol_pm 1 (fun t => pm 2 (f t))),sol_pm; exact S).
 pose proof (unicite f (fun t => rot (-(1/2)) (-hs) (cy3 (f t))) A B 0 S S' H0 ltac:(cbv beta; rewrite E; symmetry; apply SE_cy3) t Ht) as U. cbv beta in U. set (y := f t) in *. clearbody y.
 assert (Z: forall p, y p CG = rot (-(1/2)) (-hs) (cy3 y) p CG) by (intros; now rewrite <- U). pose proof (Z A3) as z3. pose proof (Z A2) as z2. pose proof (Z A1) as z1. unfold rot,cy3,pm,ng in z1,z2,z3. intros [| |] [| |]; congruence. Qed.
Lemma tenu_le M M' T y y' : M<=M' -> tenu M T y y' -> tenu M' T y y'.
Proof. intros H [T0 [f [d [d0 [S [F0 [FT K]]]]]]]. split; auto. exists f,d. repeat (split; auto); destruct (K t H0) as [a b]; auto. intros p c. pose proof (b p c). lra. Qed.
Lemma ecartK_mon B T T' : T<=T' -> ecartK B T<=ecartK B T'.
Proof. intro H. unfold ecartK. assert (0<=3000*(1+B)^4) by (assert (0<=(1+B)^4) by (replace ((1+B)^4) with (((1+B)^2)^2) by ring; apply pow2_ge_0); lra). destruct (Req_dec (3000*(1+B)^4*T) (3000*(1+B)^4*T')) as [->|n]. lra. apply Rmult_le_compat_l. lra. apply Rlt_le,exp_increasing. assert (3000*(1+B)^4*T<=3000*(1+B)^4*T') by (apply Rmult_le_compat_l; lra). lra. Qed.
Lemma pow_dec q n k : 0<=q<=1 -> (n<=k)%nat -> q^k<=q^n.
Proof. intros Hq H. induction H as [|m H IH]. lra. simpl. assert (0<=q^m) by (apply pow_le; lra). nra. Qed.
Section Queue.
Variables (cE:nat->v4->v4)(NN:nat->v4->v4->R->i5->R)(TT:nat->R->R)(B TM K0:R)(K1:nat).
Definition maE (k:nat) := contr (NN k) /\ ((K1<=k)%nat -> (forall i, cE k o4 i = 0) /\ forall t i, Rabs t<=1 -> i<>F5 -> NN k o4 o4 t i = 0) /\
 (forall z t, bx z -> Rabs t<=1 -> exists y, tenu B (TT k t) (SE (hk k) (cE k z)) y) /\ (forall z z' de, bx z -> bx z' -> (forall j, Rabs (z j-z' j)<=de) -> forall p c, Rabs (SE (hk k) (cE k z) p c-SE (hk k) (cE k z') p c)<=K0*de) /\
 forall z z' t, bx z -> bx z' -> Rabs t<=1 -> (forall i, NN k z z' t i = own z z' t i) -> sainE (hk k) (cE k z) /\ TT k t<=TM /\ exists y, tenu B (TT k t) (SE (hk k) (cE k z)) y /\ bon y /\ vrad y<0 /\ forall i, arrE 16 2 false y i = cib (cE (S k) z') i.
Hypotheses (B0:0<=B)(TM0:0<=TM)(K00:0<=K0)(HE:forall k, maE k).
Variables (cA:v4->v4)(NA:v4->v4->R->i5->R)(TA:R->R).
Definition maA := contr NA /\ forall z z' t, bx z -> bx z' -> Rabs t<=1 -> (forall i, NA z z' t i = own z z' t i) -> sain (cA z) /\
 exists y, arc 1 (TA t) (S6 (cA z)) y [3%nat] /\ aire y<>0 /\ bon y /\ vrad (pm 3 y)<0 /\ forall i, arrE 4096 8 true y i = cib (cE 0 z') i.
Hypothesis HA : maA.
Variables (za:v4)(sa:R)(z:nat->v4)(s:nat->R).
Hypotheses (Bza:bx za)(Bsa:Rabs sa<=1)(Bz:forall k, bx (z k))(Bs:forall k, Rabs (s k)<=1).
Hypotheses (EA:forall i, NA za (z O) sa i = own za (z O) sa i)(EE:forall k i, NN k (z k) (z (S k)) (s k) i = own (z k) (z (S k)) (s k) i).
(* les coordonnees tendent vers zero *)
Lemma decroit n : forall k, (K1+1+n<=k)%nat -> forall j, Rabs (z k j)<=(63/64)^n.
Proof. induction n as [|n IH]; intros k Hk j. simpl. apply Bz. simpl pow. assert (P: 0<=(63/64)^n) by (apply pow_le; lra).
 assert (G: forall m i, (K1<=m)%nat -> i<>F5 -> (forall j, Rabs (z m j)<=(63/64)^n) -> (forall j, Rabs (z (S m) j)<=(63/64)^n) -> Rabs (own (z m) (z (S m)) (s m) i)<=63/64*(63/64)^n).
 { intros m i Hm Hi H1 H2. rewrite <- EE. destruct (HE m) as [C [Z _]]. destruct (Z Hm) as [_ Z0]. replace (NN m (z m) (z (S m)) (s m) i) with (NN m (z m) (z (S m)) (s m) i-NN m o4 o4 (s m) i) by (rewrite (Z0 (s m) i (Bs m) Hi); ring).
   apply (c_lip _ C); auto using bx0. intro l. unfold o4. rewrite Rminus_0_r. apply H1. intro l. unfold o4. rewrite Rminus_0_r. apply H2. rewrite Rminus_diag_eq,Rabs_R0; auto. }
 destruct k as [|k]; [lia|]. destruct j.
 - apply (G (S k) F1); [lia|congruence| |]; intro; apply IH; lia. - apply (G (S k) F2); [lia|congruence| |]; intro; apply IH; lia.
 - apply (G k F3); [lia|congruence| |]; intro; apply IH; lia. - apply (G k F4); [lia|congruence| |]; intro; apply IH; lia. Qed.
Definition Yn (n:nat) : etat := match n with O => S6 (cA za) | S k => pm 3 (ech (mm k) (SE (hk k) (cE k (z k)))) end.
Definition Tn (n:nat) : R := match n with O => TA sa | S k => TT k (s k)*(mm k*mm k*mm k) end.
Definition Kc := 2*ecartK B TM*K0.
Definition PQ (n:nat) (t:R) (y:etat) : Prop := match n with O => 0<t -> aire y<>0 | S k => aire y<>0 /\ ((K1+1<=k)%nat -> exists c a x, c^2+a^2 = 1 /\ y = rot c a (pm 3 (ech (mm k) x)) /\ bon x /\ (forall p o, Rabs (x p o)<=B) /\ forall p q, Rabs (x p CG-x q CG)<=Kc*(63/64)^(k-(K1+1))) end.
Lemma PQ_rot n t c a y : c^2+a^2 = 1 -> PQ n t y -> PQ n t (rot c a y).
Proof. intros cs. destruct n as [|k]; cbn [PQ]. intros H Ht. rewrite aire_rot by auto. auto. intros [H1 H2]. split. now rewrite aire_rot by auto. intro Hk. destruct (H2 Hk) as [c' [a' [x [cs' [-> K]]]]]. exists (c*c'-a*a'),(a*c'+c*a'),x. split. transitivity ((c^2+a^2)*(c'^2+a'^2)). ring. rewrite cs,cs'. ring. split; auto. now rewrite rot_rot. Qed.
Lemma q_8 : IZR (zz 4096)*(/8*/8*/8*/8) = 1. Proof. change (zz 4096%bigZ) with 4096%Z. lra. Qed. Lemma q_8' : IZR (zz 8)*/8 = 1. Proof. change (zz 8%bigZ) with 8%Z. lra. Qed.
Lemma q_2 : IZR (zz 16)*(1/2*(1/2)*(1/2)*(1/2)) = 1. Proof. change (zz 16%bigZ) with 16%Z. lra. Qed. Lemma q_2' : IZR (zz 2)*(1/2) = 1. Proof. change (zz 2%bigZ) with 2%Z. lra. Qed.
Lemma morceaux n : 0<Tn n /\ exists f d c a, 0<d /\ sol 1 f (-d) (Tn n+d) /\ f 0 = Yn n /\ c^2+a^2 = 1 /\ f (Tn n) = rot c a (Yn (S n)) /\ forall t, 0<=t<=Tn n -> PQ n t (f t).
Proof. destruct n as [|k].
 - destruct HA as [_ H]. destruct (H za (z O) sa Bza (Bz O) Bsa EA) as [[w1 [w2 w3]] [y [[T0 [f [d [L [d0 [Sf [F0 [FT [ML [_ [IL ZL]]]]]]]]]]] [Ny [By [Vy Ry]]]]]]. cbn [Tn Yn]. split; auto.
   destruct (cons f (-d) (TA sa+d) Sf (TA sa) 0 ltac:(lra) ltac:(lra)) as [c1 c2]. rewrite FT,F0,mom_S6 in c1. rewrite FT,F0,ene_S6 in c2 by auto.
   destruct (normalE 4096 8 (/8) ltac:(lra) q_8 q_8' (pm 3 y) (cE 0%nat (z O)) (-1)) as [_ [c [a [cs En]]]]; auto. now apply bon_pm. now rewrite mom_pm. now rewrite ene_pm.
   exists f,d,c,a. split; auto. split; auto. split; auto. split; auto. split.
   + rewrite FT,<- (pm_pm 3 y),En,pm_rot. cbn [Yn]. replace (mm 0) with (/8) by (unfold mm; simpl; field). replace (hk 0) with (/8*/8*-1) by (unfold hk; simpl; field). reflexivity.
   + intros t Ht Hp A0. destruct L as [|[t1 b1] [|]]; try discriminate. pose proof (ZL 0 ltac:(lra) ltac:(rewrite F0; apply (typ_S6 _ w1 w2))) as [e1|[]]. pose proof (ZL t Ht A0) as [e2|[]]. simpl in e1,e2. lra.
 - destruct (HE k) as [_ [HZ [HT [HL H]]]]. destruct (H (z k) (z (S k)) (s k) (Bz k) (Bz (S k)) (Bs k) (EE k)) as [[S1 S2] [TB [y [[T0 [f [d [d0 [Sf [F0 [FT Kf]]]]]]] [By [Vy Ry]]]]]]. cbn [Tn Yn]. set (m := mm k). pose proof (mm0 k) as m0. fold m in m0. assert (M: 0<m*m*m) by (repeat apply Rmult_lt_0_compat; auto).
   split. now apply Rmult_lt_0_compat. set (T := TT k (s k)) in *.
   destruct (cons f (-d) (T+d) Sf T 0 ltac:(lra) ltac:(lra)) as [c1 c2]. rewrite FT,F0,mom_SE in c1. rewrite FT,F0,ene_SE in c2 by auto.
   destruct (normalE 16 2 (1/2) ltac:(lra) q_2 q_2' y (cE (S k) (z (S k))) (hk k) By c1 c2 Vy Ry) as [_ [c [a [cs En]]]].
   exists (fun t => pm 3 (ech m (f (t/(m*m*m))))),(d*(m*m*m)),c,a. split. now apply Rmult_lt_0_compat. split. { apply sol_pm. pose proof (sol_ech m m0 f (-d) (T+d) Sf) as Q. eapply sol_inc; [| |exact Q]; lra. }
   split. { unfold Rdiv. now rewrite Rmult_0_l,F0. } split; auto. split.
   + replace (T*(m*m*m)/(m*m*m)) with T by (field; lra). rewrite FT,En,ech_rot,pm_rot,ech_ech,<- hkS. unfold m. now rewrite <- mmS.
   + intros t Ht. set (u := t/(m*m*m)). assert (Hu: 0<=u<=T). { unfold u. split; apply Rmult_le_reg_r with (m*m*m); auto; replace (t/(m*m*m)*(m*m*m)) with t by (field; lra); lra. }
     destruct (Kf u Hu) as [Ap Bu]. assert (Bx: bon (f u)) by (apply (Sf u); lra). cbn [PQ]. split. { rewrite aire_pm,aire_ech by (unfold lt2; auto using bon_ech). assert (0<m*m*m*m) by (repeat apply Rmult_lt_0_compat; auto). pose proof (Rmult_lt_0_compat _ _ H0 Ap). lra. }
     intro Hk. exists 1,0,(f u). split. ring. split. now rewrite rot_1. split; auto. split; auto. set (n := (k-(K1+1))%nat).
     destruct (HZ ltac:(lia)) as [Z1 _]. destruct (HT o4 (s k) bx0 (Bs k)) as [y0 [_ [g [e [e0 [Sg [G0 [_ Kg]]]]]]]]. fold T in Sg,Kg. assert (E4: cE k o4 = o4) by (apply functional_extensionality; intro l; rewrite Z1; reflexivity). 
     set (r := Rmin d e). assert (R0: 0<r /\ r<=d /\ r<=e) by (unfold r; split; [now apply Rmin_pos|split; [apply Rmin_l|apply Rmin_r]]).
     assert (PR: forall p o, Rabs (f u p o-g u p o)<=ecartK B T*(K0*(63/64)^n)).
     { apply (proche f g r T B (K0*(63/64)^n)); try lra; auto. eapply sol_inc; [| |exact Sf]; lra. eapply sol_inc; [| |exact Sg]; lra. intros t' p o Ht'. split; [apply Kf|apply Kg]; auto. intros p o. rewrite F0,G0. apply HL; auto using bx0. intro j. unfold o4. rewrite Rminus_0_r. apply decroit. unfold n. lia. }
     rewrite E4 in G0. pose proof (equi_g g _ _ _ Sg ltac:(lra) G0 u ltac:(lra)) as GG. intros p q. pose proof (PR p CG) as P1. pose proof (PR q CG) as P2. rewrite (GG q p) in P2. pose proof (ecartK_mon B T TM TB) as Em. assert (Q0: 0<=K0*(63/64)^n) by (apply Rmult_le_pos; auto; apply pow_le; lra).
     assert (Q1: ecartK B T*(K0*(63/64)^n)<=ecartK B TM*(K0*(63/64)^n)) by (apply Rmult_le_compat_r; auto). replace (f u p CG-f u q CG) with ((f u p CG-g u p CG)-(f u q CG-g u p CG)) by ring. eapply Rle_trans; [apply Rabs_triang|]. rewrite Rabs_Ropp. unfold Kc. replace (2*ecartK B TM*K0*(63/64)^n) with (2*(ecartK B TM*(K0*(63/64)^n))) by ring. lra. Qed.
Lemma duree n : ts Tn (S n)<=TA sa+TM*(1-(1/2)^n).
Proof. induction n as [|n IH]. simpl. lra. change (ts Tn (S (S n))) with (ts Tn (S n)+Tn (S n)). cbn [Tn]. destruct (HE n) as [_ [_ [_ [_ H]]]]. destruct (H (z n) (z (S n)) (s n) (Bz n) (Bz (S n)) (Bs n) (EE n)) as [_ [TB [y [[T0 _] _]]]]. pose proof (mm3 n) as m3. pose proof (mm0 n) as m0. assert (0<mm n*mm n*mm n) by (repeat apply Rmult_lt_0_compat; auto).
 assert (TT n (s n)*(mm n*mm n*mm n)<=TM*(1/2)^S n) by (apply Rmult_le_compat; lra). simpl in *. lra. Qed.
Lemma duree_b : exists L, forall n, ts Tn n<=L.
Proof. exists (TA sa+TM). intros [|n]. simpl. pose proof (proj1 (morceaux 0)). cbn [Tn] in H. lra. pose proof (duree n). pose proof (pow_lt (1/2) n ltac:(lra)). nra. Qed.
Definition chute (F:R->etat) (Ti:R) := forall e, 0<e -> exists eta, 0<eta /\ forall t, 0<=t -> Ti-eta<t<Ti -> forall p q, /F t p CG<e /\ Rabs (F t p CG/F t q CG-1)<e.
Theorem queue : exists F Ti dl, 0<dl /\ 0<Ti /\ sol 1 F (-dl) Ti /\ F 0 = S6 (cA za) /\ (forall t, 0<t<Ti -> aire (F t)<>0) /\ chute F Ti.
Proof. destruct (recolle_inf Yn Tn PQ PQ_rot morceaux duree_b) as [F [Ti [dl [dl0 [Ti0 [I1 [I2 [SF [F0 KP]]]]]]]]]. exists F,Ti,dl. split; auto. split; auto. split; auto. split. exact F0.
 assert (RG: forall t, 0<=t<Ti -> exists k, ts Tn k<=t<ts Tn (S k)) by (intros t Ht; exact (rang Tn Ti t I2 Ht)).
 split.
 - intros t Ht. destruct (RG t ltac:(lra)) as [k Hk]. pose proof (KP k t ltac:(lra)) as Q. destruct k as [|k]; cbn [PQ] in Q. apply Q. simpl. lra. apply Q.
 - intros e He. assert (Kc0: 0<=Kc) by (unfold Kc; pose proof (ecartK0 B TM); apply Rmult_le_pos; auto; lra).
   destruct (pow_lt_1_zero (1/2) ltac:(rewrite Rabs_right; lra) (e/(2*B+1)) ltac:(apply Rdiv_lt_0_compat; lra)) as [n1 N1]. destruct (pow_lt_1_zero (63/64) ltac:(rewrite Rabs_right; lra) (e/(2*B*Kc+1)) ltac:(apply Rdiv_lt_0_compat; [auto|assert (0<=2*B*Kc) by (apply Rmult_le_pos; lra); lra])) as [n2 N2].
   set (k0 := (K1+1+n1+n2)%nat). exists (Ti-ts Tn (S k0)). split. pose proof (I1 (S k0)). lra. intros t Ht0 Ht p q. destruct (RG t ltac:(lra)) as [j Hj].
   assert (Hj0: (S k0<=j)%nat). { destruct (Nat.le_gt_cases (S k0) j) as [|L]; auto. exfalso. pose proof (ts_mon Yn Tn PQ morceaux (S j) (S k0) ltac:(lia)). lra. }
   destruct j as [|k]; [lia|]. pose proof (KP (S k) t ltac:(lra)) as [_ Q]. destruct (Q ltac:(unfold k0 in *; lia)) as [c [a [x [_ [-> [Bx [Bo Eq]]]]]]]. clear Q. pose proof (mm0 k) as m0. set (m := mm k) in *.
   set (sw := fun p => match p with A3 => A1 | A2 => A2 | A1 => A3 end). assert (EG: forall p, rot c a (pm 3 (ech m x)) p CG = x (sw p) CG/(m*m)) by (intros [| |]; reflexivity). rewrite !EG.
   assert (GB: forall p, 0<x p CG /\ /x p CG<=2*B). { intro r. destruct (proj1 Bx r) as [g0 g1]. split; auto. pose proof (Bo r CX) as b1. pose proof (Bo r CY) as b2. assert (X1: x r CX^2<=B^2) by (rewrite <- pow2_abs; apply pow_incr; split; [apply Rabs_pos|auto]). assert (X2: x r CY^2<=B^2) by (rewrite <- pow2_abs; apply pow_incr; split; [apply Rabs_pos|auto]).
     assert (Y1: 1<=(x r CG*(2*B))^2). { rewrite <- g1. replace ((x r CG*(2*B))^2) with (x r CG^2*(4*B^2)) by ring. apply Rmult_le_compat_l. apply pow2_ge_0. pose proof (pow2_ge_0 B). lra. } assert (Y2: 0<=x r CG*(2*B)) by (apply Rmult_le_pos; lra). assert (Y3: 1<=x r CG*(2*B)) by nra.
     apply Rmult_le_reg_l with (x r CG); auto. rewrite Rinv_r by lra. exact Y3. }
   destruct (GB (sw p)) as [gp ip]. destruct (GB (sw q)) as [gq iq]. split.
   + replace (/(x (sw p) CG/(m*m))) with ((m*m)*/x (sw p) CG) by (field; split; lra).
     assert (H1: m*m<=(1/2)^n1). { assert (m*m<=(1/2)^k). { unfold m. clear. induction k as [|k IH]. unfold mm. simpl. lra. rewrite mmS. simpl. pose proof (mm0 k). nra. } eapply Rle_trans; [exact H|]. apply pow_dec. lra. unfold k0 in *; lia. }
     specialize (N1 n1 (Nat.le_refl _)). rewrite Rabs_right in N1 by (apply Rle_ge,pow_le; lra). apply Rle_lt_trans with ((1/2)^n1*(2*B+1)). apply Rmult_le_compat; try lra. nra. apply Rlt_le,Rinv_0_lt_compat; auto. apply Rmult_lt_reg_r with (/(2*B+1)). apply Rinv_0_lt_compat; lra. rewrite Rmult_assoc,Rinv_r,Rmult_1_r by lra. exact N1.
   + replace (x (sw p) CG/(m*m)/(x (sw q) CG/(m*m))-1) with ((x (sw p) CG-x (sw q) CG)*/x (sw q) CG) by (field; split; lra). rewrite Rabs_mult,(Rabs_right (/x (sw q) CG)) by (apply Rle_ge,Rlt_le,Rinv_0_lt_compat; auto).
     specialize (N2 (k-(K1+1))%nat ltac:(unfold k0 in *; lia)). rewrite Rabs_right in N2 by (apply Rle_ge,pow_le; lra). set (q0 := (63/64)^(k-(K1+1))) in *. assert (q00: 0<=q0) by (apply pow_le; lra). assert (KB: 0<=2*B*Kc) by (apply Rmult_le_pos; lra).
     apply Rle_lt_trans with (Kc*q0*(2*B)). apply Rmult_le_compat; [apply Rabs_pos|apply Rlt_le,Rinv_0_lt_compat; exact gq|apply Eq|exact iq]. apply Rle_lt_trans with (q0*(2*B*Kc+1)). lra. apply Rmult_lt_reg_r with (/(2*B*Kc+1)). apply Rinv_0_lt_compat; lra. rewrite Rmult_assoc,Rinv_r,Rmult_1_r by lra. exact N2. Qed.
End Queue.
