(* Resultat XLI. Le principe du minimum de densite : les corps ranges autour du cercle, leurs equations, et la conclusion. *)
From Coq Require Import Reals Lra Lia Psatz ZArith. From Coquelicot Require Import Coquelicot. Require Import Expo41 Ecarts41 Images41 Bilan41 Fractions41 Coeur41. Open Scope R_scope.
Notation "# k" := (Z.of_nat k) (at level 5, format "# k").
Section Z.
Variables (j:nat)(t w:Z->R)(c:R). (* n = j+2 corps ; t k : angle du k-ieme, w k : sa masse *)
Let n := (#j+2)%Z.
Hypothesis H1 : forall k, t k<t (k+1)%Z. Hypothesis H2 : forall k, t (k+n)%Z = t k+2*PI.
Hypothesis H3 : forall k, 0<w k. Hypothesis H4 : forall k, w (k+n)%Z = w k.
Hypothesis HR : forall i, som (fun k=>w (i+1+#k)%Z*ff (t (i+1+#k)%Z-t i)) (S j) = c.
Hypothesis HT : forall i, som (fun k=>w (i+1+#k)%Z*fd (t (i+1+#k)%Z-t i)) (S j) = 0.
Lemma tm a (q:nat) : t a<=t (a+#q)%Z.
Proof. induction q as [|q IH]. replace (a+#0)%Z with a by lia. lra. replace (a+#(S q))%Z with (a+#q+1)%Z by lia. pose proof (H1 (a+#q)%Z). lra. Qed.
Lemma tmz a b : (a<=b)%Z -> t a<=t b. Proof. intro H. replace b with (a+#(Z.to_nat (b-a)))%Z by lia. apply tm. Qed.
Lemma tms a b : (a<b)%Z -> t a<t b. Proof. intro H. pose proof (H1 a). pose proof (tmz (a+1) b ltac:(lia)). lra. Qed.
Section I.
Variable i:Z. Let l := t (i+1)%Z-t i.
Lemma l_b : 0<l<2*PI. Proof. unfold l. pose proof (H1 i). pose proof (tms (i+1) (i+n) ltac:(unfold n; lia)). rewrite H2 in H0. lra. Qed.
Definition Q (k:nat) := t (i+1+#k)%Z-t (i+1)%Z.
Lemma Q0 : Q O = 0. Proof. unfold Q. replace (i+1+#0)%Z with (i+1)%Z by lia. ring. Qed.
Lemma Qd k : Q k<Q (S k). Proof. unfold Q. pose proof (tms (i+1+#k) (i+1+#(S k)) ltac:(lia)). lra. Qed.
Lemma QN : l+Q (S j) = 2*PI. Proof. unfold Q, l. replace (i+1+#(S j))%Z with (i+n)%Z by (unfold n; lia). rewrite H2. ring. Qed.
Lemma Qb k : (k<j)%nat -> 0<Q (S k) /\ Q (S k)+l<2*PI.
Proof. intro H. split. pose proof (tms (i+1) (i+1+#(S k)) ltac:(lia)). unfold Q. lra. rewrite <-QN. unfold Q. pose proof (tms (i+1+#(S k)) (i+1+#(S j)) ltac:(lia)). lra. Qed.
(* l'equation (E) : combinaison des equations des corps i et i+1 *)
Lemma equation : w i*(ff l-l*fd l)-w (i+1)%Z*ff l = som (fun k=>w (i+2+#k)%Z*KK l (Q (S k))) j.
Proof. pose proof (HR i) as a. pose proof (HR (i+1)%Z) as b. pose proof (HT (i+1)%Z) as d. rewrite som_dec in a. cbn [som] in b, d.
 assert (e: (i+1+1+#j)%Z = (i+n)%Z) by (unfold n; lia). rewrite e, H2, H4 in b, d. replace (t i+2*PI-t (i+1)%Z) with (2*PI-l) in b, d by (unfold l; ring). rewrite ff_sym in b. rewrite fd_sym in d.
 replace (i+1+#0)%Z with (i+1)%Z in a by lia. fold l in a.
 rewrite (som_ext _ (fun k=>w (i+2+#k)%Z*ff (Q (S k)+l))) in a. 2:{ intros k _. unfold Q, l. replace (i+1+#(S k))%Z with (i+2+#k)%Z by lia. do 2 f_equal. ring. }
 rewrite (som_ext _ (fun k=>w (i+2+#k)%Z*ff (Q (S k)))) in b. 2:{ intros k _. unfold Q. replace (i+1+#(S k))%Z with (i+2+#k)%Z by lia. replace (i+1+1+#k)%Z with (i+2+#k)%Z by lia. reflexivity. }
 rewrite (som_ext _ (fun k=>w (i+2+#k)%Z*fd (Q (S k)))) in d. 2:{ intros k _. unfold Q. replace (i+1+#(S k))%Z with (i+2+#k)%Z by lia. replace (i+1+1+#k)%Z with (i+2+#k)%Z by lia. reflexivity. }
 unfold KK. rewrite (som_ext _ (fun k=>(w (i+2+#k)%Z*ff (Q (S k)+l)+(-1)*(w (i+2+#k)%Z*ff (Q (S k))))+(-l)*(w (i+2+#k)%Z*fd (Q (S k))))) by (intros; ring). rewrite !som_plus, !som_scal.
 set (S1:=som (fun k=>w (i+2+#k)%Z*ff (Q (S k)+l)) j) in *. set (S2:=som (fun k=>w (i+2+#k)%Z*ff (Q (S k))) j) in *. set (S3:=som (fun k=>w (i+2+#k)%Z*fd (Q (S k))) j) in *. assert (E3: S3 = w i*fd l) by lra. rewrite E3. lra. Qed.
(* si la densite masse/ecart est minimale au corps i, du cote de l'ecart suivant, tous les ecarts sont egaux *)
Hypothesis Min : forall k, w i/l*(t (k+1)%Z-t k)<=w k /\ w i/l*(t k-t (k-1)%Z)<=w k.
Lemma ro : 0<w i/l. Proof. pose proof l_b. apply Rdiv_lt_0_compat; [apply H3|lra]. Qed.
Lemma ecarts : forall k, t (i+1+#k+1)%Z-t (i+1+#k)%Z = l \/ (j<k)%nat.
Proof. pose proof l_b as L. pose proof ro as r0. set (r:=w i/l) in *. set (m:=fun k:nat=>w (i+1+#k)%Z/r).
 assert (wl: w i = r*l) by (unfold r; field; lra).
 assert (Mm: forall k, t (k+1)%Z-t k<=w k/r /\ t k-t (k-1)%Z<=w k/r). { intro k. destruct (Min k) as [a b]. split; (apply Rmult_le_reg_l with r; [auto|]); replace (r*(w k/r)) with (w k) by (field; lra); auto. }
 set (C:=Rmax (Q 1-Q 0-l) 0). destruct (inegalite Q m j l Q0 (fun k _=>Qd k)) with (c:=C) as [R|I].
 - intros k Hk. unfold m, Q. destruct (Mm (i+1+#(S k))%Z) as [a b]. replace (i+1+#(S k)-1)%Z with (i+1+#k)%Z in b by lia. replace (i+1+#(S k)+1)%Z with (i+1+#(S (S k)))%Z in a by lia. lra.
 - lra.
 - apply QN.
 - unfold Q. destruct (Mm i) as [_ b]. replace (i+1+#(S j))%Z with (i+n)%Z by (unfold n; lia). replace (i+1+#j)%Z with (i-1+n)%Z by (unfold n; lia). rewrite !H2. replace (w i/r) with l in b by (rewrite wl; field; lra). lra.
 - unfold C. destruct (Rle_dec (Q 1-Q 0) l) as [h|h]. left. split; auto. apply Rmax_right. lra. right. split. lra. apply Rmax_left. lra.
 - intro k. destruct (le_lt_dec k j) as [h|h]; [left|now right]. pose proof (R k h) as e. unfold Q in e. replace (i+1+#(S k))%Z with (i+1+#k+1)%Z in e by lia. lra.
 - exfalso. pose proof equation as E. assert (E': som (fun k=>m (S k)*(ff (Q (S k)+l)-ff (Q (S k))-l*fd (Q (S k)))) j = l*(ff l-l*fd l)-w (i+1)%Z/r*ff l).
   { rewrite (som_ext _ (fun k=>/r*(w (i+2+#k)%Z*KK l (Q (S k))))). rewrite som_scal, <-E, wl. field. lra. intros k _. unfold m, KK. replace (i+1+#(S k))%Z with (i+2+#k)%Z by lia. field. lra. }
   rewrite E' in I. pose proof (ff_pos l L) as fp. assert (K: l+C<=w (i+1)%Z/r). { destruct (Mm (i+1)%Z) as [a b]. replace (i+1-1)%Z with i in b by lia. fold l in b. unfold C. destruct (Rle_dec (Q 1-Q 0-l) 0). rewrite Rmax_right by lra. lra. rewrite Rmax_left by lra. rewrite Q0. unfold Q. replace (i+1+#1)%Z with (i+1+1)%Z by lia. lra. }
   assert ((l+C)*ff l<=w (i+1)%Z/r*ff l) by (apply Rmult_le_compat_r; lra). lra. Qed.
End I.
(* periodicite *)
Lemma per (h:Z->R) : (forall k, h (k+n)%Z = h k) -> forall k, h k = h (k mod n)%Z.
Proof. intros H k. assert (N: (0<n)%Z) by (unfold n; lia). assert (P: forall q:nat, forall a, h (a+#q*n)%Z = h a). { induction q as [|q IH]; intro a. f_equal. lia. replace (a+#(S q)*n)%Z with (a+#q*n+n)%Z by lia. now rewrite H. }
 assert (P': forall z a, h (a+z*n)%Z = h a). { intros z a. destruct (Z_le_dec 0 z). rewrite <-(P (Z.to_nat z) a). f_equal. f_equal. rewrite Z2Nat.id; lia. rewrite <-(P (Z.to_nat (-z)) (a+z*n)%Z). f_equal. rewrite Z2Nat.id by lia. ring. }
 rewrite (Z.div_mod k n) at 1 by lia. rewrite <-(P' (k/n)%Z (k mod n)%Z). f_equal. ring. Qed.
Lemma reg_ecarts i : (forall k, t (i+1+#k+1)%Z-t (i+1+#k)%Z = t (i+1)%Z-t i \/ (j<k)%nat) -> forall k, t (k+1)%Z-t k = 2*PI/IZR n.
Proof. intro H. set (l:=t (i+1)%Z-t i) in *. assert (N: (0<n)%Z) by (unfold n; lia). set (h:=fun k=>t (k+1)%Z-t k). assert (Ph: forall k, h (k+n)%Z = h k). { intro k. unfold h. replace (k+n+1)%Z with (k+1+n)%Z by ring. rewrite !H2. ring. }
 assert (A: forall k, h k = l). { intro k. pose proof (per (fun z=>h (z+(i+1))%Z)) as Pz. cbv beta in Pz. replace k with (k-(i+1)+(i+1))%Z by ring. rewrite Pz. 2:{ intro z. replace (z+n+(i+1))%Z with (z+(i+1)+n)%Z by ring. apply Ph. }
   set (z:=((k-(i+1)) mod n)%Z). pose proof (Z.mod_pos_bound (k-(i+1)) n N) as B. fold z in B. destruct (H (Z.to_nat z)) as [e|e]. unfold h. replace (z+(i+1))%Z with (i+1+#(Z.to_nat z))%Z by lia. exact e.
   replace z with (n-1)%Z by (unfold n in *; lia). replace (n-1+(i+1))%Z with (i+n)%Z by ring. now rewrite Ph. }
 assert (T: forall q:nat, t (i+#q)%Z = t i+INR q*l). { induction q as [|q IH]. replace (i+#0)%Z with i by lia. simpl. ring. replace (i+#(S q))%Z with (i+#q+1)%Z by lia. pose proof (A (i+#q)%Z) as a. unfold h in a. rewrite S_INR. lra. }
 pose proof (T (Z.to_nat n)) as E. rewrite Z2Nat.id, H2 in E by lia. rewrite INR_IZR_INZ, Z2Nat.id in E by lia. intro k. change (h k = 2*PI/IZR n). rewrite A. assert (0<IZR n) by (apply IZR_lt; lia). apply Rmult_eq_reg_l with (IZR n); [|lra]. replace (IZR n*(2*PI/IZR n)) with (2*PI) by (field; lra). lra. Qed.
(* polygone regulier : les masses sont egales *)
Lemma reg_masses i : (forall k, t (k+1)%Z-t k = 2*PI/IZR n) -> (forall k, w i<=w k) -> forall k, w k = w i.
Proof. intros Hr Hw. pose proof (l_b i) as L. set (l:=t (i+1)%Z-t i) in *. assert (N: (0<n)%Z) by (unfold n; lia).
 assert (T: forall a (q:nat), t (a+#q)%Z = t a+INR q*l). { intros a q. induction q as [|q IH]. replace (a+#0)%Z with a by lia. simpl. ring. replace (a+#(S q))%Z with (a+#q+1)%Z by lia. pose proof (Hr (a+#q)%Z). pose proof (Hr i). unfold l in *. rewrite S_INR. lra. }
 assert (Qk: forall k, Q i k = INR k*l) by (intro k; unfold Q; rewrite T; ring). pose proof (QN i) as Tot. fold l in Tot. rewrite Qk in Tot.
 (* le polygone a masses egales verifie la meme equation *)
 assert (U: -l*fd l = som (fun k=>KK l (Q i (S k))) j).
 { assert (Sy: som (fun k=>fd (INR (S k)*l)) (S j) = 0). { assert (som (fun k=>fd (INR (S k)*l)) (S j) = -som (fun k=>fd (INR (S k)*l)) (S j)); [|lra]. rewrite (som_rev (fun k=>fd (INR (S k)*l))) at 1. rewrite <-(Rmult_1_l (som _ _)) at 1. replace (-som (fun k=>fd (INR (S k)*l)) (S j)) with ((-1)*som (fun k=>fd (INR (S k)*l)) (S j)) by ring. rewrite <-!som_scal. apply som_ext. intros k Hk. cbv beta.
     replace (INR (S (S j-1-k))*l) with (2*PI-INR (S k)*l). rewrite fd_sym. ring. rewrite <-Tot. replace (S (S j-1-k)) with (S j-k)%nat by lia. rewrite minus_INR, (S_INR k) by lia. ring. }
   unfold KK. rewrite (som_ext _ (fun k=>(ff (INR (S (S k))*l)+(-1)*ff (INR (S k)*l))+(-l)*fd (INR (S k)*l))). 2:{ intros k _. rewrite !Qk, (S_INR (S k)). replace ((INR (S k)+1)*l) with (INR (S k)*l+l) by ring. ring. }
   rewrite !som_plus, !som_scal. assert (Tel: som (fun k=>ff (INR (S (S k))*l)) j = som (fun k=>ff (INR (S k)*l)) j+ff (INR (S j)*l)-ff (INR 1*l)). { clear. induction j as [|p IH]; cbn [som]. ring. rewrite IH. ring. }
   rewrite Tel. cbn [som] in Sy. replace (INR (S j)*l) with (2*PI-l) in * by lra. rewrite ff_sym. rewrite fd_sym in Sy. replace (INR 1*l) with l by (simpl; ring). assert (S3: som (fun k=>fd (INR (S k)*l)) j = fd l) by lra. rewrite S3. ring. }
 pose proof (equation i) as E. fold l in E. assert (Z0: som (fun k=>(w (i+2+#k)%Z-w i)*KK l (Q i (S k))) j+(w (i+1)%Z-w i)*ff l = 0).
 { rewrite (som_ext _ (fun k=>w (i+2+#k)%Z*KK l (Q i (S k))+(-w i)*KK l (Q i (S k)))) by (intros; ring). rewrite som_plus, som_scal, <-U, <-E. ring. }
 pose proof (ff_pos l L) as fp. assert (Kp: forall k, (k<j)%nat -> 0<KK l (Q i (S k))) by (intros k Hk; destruct (Qb i k Hk); apply KK_pos; [lra|auto|exact H0]).
 assert (Pos: forall p, (p<=j)%nat -> 0<=som (fun k=>(w (i+2+#k)%Z-w i)*KK l (Q i (S k))) p /\ (som (fun k=>(w (i+2+#k)%Z-w i)*KK l (Q i (S k))) p = 0 -> forall k, (k<p)%nat -> w (i+2+#k)%Z = w i)).
 { induction p as [|p IH]; intro Hp; cbn [som]. split. lra. intros; lia. destruct (IH ltac:(lia)) as [a b]. pose proof (Kp p ltac:(lia)) as kp. pose proof (Hw (i+2+#p)%Z). assert (0<=(w (i+2+#p)%Z-w i)*KK l (Q i (S p))) by (apply Rmult_le_pos; lra). split. lra. intros E0 k Hk. destruct (Nat.eq_dec k p) as [->|N0].
   assert (F: (w (i+2+#p)%Z-w i)*KK l (Q i (S p)) = 0) by lra. apply Rmult_integral in F. destruct F; lra. apply b. lra. lia. }
 destruct (Pos j ltac:(lia)) as [a b]. pose proof (Hw (i+1)%Z). assert (0<=(w (i+1)%Z-w i)*ff l) by (apply Rmult_le_pos; lra). specialize (b ltac:(lra)). assert (W1: w (i+1)%Z = w i). { assert (F: (w (i+1)%Z-w i)*ff l = 0) by lra. apply Rmult_integral in F. destruct F; lra. }
 intro k. pose proof (per (fun z=>w (z+i)%Z)) as Pz. cbv beta in Pz. replace k with (k-i+i)%Z by ring. rewrite Pz. 2:{ intro z. replace (z+n+i)%Z with (z+i+n)%Z by ring. apply H4. }
 set (z:=((k-i) mod n)%Z). pose proof (Z.mod_pos_bound (k-i) n N) as B. fold z in B. destruct (Z.eq_dec z 0) as [->|z0]. f_equal. destruct (Z.eq_dec z 1) as [->|z1]. rewrite <-W1. f_equal. ring.
 replace (z+i)%Z with (i+2+#(Z.to_nat (z-2)))%Z by lia. apply b. unfold n in B. lia. Qed.
Theorem cas_droit i : (forall k, w i/(t (i+1)%Z-t i)*(t (k+1)%Z-t k)<=w k /\ w i/(t (i+1)%Z-t i)*(t k-t (k-1)%Z)<=w k) -> (forall k, t (k+1)%Z-t k = 2*PI/IZR n) /\ (forall k, w k = w i).
Proof. intro M. pose proof (reg_ecarts i (ecarts i M)) as R. split; auto. apply reg_masses; auto. intro k. destruct (M k) as [a _]. rewrite R in a. rewrite R in a. assert (0<2*PI/IZR n) by (rewrite <-(R i); pose proof (H1 i); lra). replace (w i/(2*PI/IZR n)*(2*PI/IZR n)) with (w i) in a by (field; pose proof PI_RGT_0; split; [intro F; rewrite F in H; unfold Rdiv in H; rewrite Rinv_0 in H; lra|lra]). exact a. Qed.
End Z.
