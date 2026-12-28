(* Resultat VI : retour aux trois corps, au sens exact des theoremes precedents (Mouvement2, Final2, Suites2) ; lettres d'une suite bi-infinie. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool FunctionalExtensionality. From Coquelicot Require Import Coquelicot.
Require Import Mouvement2 Perm2 Final2 Suites2.
Require Import SuiteM FlotM ArcM BoutsM SymM BalletM Code6M Depart6M Vol6M Appli6M Norm6M Forme6M Unic6M Vols6M Glob6M Point6M.
Import ListNotations. Open Scope R_scope.
Theorem globale_mv mu Q : pos_ms mu -> (forall A B, sol mu Q A B) -> mom mu (Q 0) = 0 -> ene mu (Q 0) = -1 -> solution_globale (m1 mu) (m2 mu) (m3 mu) (mv mu Q).
Proof. intros MM H M0 E0. assert (T0: tot mu<>0) by (pose proof (tot0 mu MM); lra). assert (SQ: forall t, bon (Q t) /\ forall p c, is_derive (fun t => Q t p c) t (champ mu (Q t) p c)) by (intro t; apply (H (t-1) (t+1)); lra).
 set (q := mv mu Q). assert (N: forall t, newton (m1 mu) (m2 mu) (m3 mu) q t) by (intro t; destruct (SQ t); apply newton_mv; auto).
 intro t0. constructor. intros t _; apply N. assert (N1: forall t, -1<t -> newton (m1 mu) (m2 mu) (m3 mu) q t) by (intros; apply N). pose proof (Rmax_l t0 0). pose proof (Rmax_r t0 0). exists (Rmax t0 0+1). split. lra. destruct (imp0 mu MM Q (Rmax t0 0+1)) as [i1 i2]. split; [exact i1|]. split; [exact i2|].
 destruct (SQ 0) as [B0 _]. destruct (dis mu MM Q 0 B0) as [e1 [e2 e3]]. destruct B0 as [_ [h1 [h2 [h3 h4]]]]. split.
 - rewrite (c_L (m1 mu) (m2 mu) (m3 mu) (-1) q N1 (Rmax t0 0+1) 0 ltac:(lra) ltac:(lra)). unfold moment,q; cbn [mv x1 y1 x2 y2 x3 y3 vx1 vy1 vx2 vy2 vx3 vy3]. unfold mom in M0. rewrite h1,h2,h3,h4 in M0. match type of M0 with ?e = 0 => transitivity (e/tot mu); [unfold tot,p12,p13,p23 in *; field; exact T0|rewrite M0; unfold Rdiv; ring] end.
 - rewrite (c_E (m1 mu) (m2 mu) (m3 mu) (-1) q N1 (Rmax t0 0+1) 0 ltac:(lra) ltac:(lra)). unfold energie,potentiel. fold q in e1,e2,e3. rewrite e1,e2,e3. unfold cinetique,q; cbn [mv vx1 vy1 vx2 vy2 vx3 vy3]. unfold ene in E0. rewrite h3,h4 in E0. assert (iv: forall a b:R, a/(/b) = a*b) by (intros; unfold Rdiv; now rewrite Rinv_inv). rewrite !iv.
   apply Rle_lt_trans with (-1); [|lra]. apply Req_le. etransitivity; [|exact E0]. unfold ph,tot,p12,p13,p23 in *. field. exact T0. Qed.
(* etat des noms : images des noms locaux 1, 2, 3 *)
Definition et3 := (nat*nat*nat)%type.
Definition pas6 (s:et3) (k:nat) : et3 := let '(a,b,c) := s in match k with 1%nat => (c,b,a) | 2%nat => (a,c,b) | 3%nat => (b,a,c) | _ => s end.
Definition tiers3 (s:et3) := snd s.
Fixpoint im (ks:list nat) (j:nat) := match ks with [] => j | k::r => tau k (im r j) end.
Fixpoint act (ks:list nat) (y:etat) := match ks with [] => y | k::r => pm k (act r y) end.
Definition im3 (ks:list nat) : et3 := (im ks 1,im ks 2,im ks 3).
Definition tous2 (ks:list nat) := forall k, In k ks -> lt2 k.
Lemma im_app a b j : im (a++b) j = im a (im b j). Proof. induction a; simpl; congruence. Qed.
Lemma act_app a b y : act (a++b) y = act a (act b y). Proof. induction a; simpl; congruence. Qed.
Lemma im3_S ks k : lt2 k -> im3 (ks++[k]) = pas6 (im3 ks) k. Proof. intros [->|[->| ->]]; unfold im3,pas6; rewrite !im_app; reflexivity. Qed.
Lemma act_rot ks c s y : act ks (rot c s y) = rot c s (act ks y). Proof. induction ks; simpl; auto. now rewrite IHks,pm_rot. Qed.
Lemma act_bon ks y : bon y -> bon (act ks y). Proof. intro H. induction ks; simpl; auto. now apply bon_pm. Qed.
Lemma act_typ ks j y : tous2 ks -> bon y -> typ j y -> typ (im ks j) (act ks y).
Proof. intros H B T. induction ks as [|k r IH]; simpl; auto. apply typ_pm. apply H; now left. now apply act_bon. apply IH. intros x Hx. apply H; now right. Qed.
Lemma act_aire ks y : tous2 ks -> bon y -> aire (act ks y) = 0 -> aire y = 0.
Proof. intros H B. induction ks as [|k r IH]; simpl; auto. intro E. rewrite aire_pm in E; [|apply H; now left|now apply act_bon]. apply IH; [|lra]. intros x Hx. apply H; now right. Qed.
Fixpoint deb6 (ks:nat->nat) (n:nat) : list nat := match n with O => [] | S n => deb6 ks n++[ks n] end.
Lemma Pm_act ks n : forall y, Pm ks n y = act (deb6 ks n) y. Proof. induction n; intro y; simpl; auto. now rewrite IHn,act_app. Qed.
Lemma deb6_tous ks n : (forall l, lt2 (ks l)) -> tous2 (deb6 ks n). Proof. intro H. induction n; intros k Hk; simpl in Hk. contradiction. apply in_app_or in Hk. destruct Hk as [Hk|[<-|[]]]; auto. Qed.
Definition tr (j:nat) := match j with 1%nat => 2%nat | 2%nat => 1%nat | _ => j end.
Lemma tr_tau k j : lt2 k -> tr (tau (rk k) j) = tau k (tr j). Proof. intros [->|[->| ->]]; destruct j as [|[|[|[|j]]]]; reflexivity. Qed.
Lemma typ_ren j y : bon y -> typ j y -> typ (tr j) (ren y).
Proof. intros B [H K]. split. rewrite aire_ren,H by auto. ring. destruct j as [|[|[|[|j]]]]; try contradiction; cbn [tr]; unfold ps,ren in *; lra. Qed.
Lemma tr_im ks j : tous2 ks -> tr (im (map rk ks) j) = im ks (tr j).
Proof. intro H. induction ks as [|k r IH]; [reflexivity|]. cbn [map im]. rewrite tr_tau by (apply H; now left). f_equal. apply IH. intros x Hx. apply H; now right. Qed.
(* une suite croissante de pas minores est non bornee et decoupe la droite *)
Lemma decoupe (ta:Z->R) tm : 0<tm -> (forall l, ta l+tm<=ta (l+1)%Z) -> forall t, exists l, ta l<=t<ta (l+1)%Z.
Proof. intros T0 H t. assert (U: forall n, ta 0%Z+INR n*tm<=ta (Z.of_nat n)). { induction n. simpl. lra. rewrite S_INR. replace (Z.of_nat (S n)) with (Z.of_nat n+1)%Z by lia. pose proof (H (Z.of_nat n)). lra. }
 assert (V: forall n, ta (-Z.of_nat n)%Z+INR n*tm<=ta 0%Z). { induction n. simpl. lra. rewrite S_INR. pose proof (H (-Z.of_nat (S n))%Z) as h. replace (-Z.of_nat (S n)+1)%Z with (-Z.of_nat n)%Z in h by lia. lra. }
 assert (W: exists n, Rabs (t-ta 0%Z)<INR n*tm). { destruct (nfloor_ex (Rmax 0 (Rabs (t-ta 0%Z)/tm)) (Rmax_l _ _)) as [n [_ Hn]]. exists (S n). rewrite <- S_INR in Hn. pose proof (Rmax_r 0 (Rabs (t-ta 0%Z)/tm)). apply Rmult_lt_reg_r with (/tm). now apply Rinv_0_lt_compat. rewrite Rmult_assoc,Rinv_r,Rmult_1_r by lra. unfold Rdiv in *. lra. }
 destruct W as [n Hn]. specialize (U n). specialize (V n). apply Rabs_lt_between in Hn. assert (A: ta (-Z.of_nat n)%Z<=t) by lra. assert (B: t<ta (Z.of_nat n)) by lra. replace (Z.of_nat n) with (-Z.of_nat n+Z.of_nat (n+n))%Z in B by lia. set (a := (-Z.of_nat n)%Z) in *. clearbody a. clear U V Hn. induction (n+n)%nat as [|m IH].
 - rewrite Z.add_0_r in B. lra. - destruct (Rlt_dec t (ta (a+Z.of_nat m)%Z)) as [L|L]; auto. exists (a+Z.of_nat m)%Z. replace (a+Z.of_nat m+1)%Z with (a+Z.of_nat (S m))%Z by lia. lra. Qed.
