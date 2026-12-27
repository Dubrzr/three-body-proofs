(* Une cellule acceptee par le calcul : pour toute place, toute masse et toute energie de la cellule, le troisieme corps s'echappe vers le bas et la paire reste liee. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool Classical. From Bignums Require Import BigN BigZ. From Coquelicot Require Import Coquelicot.
Require Import Num Gen1 Gen2 Gen3 Gen4 Gen5 ModRing Pol3 Pol3P Pol3Q ProgD Pas25 Pas25P Flot Outils Topo1 Vis Conti Mouv Asy Fin25 Fuite25 Depart25. Import ListNotations. Open Scope R_scope.
Notation u1 := (Num.un P). Notation os := (fun i => nth i o_mas 0%nat).
Lemma puM : forallb puro p_mas = true. Proof. vm_compute. reflexivity. Qed.
Definition GM (x:nat->R) (i:nat) : R := match i with
 | 0%nat => facR 1 (x 1%nat) | 1%nat => x 4%nat*x 4%nat*x 4%nat-x 4%nat*x 4%nat-facR 4 (x 6%nat*(x 0%nat*(x 5%nat*x 5%nat*x 5%nat))) | 2%nat => facR 1 (x 3%nat) | 3%nat => facR (-8) (x 2%nat*(x 5%nat*x 5%nat*x 5%nat))-facR 4 (x 6%nat*(x 2%nat*(x 5%nat*x 5%nat*x 5%nat)))
 | 4%nat => facR (-1) (x 1%nat*(x 4%nat*x 4%nat)) | 5%nat => facR (-1) (x 1%nat*(x 0%nat*(x 5%nat*x 5%nat*x 5%nat))+x 3%nat*(x 2%nat*(x 5%nat*x 5%nat*x 5%nat))) | _ => facR 0 (x 6%nat) end.
Lemma ch_GM x i : (i<7)%nat -> ch p_mas os x i = GM x i. Proof. revert i. apply c7; reflexivity. Qed.
Section E.
Variables e mm : R. Hypotheses (He : 1/2<e<=1) (Hmm : 0<mm).
Notation Inv := (Mouv.Inv e mm).
Lemma mv_mas x A B : Inv x -> solK (mv x) A B.
Proof. intro J. unfold solK. apply (sv_sol 7 p_mas os puM (mv x) A B). intros t Ht i Hi. rewrite ch_GM by auto. revert i Hi. apply c7; (evar_last; [apply (mv_d e mm He Hmm x t); [exact J|lia]|]); cbn [df GM]; unfold facR; ring. Qed.
Lemma relk_ x : Inv x -> relk x.
Proof. intros [Ur [r0 [k0 [Kr _]]]]. split; auto. assert (u0: 0<x 4%nat) by nra. split. rewrite sqrt_square by lra. apply Rmult_eq_reg_l with (x 0%nat); [|lra]. rewrite Ur. field. lra.
 assert (S0: 0<x 0%nat*x 0%nat+x 2%nat*x 2%nat) by nra. pose proof (sqrt_lt_R0 _ S0) as Q0. pose proof (sqrt_sqrt _ (Rlt_le _ _ S0)) as Q1. set (s := sqrt (x 0%nat*x 0%nat+x 2%nat*x 2%nat)) in *. apply Rmult_eq_reg_r with s; [|lra]. rewrite Rinv_l by lra.
 assert ((x 5%nat*s-1)*(x 5%nat*s+1) = 0). { replace ((x 5%nat*s-1)*(x 5%nat*s+1)) with (x 5%nat^2*(s*s)-1) by ring. rewrite Q1. replace (x 0%nat*x 0%nat+x 2%nat*x 2%nat) with (x 0%nat^2+x 2%nat^2) by ring. lra. } assert (0<x 5%nat*s) by now apply Rmult_lt_0_compat. nra. Qed.
End E.
Section ABC.
Variables a b c : R. Hypotheses (Ha:Rabs a<=1)(Hb:Rabs b<=1)(Hc:Rabs c<=1). Variable L:nat.
Notation inm := (in3 P a b c).
Let Mu := fun x y m n => m_mul P L P0 a b c Ha Hb Hc x y m n. Let Ad := fun x y m n => m_ad P a b c x y m n. Let Su := fun x y m n => m_su P a b c x y m n. Let Fa_ := fun k x m => m_fa P a b c k x m. Let Iq := fun n y q => m_isq P L P0 a b c Ha Hb Hc 6 n y q.
Lemma rac_ok y n q : inm y n -> 0<y -> rac L n = Some q -> inm (sqrt y) q.
Proof. intros H Y E. unfold rac in E. destruct (isq3 P L 6 n) as [s|] eqn:E1; [|discriminate]. injection E as <-. pose proof (Mu _ _ _ _ H (Iq _ _ _ H Y E1)) as Q. pose proof (sqrt_lt_R0 y Y) as S. replace (sqrt y) with (y*/sqrt y). exact Q. rewrite <- (sqrt_sqrt y) at 1 by lra. field. lra. Qed.
Lemma invp_ok y n q : inm y n -> 0<y -> invp L n = Some q -> inm (/y) q.
Proof. intros H Y E. unfold invp in E. pose proof (Iq _ _ _ (Mu _ _ _ _ H H) (Rmult_lt_0_compat _ _ Y Y) E) as Q. rewrite sqrt_square in Q by lra. exact Q. Qed.
Lemma pour_ok {A} (o:option m3) (f:m3->option A) X : pour o f = Some X -> exists y, o = Some y /\ f y = Some X. Proof. destruct o; cbn; intro H; [eauto|discriminate]. Qed.
Lemma un_ok : inm 1 un3. Proof. exact (m_un P P0 a b c). Qed.
Variables ep ma : m3. Variables eps m : R. Hypotheses (Hep : inm eps ep) (Hma : inm m ma) (M0 : 0<m).
Notation V := (V m). Notation K := (K m eps).
Lemma d2_ok : inm (2+m) (d2 ma). Proof. unfold d2. replace (2+m) with (2*1+m) by ring. apply Ad; auto. apply (Fa_ 2%Z). exact un_ok. Qed.
Lemma vit_ok p g mp mg f X : inm p mp -> inm g mg -> 0<1-p^2+m*g -> vit L ma mp mg f = Some X -> exists mu, inm (1+V p g) mu /\ f mu = Some X.
Proof. intros Hp Hg D E. unfold vit in E. apply pour_ok in E as [v [E1 E2]]. eexists. split; [|exact E2]. apply Ad. exact un_ok. apply (rac_ok _ _ _ (Ad _ _ _ _ (Su _ _ _ _ un_ok (Mu _ _ _ _ Hp Hp)) (Mu _ _ _ _ Hma Hg))) in E1; [|lra]. unfold Depart25.V. replace (1-p^2+m*g) with (1-p*p+m*g) by ring. exact E1. Qed.
Lemma haut_ok g w u mg mw mu f X : inm g mg -> inm w mw -> inm u mu -> 0<u -> 0<K g w -> 0</K g w^2-/u^2 -> haut L ep ma mg mw mu f = Some X -> exists mr mz, inm (/u) mr /\ inm (sqrt (/K g w^2-/u^2)) mz /\ f mr mz = Some X.
Proof. intros Hg Hw Hu U0 K0 Z E. unfold haut in E. apply pour_ok in E as [im [E1 E]]. apply (invp_ok _ _ _ d2_ok ltac:(lra)) in E1. apply pour_ok in E as [q [E2 E]]. pose proof (Ad _ _ _ _ (Su _ _ _ _ Hg (Fa_ 2%Z _ _ Hep)) (Mu _ _ _ _ (Mu _ _ _ _ Hw Hw) E1)) as Hn.
 assert (En: g-2*eps+w*w*/(2+m) = 8*K g w) by (unfold Depart25.K; field; lra). rewrite En in Hn. apply (invp_ok _ _ _ Hn ltac:(lra)) in E2. apply pour_ok in E as [r [E3 E]]. apply (invp_ok _ _ _ Hu U0) in E3. cbv zeta in E. apply pour_ok in E as [z [E4 E]]. exists r,z. split; auto. split; auto.
 pose proof (Fa_ 8%Z _ _ E2) as Hro. replace (8*/(8*K g w)) with (/K g w) in Hro by (field; lra). pose proof (Su _ _ _ _ (Mu _ _ _ _ Hro Hro) (Mu _ _ _ _ E3 E3)) as Hz. replace (/K g w*/K g w-/u*/u) with (/K g w^2-/u^2) in Hz by (field; lra). exact (rac_ok _ _ _ Hz Z E4). Qed.
Lemma kr_ k r z : 0<k -> /k^2 = r^2+z^2 -> k = /sqrt (r*r+z*z).
Proof. intros K0 E. replace (r*r+z*z) with (Rsqr (/k)). rewrite sqrt_Rsqr by (apply Rlt_le,Rinv_0_lt_compat; auto). now rewrite Rinv_inv. unfold Rsqr. replace (r*r+z*z) with (r^2+z^2) by ring. rewrite <- E. field. lra. Qed.
Theorem depZ_ok p g w mp mg mw X : inm p mp -> inm g mg -> inm w mw -> 0<1-p^2+m*g -> 0<K g w -> 0</K g w^2-/(1+V p g)^2 -> depZ L ep ma mp mg mw = Some X -> dansX a b c (Etat m eps 1 p g w) X.
Proof. intros Hp Hg Hw D K0 Z E. unfold depZ in E. apply (vit_ok p g) in E as [mu [Hu E]]; auto. pose proof (V0 m p g) as v0. apply (haut_ok g w (1+V p g)) in E as [mr [mz [Hr [Hz E]]]]; auto; [|lra]. apply pour_ok in E as [mk [E1 E]]. injection E as <-. set (z := sqrt (/K g w^2-/(1+V p g)^2)) in *. set (r := /(1+V p g)) in *.
 assert (r0: 0<r) by (apply Rinv_0_lt_compat; lra). assert (S0: 0<r*r+z*z) by nra. pose proof (Iq _ _ _ (Ad _ _ _ _ (Mu _ _ _ _ Hr Hr) (Mu _ _ _ _ Hz Hz)) S0 E1) as Hk. rewrite <- (kr_ (K g w) r z K0) in Hk. 2: { replace (z^2) with (z*z) by ring. unfold z. rewrite sqrt_sqrt by lra. unfold r. field. split; lra. }
 split. reflexivity. apply c7; cbn [nth Etat]; fold r z; auto. rewrite Rmult_1_l. exact Hz. Qed.
Theorem depW_ok p1 g1 w1 gP t mpn mgn mwn mt mp mg X : 0<=t -> inm p1 mpn -> inm g1 mgn -> inm (-w1) mwn -> inm t mt -> inm (p1*t) mp -> inm (gC g1 gP t) mg -> 0<1-p1^2+m*g1 -> 0<K g1 w1 -> 0</K g1 w1^2-/(1+V p1 g1)^2 ->
 0<1-(p1*t)^2+m*gC g1 gP t -> 0<k2 m eps p1 g1 w1 gP t -> /k2 m eps p1 g1 w1 gP t^2 = (/(1+V (p1*t) (gC g1 gP t)))^2+(Z1 m eps p1 g1 w1*t)^2 -> 0<w2 m eps p1 g1 w1 gP t -> K (gC g1 gP t) (w2 m eps p1 g1 w1 gP t) = k2 m eps p1 g1 w1 gP t ->
 depW L ep ma mpn mgn mwn mt mp mg = Some X -> dansX a b c (Etat m eps 1 (p1*t) (gC g1 gP t) (-w2 m eps p1 g1 w1 gP t)) X.
Proof. intros T0 Hpn Hgn Hwn Ht Hp Hg D1 K1 Z D k0 Ek W0 EK E. unfold depW in E. apply (vit_ok p1 g1) in E as [mun [Hun E]]; auto. pose proof (V0 m p1 g1) as v0. apply (haut_ok g1 (-w1) (1+V p1 g1)) in E as [mr1 [mz1 [_ [Hz1 E]]]]; auto; [|lra|now rewrite K_op|now rewrite K_op]. rewrite K_op in Hz1.
 apply (vit_ok (p1*t) (gC g1 gP t)) in E as [mu [Hu E]]; auto. pose proof (V0 m (p1*t) (gC g1 gP t)) as v1. apply pour_ok in E as [mr [E1 E]]. apply (invp_ok _ _ _ Hu ltac:(lra)) in E1. cbv zeta in E. apply pour_ok in E as [mk [E2 E]]. apply pour_ok in E as [mw [E3 E]]. injection E as <-. fold (Z1 m eps p1 g1 w1) in Hz1. pose proof (Mu _ _ _ _ Hz1 Ht) as Hz.
 set (z := Z1 m eps p1 g1 w1*t) in *. set (r := /(1+V (p1*t) (gC g1 gP t))) in *. set (k := k2 m eps p1 g1 w1 gP t) in *. set (w := w2 m eps p1 g1 w1 gP t) in *. assert (r0: 0<r) by (apply Rinv_0_lt_compat; lra). assert (S0: 0<r*r+z*z) by nra. assert (z0: 0<=z) by (unfold z,Z1; apply Rmult_le_pos; [apply sqrt_pos|auto]).
 pose proof (Iq _ _ _ (Ad _ _ _ _ (Mu _ _ _ _ E1 E1) (Mu _ _ _ _ Hz Hz)) S0 E2) as Hk. rewrite <- (kr_ k r z k0 Ek) in Hk.
 assert (W2: w = sqrt ((2+m)*(8*k+2*eps-gC g1 gP t))) by reflexivity. assert (P2: 0<(2+m)*(8*k+2*eps-gC g1 gP t)) by (apply Rnot_le_lt; intro G; rewrite W2,sqrt_neg_0 in W0 by exact G; lra). pose proof (rac_ok _ _ _ (Mu _ _ _ _ d2_ok (Su _ _ _ _ (Ad _ _ _ _ (Fa_ 8%Z _ _ Hk) (Fa_ 2%Z _ _ Hep)) Hg)) P2 E3) as Hw. rewrite <- W2 in Hw.
 split. reflexivity. apply c7; cbn [nth Etat]; fold r; auto.
 - rewrite K_op. fold w in EK. rewrite EK. replace (1*sqrt (/k^2-/(1+V (p1*t) (gC g1 gP t))^2)) with z. exact Hz. rewrite Ek,Rmult_1_l. replace (r^2+z^2-/(1+V (p1*t) (gC g1 gP t))^2) with (Rsqr z) by (unfold r,Rsqr; field; lra). now rewrite sqrt_Rsqr.
 - replace (-w) with (IZR (-1)*w) by ring. now apply (Fa_ (-1)%Z).
 - rewrite K_op. fold w in EK. now rewrite EK. Qed.
(* la fin *)
Theorem fini_ok y X : dansX a b c y X -> y 6%nat = m -> fini L ep ma X = true -> y 2%nat<0 /\ y 3%nat<0 /\ eps*(2+m)<Phi m (y 2%nat) (y 3%nat).
Proof. intros [LX H] E F. unfold fini in F. cbv zeta in F. unfold g3 in F. apply andb_true_iff in F as [F F3]. apply andb_true_iff in F as [F1 F2]. pose proof (H 2%nat ltac:(lia)) as H2. pose proof (H 3%nat ltac:(lia)) as H3. pose proof (neg_ok a b c Ha Hb Hc _ _ H2 F1) as Z. pose proof (neg_ok a b c Ha Hb Hc _ _ H3 F2) as Wn.
 pose proof (Su _ _ _ _ (Ad _ _ _ _ (Mu _ _ _ _ (Mu _ _ _ _ H3 H3) H2) (Fa_ 8%Z _ _ d2_ok)) (Fa_ 2%Z _ _ (Mu _ _ _ _ d2_ok (Mu _ _ _ _ Hep H2)))) as Q. apply (neg_ok a b c Ha Hb Hc) in Q; [|exact F3]. repeat split; auto. unfold Phi. set (z := y 2%nat) in *. set (w := y 3%nat) in *.
 apply Rmult_lt_reg_l with (-2*z). lra. replace (-2*z*(w^2/2+4*(2+m)/z)) with (-(w*w*z)-8*(2+m)) by (field; lra). lra. Qed.
End ABC.
