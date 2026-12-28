(* Une suite de vols indexee par Z donne une solution definie pour tout temps ; si la suite est periodique et ramene les noms des corps, la solution est periodique a une rotation pres. *)
From Coq Require Import Reals Ranalysis5 ZArith Lra Lia Psatz List Bool FunctionalExtensionality. From Coquelicot Require Import Coquelicot.
Require Import Mouvement2 Perm2 Final2 Suites2 Enum.
Require Import SuiteM FlotM ArcM BoutsM SymM BalletM Code6M Depart6M Vol6M Appli6M Norm6M Forme6M Unic6M Vols6M Glob6M Point6M Real9M Miroir10M Boucle10M.
Import ListNotations. Open Scope R_scope.
Lemma Zind2 (P:Z->Prop) : P 0%Z -> (forall l, P l <-> P (l+1)%Z) -> forall l, P l.
Proof. intros H0 HS l. destruct (Z_le_dec 0 l) as [H|H]. - replace l with (Z.of_nat (Z.to_nat l)) by lia. generalize (Z.to_nat l) as m. induction m as [|m IH]; auto. replace (Z.of_nat (S m)) with (Z.of_nat m+1)%Z by lia. exact (proj1 (HS _) IH).
 - replace l with (-Z.of_nat (Z.to_nat (-l)))%Z by lia. generalize (Z.to_nat (-l)) as m. induction m as [|m IH]; auto. apply (proj2 (HS _)). now replace (-Z.of_nat (S m)+1)%Z with (-Z.of_nat m)%Z by lia. Qed.
(* ---- a chaque alignement le triangle change de sens ---- *)
(* deux fois l'aire orientee du triangle : positive si on tourne a gauche en allant du corps 1 au corps 2 puis au corps 3 *)
Definition sens (q:mouvement) (t:R) := (x2 q t-x1 q t)*(y3 q t-y1 q t)-(y2 q t-y1 q t)*(x3 q t-x1 q t).
Lemma sens_aire mu Q t : pos_ms mu -> sens (mv mu Q) t = aire (Q t). Proof. intro MM. pose proof (tot0 mu MM) as T0. unfold tot in T0. unfold sens,aire. cbn [mv x1 y1 x2 y2 x3 y3]. unfold tot. field. lra. Qed.
Lemma daire_S6 mu w : pos_ms mu -> sain mu w -> daire (S6 mu w)<0.
Proof. intros MM [a [b g]]. destruct (pp0 mu MM) as [q1 [_ [_ [q4 [q5 _]]]]]. pose proof (Rinv_0_lt_compat _ a) as r1. pose proof (Rinv_0_lt_compat _ b) as r2. pose proof (sqrt_lt_R0 _ g) as C. fold (cc mu w) in C. unfold daire. cbn [S6]. set (u := /w K1) in *. set (v := /w K2) in *.
 pose proof (Rmult_lt_0_compat _ _ C (Rmult_lt_0_compat _ _ q5 (Rmult_lt_0_compat _ _ r1 r1))). pose proof (Rmult_lt_0_compat _ _ C (Rmult_lt_0_compat _ _ q1 (Rmult_lt_0_compat _ _ r1 r2))). pose proof (Rmult_lt_0_compat _ _ C (Rmult_lt_0_compat _ _ q4 (Rmult_lt_0_compat _ _ r2 r2))). lra. Qed.
Lemma daire_rot c s y : c^2+s^2 = 1 -> daire (rot c s y) = daire y.
Proof. intro E. transitivity ((c^2+s^2)*daire y). unfold daire,rot. ring. rewrite E. ring. Qed.
Lemma daire_ren y : bon y -> daire (ren y) = daire y. Proof. intros [_ [h1 [h2 [h3 h4]]]]. unfold daire,ren. rewrite h1,h2,h3,h4. ring. Qed.
Lemma daire_act ks y : tous2 ks -> bon y -> daire y<>0 -> daire (act ks y)<>0.
Proof. intros H B D. induction ks as [|k r IH]; cbn [act]; auto. rewrite daire_pm. assert (daire (act r y)<>0) by (apply IH; intros x Hx; apply H; now right). lra. apply H; now left. now apply act_bon. Qed.
Lemma d_aire_t mu f A B t : sol mu f A B -> A<t<B -> is_derive (fun t => aire (f t)) t (daire (f t)).
Proof. intros S H. destruct (S t H) as [_ D]. pose proof (D A3 CX) as d1. pose proof (D A2 CY) as d2. pose proof (D A3 CY) as d3. pose proof (D A2 CX) as d4. unfold champ in d1,d2,d3,d4. unfold aire,daire.
 set (a := fun s => f s A3 CX) in *. set (b := fun s => f s A2 CY) in *. set (c := fun s => f s A3 CY) in *. set (e := fun s => f s A2 CX) in *.
 assert (e1: is_derive a t (f t A3 CU)) by exact d1. assert (e2: is_derive b t (f t A2 CV)) by exact d2. assert (e3: is_derive c t (f t A3 CV)) by exact d3. assert (e4: is_derive e t (f t A2 CU)) by exact d4. clear d1 d2 d3 d4.
 change (is_derive (fun s => a s*b s-c s*e s) t ((f t A3 CU*b t+a t*f t A2 CV)-(f t A3 CV*e t+c t*f t A2 CU))). auto_derive. repeat split; eexists; eassumption. rewrite (UD _ _ _ e1),(UD _ _ _ e2),(UD _ _ _ e3),(UD _ _ _ e4). ring. Qed.
Lemma meme_signe (f:R->R) a b : (forall t, a<t<b -> continuous f t) -> (forall t, a<t<b -> f t<>0) -> forall t u, a<t<b -> a<u<b -> 0<f t*f u.
Proof. intros C N. assert (K: forall t u, a<t<b -> a<u<b -> t<u -> 0<f t*f u).
 { intros t u Ht Hu L. pose proof (N t Ht) as nt. pose proof (N u Hu) as nu. destruct (Rlt_dec 0 (f t*f u)) as [P|P]; auto. exfalso.
   destruct (Rtotal_order (f t) 0) as [q|[q|q]]; [|contradiction|].
   - assert (0<f u) by (destruct (Rtotal_order (f u) 0) as [z|[z|z]]; [exfalso; apply P; nra|contradiction|exact z]). destruct (IVT_interv f t u) as [z [Hz E]]; auto. intros x Hx. apply continuity_pt_filterlim. apply C. lra. apply (N z); auto. lra.
   - assert (f u<0) by (destruct (Rtotal_order (f u) 0) as [z|[z|z]]; [exact z|contradiction|exfalso; apply P; nra]). destruct (IVT_interv (fun x => -f x) t u) as [z [Hz E]]; auto; try lra. intros x Hx. apply continuity_pt_opp. apply continuity_pt_filterlim. apply C. lra. apply (N z); lra. }
 intros t u Ht Hu. destruct (Rtotal_order t u) as [L|[<-|L]]. now apply K. pose proof (N t Ht). nra. rewrite Rmult_comm. now apply K. Qed.
Lemma traverse (f:R->R) a b c l : (forall t, a<t<c -> continuous f t) -> is_derive f b l -> l<>0 -> f b = 0 -> a<b<c -> (forall t, a<t<b -> f t<>0) -> (forall t, b<t<c -> f t<>0) -> forall t t', a<t<b -> b<t'<c -> f t*f t'<0.
Proof. intros C D L Z H N1 N2 t t' Ht Ht'. apply is_derive_Reals in D. destruct (D (Rabs l/2) ltac:(pose proof (Rabs_pos_lt l L); lra)) as [d Hd]. pose proof (cond_pos d) as d0.
 assert (K: forall h, h<>0 -> Rabs h<d -> 0<f (b+h)*(h*l)).
 { intros h h0 hd. pose proof (Hd h h0 hd) as q. rewrite Z,Rminus_0_r in q. set (g := f (b+h)/h) in *. replace (f (b+h)) with (g*h) by (unfold g; field; auto). assert (G: 0<g*l). { apply Rabs_def2 in q. unfold Rabs in q. destruct (Rcase_abs l); nra. } replace (g*h*(h*l)) with ((g*l)*(h*h)) by ring. apply Rmult_lt_0_compat; auto. nra. }
 set (e := Rmin (d/2) (Rmin ((b-a)/2) ((c-b)/2))). assert (E: 0<e /\ e<d /\ e<b-a /\ e<c-b). { unfold e. pose proof (Rmin_l (d/2) (Rmin ((b-a)/2) ((c-b)/2))). pose proof (Rmin_r (d/2) (Rmin ((b-a)/2) ((c-b)/2))). pose proof (Rmin_l ((b-a)/2) ((c-b)/2)). pose proof (Rmin_r ((b-a)/2) ((c-b)/2)). split. repeat apply Rmin_glb_lt; lra. lra. }
 destruct E as [e0 [e1 [e2 e3]]]. pose proof (K e ltac:(lra) ltac:(rewrite Rabs_right; lra)) as k1. pose proof (K (-e) ltac:(lra) ltac:(rewrite Rabs_Ropp,Rabs_right; lra)) as k2.
 assert (m1: 0<f t*f (b+-e)) by (apply (meme_signe f a b); auto; try lra; intros; apply C; lra). assert (m2: 0<f (b+e)*f t') by (apply (meme_signe f b c); auto; try lra; intros; apply C; lra).
 set (A := f (b+e)) in *. set (B := f (b+-e)) in *. assert (P: 0< -(A*B)). { assert (q: 0<(A*(e*l))*(B*(-e*l))) by (apply Rmult_lt_0_compat; auto). replace (A*(e*l)*(B*(-e*l))) with (-(A*B)*(e*l)^2) in q by ring. assert (0<(e*l)^2) by (assert (e*l<>0) by (apply Rmult_integral_contrapositive; split; lra); nra). nra. }
 assert (Q: 0<(f t*B)*(A*f t')) by (apply Rmult_lt_0_compat; auto). replace (f t*B*(A*f t')) with (-(f t*f t')*(-(A*B))) in Q by ring. nra. Qed.
Section Z.
Variables (tm:R)(Mm:Z->ms)(K:Z->nat)(W:Z->v4)(T:Z->R). Hypothesis t0m : 0<tm. Hypothesis Mp0 : pos_ms (Mm 0%Z). Hypothesis HMm : forall l, Mm (l+1)%Z = pms (K l) (Mm l). Hypothesis HV : forall l, vol (Mm l) tm (K l) (W l) (W (l+1)%Z) (T l).
Notation M0_ := (Mm 0%Z).
Lemma Mp l : pos_ms (Mm l). Proof. revert l. apply Zind2; auto. intro l. rewrite HMm. split; intro H. now apply pos_pms. apply (pos_pms (K l)) in H. now rewrite pms_pms in H. Qed.
Definition mf (l:nat) := Mm (Z.of_nat l). Definition mba (l:nat) := rms (Mm (-Z.of_nat l)%Z).
Definition wf (l:nat) := W (Z.of_nat l). Definition kf (l:nat) := K (Z.of_nat l). Definition Tf (l:nat) := T (Z.of_nat l).
Definition wba (l:nat) := RR (W (-Z.of_nat l)%Z). Definition kba (l:nat) := rk (K (-Z.of_nat (S l))%Z). Definition Tba (l:nat) := T (-Z.of_nat (S l))%Z.
Lemma mf_S l : mf (S l) = pms (kf l) (mf l). Proof. unfold mf,kf. replace (Z.of_nat (S l)) with (Z.of_nat l+1)%Z by lia. apply HMm. Qed.
Lemma mba_S l : mba (S l) = pms (kba l) (mba l). Proof. unfold mba,kba. replace (-Z.of_nat l)%Z with (-Z.of_nat (S l)+1)%Z by lia. rewrite HMm. symmetry. apply rms_pms'. Qed.
Lemma vf l : vol (mf l) tm (kf l) (wf l) (wf (S l)) (Tf l). Proof. unfold mf,kf,wf,Tf. replace (Z.of_nat (S l)) with (Z.of_nat l+1)%Z by lia. apply HV. Qed.
Lemma vb l : vol (mba l) tm (kba l) (wba l) (wba (S l)) (Tba l). Proof. unfold mba,kba,wba,Tba. replace (-Z.of_nat l)%Z with (-Z.of_nat (S l)+1)%Z by lia. rewrite HMm. apply vol_rev,HV. Qed.
Definition Q := Q6 mf wf Tf Tba.
Definition tz (l:Z) : R := if Z.leb 0 l then tt6 Tf (Z.to_nat l) else -tt6 Tba (Z.to_nat (-l)).
Lemma tz_pos l : tz (Z.of_nat l) = tt6 Tf l. Proof. unfold tz. replace (Z.leb 0 (Z.of_nat l)) with true by (symmetry; apply Z.leb_le; lia). now rewrite Nat2Z.id. Qed.
Lemma tz_neg l : tz (-Z.of_nat l)%Z = -tt6 Tba l. Proof. unfold tz. destruct (Z.leb 0 (-Z.of_nat l)) eqn:E. apply Z.leb_le in E. assert (l = 0)%nat by lia. subst l. simpl. lra. rewrite Z.opp_involutive,Nat2Z.id. reflexivity. Qed.
Lemma tz_S l : tz (l+1)%Z = tz l+T l.
Proof. destruct (Z_le_dec 0 l) as [H|H]. - replace l with (Z.of_nat (Z.to_nat l)) by lia. set (n := Z.to_nat l). replace (Z.of_nat n+1)%Z with (Z.of_nat (S n)) by lia. rewrite !tz_pos. reflexivity.
 - replace l with (-Z.of_nat (S (Z.to_nat (-l-1))))%Z by lia. set (n := Z.to_nat (-l-1)). replace (-Z.of_nat (S n)+1)%Z with (-Z.of_nat n)%Z by lia. rewrite !tz_neg. change (tt6 Tba (S n)) with (tt6 Tba n+Tba n). change (Tba n) with (T (-Z.of_nat (S n))%Z). lra. Qed.
Lemma tzi l : tz l+tm<=tz (l+1)%Z. Proof. rewrite tz_S. pose proof (HV l) as [_ [_ [_ [H _]]]]. lra. Qed.
Lemma tz0 : tz 0%Z = 0. Proof. reflexivity. Qed.
Theorem Q_ok : (forall A B, sol M0_ Q A B) /\ Q 0 = S6 M0_ (W 0%Z) /\ (forall l t, tz l<t<tz (l+1)%Z -> aire (Q t)<>0) /\
 (forall l, exists c a, c^2+a^2 = 1 /\ Q (tt6 Tf l) = rot c a (Pm kf l (S6 (mf l) (wf l)))) /\ (forall l, exists c a, c^2+a^2 = 1 /\ ren (Q (-tt6 Tba l)) = rot c a (Pm kba l (S6 (mba l) (wba l)))).
Proof. destruct (globale mf mba wf wba kf kba Tf Tba tm t0m mf_S mba_S eq_refl vf vb eq_refl) as [G1 [G2 [G3 [G4 [G5 G6]]]]]. split; auto. split; auto. split; [|split; auto].
 intros l t Ht. destruct (Z_le_dec 0 l) as [H|H]. - replace l with (Z.of_nat (Z.to_nat l)) in Ht by lia. set (n := Z.to_nat l) in *. replace (Z.of_nat n+1)%Z with (Z.of_nat (S n)) in Ht by lia. rewrite !tz_pos in Ht. now apply (G4 n).
 - replace l with (-Z.of_nat (S (Z.to_nat (-l-1))))%Z in Ht by lia. set (n := Z.to_nat (-l-1)) in *. replace (-Z.of_nat (S n)+1)%Z with (-Z.of_nat n)%Z in Ht by lia. rewrite !tz_neg in Ht. replace t with (- -t) by ring. apply (G6 n). lra. Qed.
Lemma sain_z l : sain (Mm l) (W l). Proof. apply (HV l). Qed.
Lemma kt2 l : lt2 (K l). Proof. apply (HV l). Qed.
Lemma bonQ t : bon (Q t). Proof. apply (proj1 Q_ok (t-1) (t+1)). lra. Qed.
Notation qq := (mv M0_ Q).
Theorem Q_glob : solution_globale (m1 M0_) (m2 M0_) (m3 M0_) qq.
Proof. destruct (sain_z 0) as [a [b c]]. apply globale_mv. exact Mp0. apply Q_ok. rewrite (proj1 (proj2 Q_ok)). apply mom_S6. rewrite (proj1 (proj2 Q_ok)). now apply ene_S6. Qed.
Definition kn (i:nat) := K (-Z.of_nat (S i))%Z.
Definition Lam (l:Z) : et3 := im3 (if Z.leb 0 l then deb6 kf (Z.to_nat l) else deb6 kn (Z.to_nat (-l))).
Lemma Lam_0 : Lam 0 = (1,2,3)%nat. Proof. reflexivity. Qed.
Lemma Lam_n n : Lam (Z.of_nat n) = im3 (deb6 kf n). Proof. unfold Lam. replace (Z.leb 0 (Z.of_nat n)) with true by (symmetry; apply Z.leb_le; lia). now rewrite Nat2Z.id. Qed.
Lemma Lam_m n : Lam (-Z.of_nat n)%Z = im3 (deb6 kn n). Proof. unfold Lam. destruct (Z.leb 0 (-Z.of_nat n)) eqn:E. apply Z.leb_le in E. assert (n = 0)%nat by lia. subst n. reflexivity. now rewrite Z.opp_involutive,Nat2Z.id. Qed.
Lemma pas6_inv a k : lt2 k -> pas6 (pas6 a k) k = a. Proof. destruct a as [[a b] c]. intros [->|[->| ->]]; reflexivity. Qed.
Lemma Lam_S l : Lam (l+1)%Z = pas6 (Lam l) (K l).
Proof. destruct (Z_le_dec 0 l) as [H|H].
 - replace l with (Z.of_nat (Z.to_nat l)) by lia. set (n := Z.to_nat l). replace (Z.of_nat n+1)%Z with (Z.of_nat (S n)) by lia. rewrite !Lam_n. cbn [deb6]. apply im3_S. apply kt2.
 - replace l with (-Z.of_nat (S (Z.to_nat (-l-1))))%Z by lia. set (n := Z.to_nat (-l-1)). replace (-Z.of_nat (S n)+1)%Z with (-Z.of_nat n)%Z by lia. rewrite !Lam_m. cbn [deb6]. rewrite im3_S by apply kt2. unfold kn at 3. rewrite pas6_inv; auto. apply kt2. Qed.
Lemma lettre_ok l : typ (tiers3 (Lam l)) (Q (tz l)).
Proof. destruct (Z_le_dec 0 l) as [H|H].
 - replace l with (Z.of_nat (Z.to_nat l)) by lia. set (n := Z.to_nat l). rewrite Lam_n. unfold im3,tiers3. cbn [snd]. replace (tz (Z.of_nat n)) with (tt6 Tf n) by (symmetry; apply tz_pos).
   destruct (proj1 (proj2 (proj2 (proj2 Q_ok))) n) as [c [a [cs ->]]]. apply typ_rot; auto. rewrite Pm_act. destruct (sain_z (Z.of_nat n)) as [w1 [w2 _]]. apply act_typ. apply deb6_tous. intro; apply kt2. now apply bon_S6. now apply typ_S6.
 - replace l with (-Z.of_nat (Z.to_nat (-l)))%Z by lia. set (n := Z.to_nat (-l)). rewrite Lam_m. unfold im3,tiers3. cbn [snd]. replace (tz (-Z.of_nat n)%Z) with (-tt6 Tba n) by (symmetry; apply tz_neg).
   destruct (proj2 (proj2 (proj2 (proj2 Q_ok))) n) as [c [a [cs E]]]. rewrite <- (ren_ren (Q _)). assert (Bn: tous2 (deb6 kn n)) by (apply deb6_tous; intro; apply kt2).
   assert (D: deb6 kba n = map rk (deb6 kn n)). { clear. induction n as [|n IH]; simpl deb6; auto. rewrite map_app,IH. reflexivity. }
   replace (im (deb6 kn n) 3%nat) with (tr (im (deb6 kba n) 3%nat)) by (rewrite D,tr_im; auto). apply typ_ren. now apply bon_ren,bonQ. rewrite E. apply typ_rot; auto. rewrite Pm_act.
   destruct (sain_z (-Z.of_nat n)%Z) as [w1 [w2 _]]. destruct (sain_RR _ _ (sain_z (-Z.of_nat n)%Z)) as [w3 [w4 _]]. apply act_typ. apply deb6_tous. intro i. unfold kba. apply lt2_rk,kt2. now apply bon_S6. now apply typ_S6. Qed.
Theorem Q_tous t k : type k qq t -> exists l, tz l = t /\ tiers3 (Lam l) = k.
Proof. intro Ht. apply type_typ in Ht; [|exact Mp0|apply bonQ]. destruct (decoupe tz tm t0m tzi t) as [l [Hl1 Hl2]]. destruct (Req_dec (tz l) t) as [E|N]. exists l. split; auto. apply (typ_unique (Q t)); auto using bonQ. rewrite <- E. apply lettre_ok. exfalso. apply (proj1 (proj2 (proj2 Q_ok)) l t). lra. apply Ht. Qed.
Lemma Q_type l : type (tiers3 (Lam l)) qq (tz l). Proof. apply type_typ. exact Mp0. apply bonQ. apply lettre_ok. Qed.
Lemma daire_Q l : daire (Q (tz l))<>0.
Proof. destruct (Z_le_dec 0 l) as [H|H].
 - replace l with (Z.of_nat (Z.to_nat l)) by lia. set (n := Z.to_nat l). replace (tz (Z.of_nat n)) with (tt6 Tf n) by (symmetry; apply tz_pos).
   destruct (proj1 (proj2 (proj2 (proj2 Q_ok))) n) as [c [a [cs ->]]]. rewrite daire_rot by auto. rewrite Pm_act. destruct (sain_z (Z.of_nat n)) as [w1 [w2 w3]]. apply daire_act. apply deb6_tous. intro; apply kt2. now apply bon_S6. apply Rlt_not_eq,daire_S6. apply Mp. apply sain_z.
 - replace l with (-Z.of_nat (Z.to_nat (-l)))%Z by lia. set (n := Z.to_nat (-l)). replace (tz (-Z.of_nat n)%Z) with (-tt6 Tba n) by (symmetry; apply tz_neg).
   destruct (proj2 (proj2 (proj2 (proj2 Q_ok))) n) as [c [a [cs E]]]. rewrite <- daire_ren by apply bonQ. rewrite E,daire_rot by auto. rewrite Pm_act. pose proof (sain_RR _ _ (sain_z (-Z.of_nat n)%Z)) as SR. fold (wba n) in SR. destruct SR as [w1 [w2 w3]]. apply daire_act. apply deb6_tous. intro i. unfold kba. apply lt2_rk,kt2. now apply bon_S6. apply Rlt_not_eq,daire_S6. unfold mba. apply pos_rms,Mp. split; auto. Qed.
Theorem Q_sens l t t' : tz (l-1)%Z<t<tz l -> tz l<t'<tz (l+1)%Z -> sens qq t*sens qq t'<0.
Proof. intros H H'. rewrite !sens_aire by exact Mp0. pose proof (proj1 (proj2 (proj2 Q_ok))) as NZ. apply (traverse (fun t => aire (Q t)) (tz (l-1)%Z) (tz l) (tz (l+1)%Z) (daire (Q (tz l)))); auto; try lra.
 - intros u _. apply (ex_derive_continuous (fun t => aire (Q t))). eexists. apply (d_aire_t M0_ Q (u-1) (u+1)). apply Q_ok. lra.
 - apply (d_aire_t M0_ Q (tz l-1) (tz l+1)). apply Q_ok. lra. - apply daire_Q. - apply (lettre_ok l).
 - intros u Hu. apply (NZ (l-1)%Z). replace (l-1+1)%Z with l by lia. exact Hu. - intros u Hu. now apply (NZ l). Qed.
(* periodicite *)
Variable N:nat. Hypothesis N0 : (0<N)%nat.
Hypotheses (HK:forall l, K (l+Z.of_nat N)%Z = K l)(HW:forall l, W (l+Z.of_nat N)%Z = W l)(HT:forall l, T (l+Z.of_nat N)%Z = T l)(HL:Lam (Z.of_nat N) = (1,2,3)%nat)(HMp:Mm (Z.of_nat N) = M0_).
Definition Per := tz (Z.of_nat N).
Lemma Per0 : 0<Per.
Proof. assert (Q0: forall m:nat, INR m*tm<=tz (Z.of_nat m)). { induction m as [|m IH]. simpl. rewrite tz0. lra. rewrite S_INR. replace (Z.of_nat (S m)) with (Z.of_nat m+1)%Z by lia. pose proof (tzi (Z.of_nat m)). lra. }
 pose proof (Q0 N) as k. assert (0<INR N) by (apply lt_0_INR; lia). unfold Per. nra. Qed.
Lemma tz_per l : tz (l+Z.of_nat N)%Z = tz l+Per.
Proof. revert l. apply Zind2. rewrite tz0,Z.add_0_l. unfold Per. lra. intro l. pose proof (tz_S l) as a. pose proof (tz_S (l+Z.of_nat N)%Z) as b. replace (l+Z.of_nat N+1)%Z with (l+1+Z.of_nat N)%Z in b by lia. rewrite HT in b. lra. Qed.
Lemma pas6_inj k a b : lt2 k -> pas6 a k = pas6 b k -> a = b. Proof. intros H E. rewrite <- (pas6_inv a k H),<- (pas6_inv b k H). now rewrite E. Qed.
Lemma Lam_per l : Lam (l+Z.of_nat N)%Z = Lam l.
Proof. revert l. apply Zind2. rewrite Z.add_0_l,HL. reflexivity. intro l. replace (l+1+Z.of_nat N)%Z with (l+Z.of_nat N+1)%Z by lia. rewrite !Lam_S,HK. split. now intros ->. apply pas6_inj,kt2. Qed.
Theorem Q_per : exists c s, c^2+s^2 = 1 /\ forall t, Q (t+Per) = rot c s (Q t).
Proof. destruct (proj1 (proj2 (proj2 (proj2 Q_ok))) N) as [c [s [cs E]]]. exists c,s. split; auto. replace (tt6 Tf N) with Per in E by apply tz_pos. rewrite Pm_act in E.
 assert (Tk: tous2 (deb6 kf N)) by (apply deb6_tous; intro; apply kt2). rewrite act_id in E; auto. 2:{ rewrite <- im3_fs by auto. rewrite <- Lam_n. exact HL. }
 unfold wf,mf in E. pose proof (HW 0%Z) as w0. rewrite Z.add_0_l in w0. rewrite w0,HMp,<- (proj1 (proj2 Q_ok)) in E. intro t. set (B := Rabs t+1).
 pose proof (sol_dec M0_ Q (Per-B) (Per+B) (-Per) (proj1 Q_ok _ _)) as S1. replace (Per-B+-Per) with (-B) in S1 by ring. replace (Per+B+-Per) with B in S1 by ring.
 pose proof (sol_rot M0_ c s Q (-B) B cs (proj1 Q_ok _ _)) as S2. pose proof (unicite _ _ _ (-B) B 0 S1 S2 ltac:(unfold B; pose proof (Rabs_pos t); lra)) as U. cbv beta in U. replace (t+Per) with (t- -Per) by ring. apply U.
 replace (0- -Per) with Per by ring. exact E. unfold B; pose proof (Rle_abs t); pose proof (Rle_abs (-t)); rewrite Rabs_Ropp in *; lra. Qed.
End Z.
