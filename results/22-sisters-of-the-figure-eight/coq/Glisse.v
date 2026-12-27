(* Une chaine de vols qui mene de la carte c a son image dans un miroir. On la fait suivre de son reflet : la chaine se referme, et son unique solution,
   apres le premier trajet, se retrouve identique a son image dans un miroir, a un echange de places pres. Apres le second trajet, chaque place est exactement reprise. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool FunctionalExtensionality. From Coquelicot Require Import Coquelicot.
Require Import Mouvement2 Perm2 Final2 Suites2 Enum.
Require Import Suite Flot Arc Bouts Sym Ballet Code6 Depart6 Vol6 Appli6 Norm6 Forme6 Unic6 Vols6 Glob6 Point6 Real9 Miroir10 Boucle10 Reseau10 Tour11 Figures11 ReseauJ.
Import ListNotations. Open Scope R_scope.
Definition gl (y:etat) : etat := ren (mir y).
Lemma sol_gl f A B : sol 1 f A B -> sol 1 (fun t => gl (f t)) A B.
Proof. intro H. pose proof (sol_ren (fun t => mir (f (-t))) _ _ (sol_mir 1 f A B H)) as h. cbv beta in h. replace (- - A) with A in h by ring. replace (- - B) with B in h by ring.
 intros t Ht. pose proof (h t Ht) as [a b]. rewrite Ropp_involutive in a,b. split. exact a. intros p o. eapply is_derive_ext; [|apply b]. intro s. cbv beta. now rewrite Ropp_involutive. Qed.
Lemma gl_bon y : bon y -> bon (gl y). Proof. intro H. now apply bon_ren,bon_mir. Qed.
Definition e12 (i:nat) : nat := match i with 1%nat => 2%nat | 2%nat => 1%nat | _ => i end.
Lemma gl_pos y i : lt2 i -> bon y -> pX (gl y) (e12 i) = -pX y i /\ pY (gl y) (e12 i) = pY y i.
Proof. intros Hi [_ [h1 [h2 _]]]. destruct Hi as [->|[->| ->]]; cbn [e12 pX pY]; unfold gl,ren,mir; rewrite ?h1,?h2; split; field. Qed.
Lemma S6_gl w : sain w -> S6 (RR (EE w)) = gl (S6 w).
Proof. intro H. unfold gl. rewrite mir_S6. symmetry. apply ren_S6; apply (sain_EE w H). Qed.
Lemma rN_rN N : rN (rN N) = N.
Proof. apply functional_extensionality; intro z. apply functional_extensionality; intro z'. apply functional_extensionality; intro t. apply functional_extensionality; intro i. unfold rN. rewrite !sw_sw. now destruct i. Qed.
Lemma avl_avl a : avl (avl a) = a.
Proof. destruct a as [k g d N T]. unfold avl,rvl,mvl. cbn [lk lg ld lN lT]. rewrite rk_rk,!rN_rN,!mC_rC,!rC_rC,!mC_mC. reflexivity. Qed.
Section G.
Variables (tm:R)(L:list lien)(c:v4->v4). Hypotheses (t0m:0<tm)(HL:chem tm c L (rC (mC c)))(L0:L<>[]).
Definition n1 := length L. Definition LL := L++map avl L.
Lemma HLL : chem tm c LL c.
Proof. unfold LL. apply (chem_app _ _ _ (rC (mC c)) _ _ HL). pose proof (chem_avl tm L _ _ HL) as h. replace (rC (mC (rC (mC c)))) with c in h by (rewrite mC_rC,mC_mC,rC_rC; reflexivity). exact h. Qed.
Lemma n10 : (0<n1)%nat. Proof. unfold n1. destruct L; [congruence|simpl; lia]. Qed.
Lemma len2 : length LL = (n1+n1)%nat. Proof. unfold LL,n1. now rewrite app_length,map_length. Qed.
Lemma LL0 : LL<>[]. Proof. intro h. pose proof len2 as q. rewrite h in q. pose proof n10. simpl in q. lia. Qed.
Notation at2 := (at_ LL c). Notation dd := (d0 c).
Lemma demi l : at2 (l+Z.of_nat n1)%Z = avl (at2 l).
Proof. unfold at_,rg,n. rewrite len2. pose proof n10 as N. rewrite Nat2Z.inj_add. set (m := Z.of_nat n1) in *. assert (m0: (0<m)%Z) by (unfold m; lia).
 pose proof (Z.mod_pos_bound l (m+m) ltac:(lia)) as B. pose proof (Z.div_mod l (m+m) ltac:(lia)) as D. set (r := (l mod (m+m))%Z) in *.
 destruct (Z_lt_dec r m) as [H|H].
 - replace ((l+m) mod (m+m))%Z with (r+m)%Z by (apply (Z.mod_unique _ _ (l/(m+m))); [left; lia|lia]). unfold LL. rewrite (app_nth1 _ _ _ (n:=Z.to_nat r)) by (fold n1; lia).
   rewrite app_nth2 by (fold n1; lia). fold n1. replace (Z.to_nat (r+m)-n1)%nat with (Z.to_nat r) by lia. rewrite (nth_indep _ dd (avl dd)) by (rewrite map_length; fold n1; lia). apply map_nth.
 - replace ((l+m) mod (m+m))%Z with (r-m)%Z by (apply (Z.mod_unique _ _ (l/(m+m)+1)); [left; lia|lia]). unfold LL. rewrite (app_nth2 _ _ _ (n:=Z.to_nat r)) by (fold n1; lia). fold n1.
   rewrite app_nth1 by (fold n1; lia). replace (Z.to_nat r-n1)%nat with (Z.to_nat (r-m)) by lia. rewrite (nth_indep (map avl L) dd (avl dd)) by (rewrite map_length; fold n1; lia). rewrite map_nth. symmetry. apply avl_avl. Qed.
Variables (z:Z->v4)(s:Z->R). Hypothesis HS : solch Z (fun l => l+1)%Z (fun l => lN (at2 l)) z s.
Notation HMM := (HM tm LL c HLL LL0).
Lemma demi_sol : (forall l, z (l+Z.of_nat n1)%Z = z l) /\ forall l, s (l+Z.of_nat n1)%Z = s l.
Proof. assert (H': solch Z (fun l => l+1)%Z (fun l => lN (at2 l)) (fun l => z (l+Z.of_nat n1)%Z) (fun l => s (l+Z.of_nat n1)%Z)).
 { destruct HS as [a b d]. constructor; auto. intros l i. replace (l+1+Z.of_nat n1)%Z with (l+Z.of_nat n1+1)%Z by lia. rewrite <- (d (l+Z.of_nat n1)%Z i). rewrite demi. unfold avl. cbn [rvl mvl lN]. now rewrite rN_rN. }
 destruct (chaine_unique Z (fun l => l+1)%Z (fun l => l-1)%Z npz tm (fun l => lk (at2 l)) (fun l => lg (at2 l)) (fun l => lN (at2 l)) (fun l => lT (at2 l)) HMM _ _ _ _ H' HS) as [a b]. auto. Qed.
Definition Kg (l:Z) := lk (at2 l). Definition Wg (l:Z) := lg (at2 l) (z l). Definition Tg (l:Z) := lT (at2 l) (s l).
Lemma HVg l : vol tm (Kg l) (Wg l) (Wg (l+1)%Z) (Tg l).
Proof. exact (solch_vol Z (fun l => l+1)%Z tm (fun l => lk (at2 l)) (fun l => lg (at2 l)) (fun l => lN (at2 l)) (fun l => lT (at2 l)) HMM z s l HS). Qed.
Lemma Kg' l : Kg (l+Z.of_nat n1)%Z = rk (Kg l). Proof. unfold Kg. now rewrite demi. Qed.
Lemma Wg' l : Wg (l+Z.of_nat n1)%Z = RR (EE (Wg l)). Proof. unfold Wg. rewrite demi,(proj1 demi_sol). unfold avl. cbn [rvl mvl lg ld]. unfold rC,mC. now rewrite sw_sw. Qed.
Lemma Tg' l : Tg (l+Z.of_nat n1)%Z = Tg l. Proof. unfold Tg. rewrite demi,(proj2 demi_sol). reflexivity. Qed.
Notation ks := (map lk L).
Lemma kf_g i : (i<n1)%nat -> kf Kg i = nth i ks 0%nat.
Proof. intro H. unfold kf,Kg,at_. rewrite rg_nat by (try exact LL0; unfold n; rewrite len2; lia). unfold LL. rewrite app_nth1 by exact H. rewrite (nth_indep ks 0%nat (lk dd)) by (rewrite map_length; exact H). now rewrite map_nth. Qed.
Lemma deb_g i : (i<=n1)%nat -> deb6 (kf Kg) i = firstn i ks.
Proof. induction i as [|i IH]; intro H. reflexivity. cbn [deb6]. rewrite IH by lia. rewrite kf_g by lia. assert (Lk: (i<length ks)%nat) by (rewrite map_length; exact H). clear IH H. revert Lk. generalize ks as l. clear. induction i as [|i IH]; intros l H; destruct l as [|x l]; simpl in H; try lia. reflexivity. cbn [firstn nth app]. f_equal. apply IH. lia. Qed.
Lemma ktg l : lt2 (Kg l). Proof. apply (HVg l). Qed.
Lemma tous_g : tous2 ks. Proof. intros k Hk. destruct (In_nth _ _ 0%nat Hk) as [i [Hi E]]. rewrite map_length in Hi. rewrite <- E,<- kf_g by exact Hi. apply ktg. Qed.
Lemma tous_gf i : tous2 (firstn i ks). Proof. intros k Hk. apply tous_g. revert Hk. generalize ks as l. clear. induction i as [|i IH]; intros l H; destruct l as [|x l]; simpl in *; try contradiction. destruct H; auto. Qed.
Lemma Lam_g i : (i<=n1)%nat -> Lam Kg (Z.of_nat i) = fs (1,2,3)%nat (firstn i ks). Proof. intro H. rewrite Lam_n,deb_g by auto. apply im3_fs,tous_gf. Qed.
Lemma ks_all : firstn n1 ks = ks. Proof. replace n1 with (length ks) by (rewrite map_length; reflexivity). apply firstn_all. Qed.
(* le corps qui prend la place du corps i *)
Definition Sgl : et3 := ech (fs (1,2,3)%nat ks).
Lemma map3_id' p : map3 (sg3 (ech p)) (2,1,3)%nat = p. Proof. destruct p as [[a b] c0]. reflexivity. Qed.
Lemma Lam_tourg l : Lam Kg (l+Z.of_nat n1)%Z = map3 (sg3 Sgl) (ech (Lam Kg l)).
Proof. revert l. apply Zind2. rewrite Z.add_0_l,Lam_0,Lam_g,ks_all by lia. unfold Sgl. cbn [ech]. symmetry. apply map3_id'.
 intro l. replace (l+1+Z.of_nat n1)%Z with (l+Z.of_nat n1+1)%Z by lia. rewrite !(Lam_S tm Kg Wg Tg HVg),Kg',<- pas6_rk,<- map3_pas6. split. now intros ->. apply pas6_inj',lt2_rk,ktg. Qed.
Notation v := (lets (1,2,3)%nat ks).
Lemma len_vg : length v = n1. Proof. rewrite lets_len,map_length. reflexivity. Qed.
Definition eg (l:Z) : nat := tiers3 (Lam Kg (l+1)%Z).
Lemma eg_v i : (i<n1)%nat -> eg (Z.of_nat i) = nth i v 0%nat.
Proof. intro Hi. unfold eg. replace (Z.of_nat i+1)%Z with (Z.of_nat (S i)) by lia. rewrite Lam_g by lia. rewrite lets_nth' by (rewrite map_length; exact Hi). reflexivity. Qed.
Lemma tiers3_ech p : tiers3 (ech p) = tiers3 p. Proof. destruct p as [[a b] c0]. reflexivity. Qed.
Lemma eg_tour l : eg (l+Z.of_nat n1)%Z = sg3 Sgl (eg l). Proof. unfold eg. replace (l+Z.of_nat n1+1)%Z with (l+1+Z.of_nat n1)%Z by lia. rewrite Lam_tourg,tiers3_map3,tiers3_ech. reflexivity. Qed.
Theorem Q_glisse : exists c0 s0, c0^2+s0^2 = 1 /\ forall t, Q Wg Tg (t+Per Tg n1) = rot c0 s0 (act ks (gl (Q Wg Tg t))).
Proof. pose proof (Q_ok tm Kg Wg Tg t0m HVg) as OK. destruct (proj1 (proj2 (proj2 (proj2 OK))) n1) as [c0 [s0 [cs E]]]. exists c0,s0. split; auto. replace (tt6 (Tf Tg) n1) with (Per Tg n1) in E by apply tz_pos. rewrite Pm_act,deb_g,ks_all in E by lia.
 unfold wf in E. pose proof (Wg' 0%Z) as w0. rewrite Z.add_0_l in w0. rewrite w0,S6_gl,<- (proj1 (proj2 OK)) in E by apply (HVg 0%Z). intro t. set (Pe := Per Tg n1) in *. set (B := Rabs t+1).
 pose proof (sol_dec 1 (Q Wg Tg) (Pe-B) (Pe+B) (-Pe) (proj1 OK _ _)) as S1. replace (Pe-B+-Pe) with (-B) in S1 by ring. replace (Pe+B+-Pe) with B in S1 by ring.
 pose proof (sol_rot 1 c0 s0 _ (-B) B cs (act_sol' ks _ _ _ (sol_gl _ _ _ (proj1 OK (-B) B)))) as S2. pose proof (unicite _ _ (-B) B 0 S1 S2 ltac:(unfold B; pose proof (Rabs_pos t); lra)) as U. cbv beta in U. replace (t+Pe) with (t- -Pe) by ring. apply U.
 replace (0- -Pe) with Pe by ring. exact E. unfold B; pose proof (Rle_abs t); pose proof (Rle_abs (-t)); rewrite Rabs_Ropp in *; lra. Qed.
(* un temps P plus tard, le corps s i est a la place du corps i dans un miroir pose sur l'axe horizontal *)
Definition glisse (q:mouvement) (P:R) (s:nat->nat) := forall t i, lt2 i -> px q (s i) (t+P) = px q i t /\ py q (s i) (t+P) = -py q i t.
Lemma e12_lt2 i : lt2 i -> lt2 (e12 i). Proof. unfold lt2. intros [->|[->| ->]]; cbn; auto. Qed.
Lemma ene_rot c0 s0 y : c0^2+s0^2 = 1 -> ene (rot c0 s0 y) = ene y.
Proof. intro E. transitivity ((c0^2+s0^2)*((y A3 CU*y A3 CU+y A3 CV*y A3 CV+(y A2 CU*y A2 CU+y A2 CV*y A2 CV)+(y A1 CU*y A1 CU+y A1 CV*y A1 CV))/6)-(y A3 CG+y A2 CG+y A1 CG)). unfold ene,rot. field. rewrite E. unfold ene. ring. Qed.
Lemma mom_rot c0 s0 y : c0^2+s0^2 = 1 -> mom (rot c0 s0 y) = mom y.
Proof. intro E. transitivity ((c0^2+s0^2)*mom y). unfold mom,rot. ring. rewrite E. ring. Qed.
Theorem fini_glisse : exists (q:mouvement) (P:R) (tau:Z->R) (e:Z->nat), mouvj 0 q /\ 0<P /\ glisse q P (sg3 Sgl) /\
 (forall l, tau l+tm<=tau (l+1)%Z) /\ (forall l, tau (l+Z.of_nat n1)%Z = tau l+P) /\ (forall l, type (e l) q (tau l)) /\ (forall t k, type k q t -> exists l, tau l = t /\ e l = k) /\ (forall l t t', tau (l-1)%Z<t<tau l -> tau l<t'<tau (l+1)%Z -> sens q t*sens q t'<0) /\
 (forall l, e (l+Z.of_nat n1)%Z = sg3 Sgl (e l)) /\ (forall i, (i<n1)%nat -> e (Z.of_nat i) = nth i v 0%nat).
Proof. destruct Q_glisse as [co [si [cs QP]]]. assert (cs2: (-co)^2+(-si)^2 = 1) by (rewrite <- cs; ring). destruct (Boucle10.angle (-co) (-si) cs2) as [a [Ca Sa]]. set (P := Per Tg n1) in *. pose proof (Q_ok tm Kg Wg Tg t0m HVg) as OK.
 set (b := a/2). set (x := cos b). set (y := sin b). assert (xy: x^2+(-y)^2 = 1) by (unfold x,y; pose proof (sin2_cos2 b) as h; unfold Rsqr in h; rewrite <- h; ring).
 assert (Ca': co = -(x*x-y*y)) by (replace (x*x-y*y) with (cos a) by (unfold x,y; replace a with (2*b) at 1 by (unfold b; field); rewrite cos_2a; ring); lra).
 assert (Sa': si = -(2*y*x)) by (replace (2*y*x) with (sin a) by (unfold x,y; replace a with (2*b) at 1 by (unfold b; field); rewrite sin_2a; ring); lra). clear Ca Sa cs2.
 set (Qr := fun t => rot x (-y) (Q Wg Tg t)). assert (Br: forall t, bon (Q Wg Tg t)) by exact (bonQ tm Kg Wg Tg t0m HVg). assert (Br': forall t, bon (Qr t)) by (intro t; now apply bon_rot).
 assert (TT': forall k t, type k (mv 1 Qr) t <-> type k (mv 1 (Q Wg Tg)) t). { intros k t. rewrite !type_typ by (auto; lra). unfold Qr. now apply typ_rot. }
 exists (mv 1 Qr),P,(fun l => tz Tg (l+1)%Z),eg. split.
 { apply globale_mvj. intros A B. apply (sol_rot 1 x (-y) (Q Wg Tg) A B xy). apply OK. unfold Qr. rewrite mom_rot by exact xy. rewrite (proj1 (proj2 OK)). apply mom_S6. unfold Qr. rewrite ene_rot by exact xy. rewrite (proj1 (proj2 OK)). apply ene_S6; apply (HVg 0%Z). }
 split. exact (Per0 tm Kg Wg Tg t0m HVg n1 n10).
 split. { intros t i Hi. assert (E: sg3 Sgl i = im ks (e12 i)). { unfold Sgl. rewrite <- im3_fs by exact tous_g. destruct Hi as [->|[->| ->]]; reflexivity. } rewrite E.
   destruct (act_pos ks (gl (Q Wg Tg t)) (e12 i) tous_g (gl_bon _ (Br t)) (e12_lt2 i Hi)) as [p1 p2]. destruct (gl_pos _ i Hi (Br t)) as [g1 g2]. rewrite g1 in p1. rewrite g2 in p2.
   rewrite !(px_mv _ _ (t+P)),!(px_mv _ _ t),!(py_mv _ _ (t+P)),!(py_mv _ _ t). unfold Qr. rewrite QP. repeat (rewrite px_rot || rewrite py_rot). rewrite p1,p2. set (X := pX (Q Wg Tg t) i). set (Y := pY (Q Wg Tg t) i). rewrite Ca',Sa'.
   split. transitivity ((x^2+(-y)^2)*(x*X- -y*Y)). ring. rewrite xy. ring. transitivity ((x^2+(-y)^2)*(-(-y*X+x*Y))). ring. rewrite xy. ring. }
 split. intro l. exact (tzi tm Kg Wg Tg HVg (l+1)%Z). split. intro l. replace (l+Z.of_nat n1+1)%Z with (l+1+Z.of_nat n1)%Z by lia. exact (tz_per Tg n1 n10 Tg' (l+1)%Z).
 split. intro l. apply TT'. exact (Q_type tm Kg Wg Tg t0m HVg (l+1)%Z).
 split. intros t k Hk. apply TT' in Hk. destruct (Q_tous tm Kg Wg Tg t0m HVg t k Hk) as [l [E1 E2]]. exists (l-1)%Z. unfold eg. replace (l-1+1)%Z with l by lia. split; auto.
 split. intros l t t' h h'. rewrite !sens_aire. unfold Qr. rewrite !aire_rot by exact xy. rewrite <- !sens_aire. apply (Q_sens tm Kg Wg Tg t0m HVg (l+1)%Z). replace (l+1-1)%Z with (l-1+1)%Z by lia. exact h. exact h'.
 split. exact eg_tour. exact eg_v. Qed.
End G.
