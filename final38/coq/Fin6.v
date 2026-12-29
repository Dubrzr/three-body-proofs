(* « Premiere entree, premiere sortie » : apres les lettres a, b, c, b (trois lettres differentes), la suivante est toujours a. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool Arith. From Coquelicot Require Import Coquelicot.
Require Import Gen1 Gen2 Gen5 Prog Champ Flot Zeros Bloc1 Bloc4 Bloc5 Bloc7 Evt Pas Case Lien1 Lien2 Lien3 Lien4 Lien5 Lien6 Mot Trois Regles Blocg Concl6 Casg Sortes Dom6. Require Ham. Import ListNotations. Open Scope R_scope.
Definition nl_ (N:nat->nat) (i:nat) := N (pred i).
Lemma compte_min g a b k l : zer g a b k -> NoDup l -> (forall u, In u l -> a<u<=b /\ g u = 0) -> (length l<=k)%nat.
Proof. intros [z [<- [_ H]]] N K. apply NoDup_incl_length; auto. intros u Hu. apply H. now apply K. Qed.
Section F.
Variables (m:mouvement)(A B t1 t2 t3 t4 t5:R)(i j k x5:nat). Hypotheses (A0:A<0)(N:newton m A B)(Ar:arret m 0)(NA:~aligne m 0).
Hypotheses (h1:0<t1)(h2:t1<t2)(h3:t2<t3)(h4:t3<t4)(h5:t4<t5)(h6:t5<B).
Hypothesis Tous : forall t, 0<t<=t5 -> aligne m t -> t = t1 \/ t = t2 \/ t = t3 \/ t = t4 \/ t = t5.
Hypotheses (Ci:corps i)(Cj:corps j)(Ck:corps k)(C5:corps x5)(Dij:i<>j)(Djk:j<>k)(Dik:i<>k)(m1:milieu m i t1)(m2:milieu m j t2)(m3:milieu m k t3)(m4:milieu m j t4)(m5:milieu m x5 t5).
Lemma B0 : 0<B. Proof. lra. Qed.
Hypothesis Mauvais : x5 = j \/ x5 = k.
Section G.
Variables (f:R->vec)(Af Bf:R). Hypothesis D : depuis (y0 m) f Af Bf.
Notation so := (Sol m f Af Bf D).
(* a l'instant tau = u, si l'horloge n'a pas depasse t5 *)
Lemma sv u : 0<=u<Bf -> th f u<=t5 -> 0<lam (f u) /\ forall q, (q<3)%nat -> (f u (2*q)%nat = 0 <-> milieu m (S q) (th f u)).
Proof. intros Hu Ht. destruct (depart_ m A B N A0 B0 Ar NA f Af Bf D) as [ep [ps0 [Ep E0]]]. pose proof (suivi m A B N A0 B0 Ar NA f Af Bf D ep ps0 Ep E0 t5 ltac:(lra) u Hu Ht u ltac:(lra)) as [P E]. destruct P as [P1 [P2 P3]]. split.
 - assert (Q: forall x, 0<=R1 x /\ 0<=R2 x /\ 0<=R3 x). { intro x. unfold R1,R2,R3. pose proof (Rle_0_sqr (x 0%nat)). pose proof (Rle_0_sqr (x 2%nat)). pose proof (Rle_0_sqr (x 4%nat)). unfold Rsqr in *. lra. } destruct (Q (f u)) as [Q1 [Q2 Q3]]. unfold lam. assert (0<R1 (f u)) by lra. assert (0<R2 (f u)) by lra. assert (0<R3 (f u)) by lra. repeat apply Rmult_lt_0_compat; lra.
 - intros q Hq. apply (lettre m f ep ps0 u (th f u) q Ep); auto. split; auto. unfold Sf. pose proof (Ss_pos (f u) P1). replace (ep*sqrt (Ss (f u))*(ep*sqrt (Ss (f u)))) with (ep*ep*(sqrt (Ss (f u))*sqrt (Ss (f u)))) by ring. rewrite Ep,sqrt_sqrt by lra. ring. Qed.
Lemma cth' u : 0<=u<Bf -> continuous (th f) u. Proof. intro Hu. apply (cth m f Af Bf D). pose proof (Jf m f Af Bf D). lra. Qed.
Lemma th_lt u v : 0<=u -> u<v -> v<Bf -> th f v<=t5 -> th f u<th f v.
Proof. intros H0 H Hv Ht. assert (H1: -th f v< -th f u); [|lra]. apply (decr (fun t => -th f t) (fun t => -lam (f t)) u v); try lra. intros t Hr. apply dopp. apply (dth m f Af Bf D). pose proof (Jf m f Af Bf D). lra. intros t Hr. destruct (sv t ltac:(lra)) as [L _]. pose proof (th_mono m f Af Bf D t v ltac:(lra) ltac:(lra)). lra. lra. Qed.
Lemma ant T t : 0<=T<Bf -> 0<=t<=th f T -> exists u, 0<=u<=T /\ th f u = t.
Proof. intros HT Ht. apply (tvi (th f) 0 T t); try lra. intros u Hu. apply cth'. lra. rewrite th0. exact Ht. Qed.
(* un zero de la lettre x se lit a chaque alignement deja passe *)
Lemma zero T t x : 0<=T<Bf -> th f T<=t5 -> 0<t<=th f T -> corps x -> milieu m x t -> exists u, 0<u<=T /\ th f u = t /\ f u (2*pred x)%nat = 0.
Proof. intros HT H5 Ht Cx Mx. destruct (ant T t HT ltac:(lra)) as [u [Hu Eu]]. assert (u<>0) by (intros ->; rewrite th0 in Eu; lra). exists u. split. lra. split; auto. apply (sv u ltac:(lra)). pose proof (th_mono m f Af Bf D u T ltac:(lra) ltac:(lra)). lra. destruct Cx as [-> |[-> | ->]]; cbn [pred]; lia. rewrite Eu. replace (S (pred x)) with x by (destruct Cx as [-> |[-> | ->]]; reflexivity). exact Mx. Qed.
Lemma cpt T N' x : cnt f T nn0 N' -> corps x -> exists z, zer (fun t => f t (2*pred x)%nat) 0 T z /\ nl_ N' x = z.
Proof. intros C Cx. destruct (C (pred x)) as [z [Z E]]. destruct Cx as [-> |[-> | ->]]; cbn [pred]; lia. exists z. split; auto. Qed.
(* cas ou l'horloge atteint t5 *)
Lemma atteint T N' T' : cnt f T nn0 N' -> 0<=T'<=T -> T<Bf -> th f T' = t5 -> (1<=nl_ N' i /\ 2<=nl_ N' j /\ 1<=nl_ N' k /\ (3<=nl_ N' j \/ 2<=nl_ N' k))%nat.
Proof. intros C HT HB E5. assert (Z: forall t x, 0<t<=t5 -> corps x -> milieu m x t -> exists u, 0<u<=T /\ th f u = t /\ f u (2*pred x)%nat = 0). { intros t x Ht Cx Mx. destruct (zero T' t x ltac:(lra) ltac:(lra) ltac:(lra) Cx Mx) as [u [Hu R]]. exists u. split. lra. exact R. }
 destruct (Z t1 i ltac:(lra) Ci m1) as [u1 [U1 [E1 Z1]]]. destruct (Z t2 j ltac:(lra) Cj m2) as [u2 [U2 [E2 Z2]]]. destruct (Z t3 k ltac:(lra) Ck m3) as [u3 [U3 [E3 Z3]]]. destruct (Z t4 j ltac:(lra) Cj m4) as [u4 [U4 [E4 Z4]]]. destruct (Z t5 x5 ltac:(lra) C5 m5) as [u5 [U5 [E6 Z5]]].
 assert (n24: u2<>u4) by (intros ->; lra). assert (n25: u2<>u5) by (intros ->; lra). assert (n45: u4<>u5) by (intros ->; lra). assert (n35: u3<>u5) by (intros ->; lra).
 destruct (cpt T N' i C Ci) as [zi [Zi ->]]. destruct (cpt T N' j C Cj) as [zj [Zj ->]]. destruct (cpt T N' k C Ck) as [zk [Zk ->]]. split; [|split; [|split]].
 - apply (compte_min _ _ _ _ [u1] Zi). repeat constructor; cbn [In]; intuition. intros u [<-|[]]; auto.
 - apply (compte_min _ _ _ _ [u2;u4] Zj). repeat constructor; cbn [In]; intuition. intros u [<-|[<-|[]]]; auto.
 - apply (compte_min _ _ _ _ [u3] Zk). repeat constructor; cbn [In]; intuition. intros u [<-|[]]; auto.
 - destruct Mauvais as [Mi|Mj]; [left|right]. subst x5. apply (compte_min _ _ _ _ [u2;u4;u5] Zj). repeat constructor; cbn [In]; intuition. intros u [<-|[<-|[<-|[]]]]; auto. subst x5. apply (compte_min _ _ _ _ [u3;u5] Zk). repeat constructor; cbn [In]; intuition. intros u [<-|[<-|[]]]; auto. Qed.
(* cas ou l'horloge n'atteint pas t5 *)
Lemma lus T u x : 0<=T<Bf -> th f T<t5 -> 0<u<=T -> corps x -> f u (2*pred x)%nat = 0 -> (x = i /\ th f u = t1) \/ (x = j /\ (th f u = t2 \/ th f u = t4)) \/ (x = k /\ th f u = t3).
Proof. intros HT H5 Hu Cx Z. pose proof (th_mono m f Af Bf D u T ltac:(lra) ltac:(lra)) as M. pose proof (th_lt 0 u ltac:(lra) ltac:(lra) ltac:(lra) ltac:(lra)) as P. rewrite th0 in P. assert (Mx: milieu m x (th f u)). { destruct (sv u ltac:(lra) ltac:(lra)) as [_ L]. replace x with (S (pred x)) by (destruct Cx as [-> |[-> | ->]]; reflexivity). apply L; auto. destruct Cx as [-> |[-> | ->]]; cbn [pred]; lia. }
 destruct (Tous (th f u) ltac:(lra) (proj1 Mx)) as [E|[E|[E|[E|E]]]]; try lra; rewrite E in Mx.
 - left. split. apply (milieu_u m x i t1); auto. auto. - right. left. split. apply (milieu_u m x j t2); auto. auto. - right. right. split; auto. apply (milieu_u m x k t3); auto. - right. left. split. apply (milieu_u m x j t4); auto. auto. Qed.
Lemma un_seul T l t : 0<=T<Bf -> th f T<t5 -> NoDup l -> (forall u, In u l -> 0<u<=T /\ th f u = t) -> (length l<=1)%nat.
Proof. intros HT H5 Nl G. destruct l as [|a [|b l]]; cbn [length]; try lia. exfalso. inversion Nl as [|? ? Na _]; subst. destruct (G a ltac:(cbn;auto)) as [Ga Ea]. destruct (G b ltac:(cbn;auto)) as [Gb Eb].
 destruct (Rtotal_order a b) as [L|[L|L]]. pose proof (th_mono m f Af Bf D b T ltac:(lra) ltac:(lra)). pose proof (th_lt a b ltac:(lra) L ltac:(lra) ltac:(lra)). lra. apply Na. rewrite L. cbn; auto. pose proof (th_mono m f Af Bf D a T ltac:(lra) ltac:(lra)). pose proof (th_lt b a ltac:(lra) L ltac:(lra) ltac:(lra)). lra. Qed.
Lemma vu T N' t x : cnt f T nn0 N' -> 0<=T<Bf -> th f T<t5 -> 0<t<=th f T -> corps x -> milieu m x t -> (1<=nl_ N' x)%nat.
Proof. intros C HT H5 Ht Cx Mx. destruct (zero T t x HT ltac:(lra) Ht Cx Mx) as [u [U [E Z]]]. destruct (cpt T N' x C Cx) as [z [Zx ->]]. apply (compte_min _ _ _ _ [u] Zx). repeat constructor; cbn [In]; intuition. intros v [<-|[]]; auto. Qed.
Lemma avant T N' : cnt f T nn0 N' -> 0<=T<Bf -> th f T<t5 -> (nl_ N' i<=1 /\ (1<=nl_ N' j -> 1<=nl_ N' i) /\ (1<=nl_ N' k -> 1<=nl_ N' j) /\ (2<=nl_ N' j -> 1<=nl_ N' k))%nat.
Proof. intros C HT H5. split; [|split; [|split]].
 - destruct (cpt T N' i C Ci) as [z [[l [<- [Nl Hl]]] ->]]. apply (un_seul T l t1 HT H5 Nl). intros u Hu. destruct (proj1 (Hl u) Hu) as [Hu' Z]. split; auto. destruct (lus T u i HT H5 Hu' Ci Z) as [[_ E]|[[E _]|[E _]]]; auto; [now elim Dij|now elim Dik].
 - intro Hj. destruct (cpt T N' j C Cj) as [z [[l [Ll [_ Hl]]] Ej]]. destruct l as [|u l]. cbn in Ll. lia. destruct (proj1 (Hl u) (or_introl eq_refl)) as [Hu Z]. pose proof (th_mono m f Af Bf D u T ltac:(lra) ltac:(lra)) as M.
   destruct (lus T u j HT H5 Hu Cj Z) as [[E _]|[[_ E]|[E _]]]; [now elim Dij; auto| |now elim Djk]. apply (vu T N' t1 i C HT H5); auto. destruct E; lra.
 - intro Hk. destruct (cpt T N' k C Ck) as [z [[l [Ll [_ Hl]]] Ek]]. destruct l as [|u l]. cbn in Ll. lia. destruct (proj1 (Hl u) (or_introl eq_refl)) as [Hu Z]. pose proof (th_mono m f Af Bf D u T ltac:(lra) ltac:(lra)) as M.
   destruct (lus T u k HT H5 Hu Ck Z) as [[E _]|[[E _]|[_ E]]]; [now elim Dik; auto|now elim Djk; auto|]. apply (vu T N' t2 j C HT H5); auto. lra.
 - intro Hj. destruct (Rle_dec t3 (th f T)) as [H3|H3]. apply (vu T N' t3 k C HT H5); auto. lra. exfalso. destruct (cpt T N' j C Cj) as [z [[l [Ll [Nl Hl]]] Ej]]. enough (length l<=1)%nat by lia. apply (un_seul T l t2 HT H5 Nl). intros u Hu. destruct (proj1 (Hl u) Hu) as [Hu' Z]. split; auto. pose proof (th_mono m f Af Bf D u T ltac:(lra) ltac:(lra)) as M.
   destruct (lus T u j HT H5 Hu' Cj Z) as [[E _]|[[_ [E|E]]|[E _]]]; [now elim Dij; auto|exact E|lra|now elim Djk]. Qed.
End G.
(* les comptes possibles, a un instant quelconque du calcul *)
Definition Cpt (N':nat->nat) := ((nl_ N' i<=1 /\ (1<=nl_ N' j -> 1<=nl_ N' i) /\ (1<=nl_ N' k -> 1<=nl_ N' j) /\ (2<=nl_ N' j -> 1<=nl_ N' k)) \/ (1<=nl_ N' i /\ 2<=nl_ N' j /\ 1<=nl_ N' k /\ (3<=nl_ N' j \/ 2<=nl_ N' k)))%nat.
Lemma ev_cpt dec : Ev dec (y0 m) nn0 -> exists N', dec (N' 0%nat) (N' 1%nat) (N' 2%nat) = true /\ Cpt N'.
Proof. intros [f [Af [Bf [T [N' [D [HT [C R]]]]]]]]. exists N'. split; auto. destruct (Rlt_dec (th f T) t5) as [L|L]; [left; exact (avant f Af Bf D T N' C HT L)|right]. destruct (ant f Af Bf D T t5 HT ltac:(lra)) as [T' [HT' E5]]. exact (atteint f Af Bf D T N' T' C HT' (proj2 HT) E5). Qed.
Ltac cb R := unfold A1,A2,B1,B2,C0 in R; rewrite ?andb_true_iff,?Nat.eqb_eq,?Nat.leb_le in R.
Lemma cas_ev : (exists r, (r<3)%nat /\ ((Ev (A1 r) (y0 m) nn0 /\ Ev (A2 r) (y0 m) nn0) \/ (Ev (B1 r) (y0 m) nn0 /\ Ev (B2 r) (y0 m) nn0) \/ Ev (C0 r) (y0 m) nn0)) -> False.
Proof. intros [r [Hr H]]. pose proof Ci as Ci'. pose proof Cj as Cj'. pose proof Ck as Ck'. unfold corps in Ci',Cj',Ck'.
 destruct H as [[H1 H2]|[[H1 H2]|H]].
 - apply ev_cpt in H1, H2. destruct H1 as [N1 [R1 K1]]. destruct H2 as [N2 [R2 K2]]. unfold Cpt,nl_ in K1,K2. destruct Ci' as [E1|[E1|E1]]; destruct Cj' as [E2|[E2|E2]]; try congruence; destruct Ck' as [E3|[E3|E3]]; try congruence; rewrite E1,E2,E3 in K1,K2; cbn [pred] in K1,K2; destruct r as [|[|[|r]]]; try lia; cb R1; cb R2; lia.
 - apply ev_cpt in H1, H2. destruct H1 as [N1 [R1 K1]]. destruct H2 as [N2 [R2 K2]]. unfold Cpt,nl_ in K1,K2. destruct Ci' as [E1|[E1|E1]]; destruct Cj' as [E2|[E2|E2]]; try congruence; destruct Ck' as [E3|[E3|E3]]; try congruence; rewrite E1,E2,E3 in K1,K2; cbn [pred] in K1,K2; destruct r as [|[|[|r]]]; try lia; cb R1; cb R2; lia.
 - apply ev_cpt in H. destruct H as [N1 [R1 K1]]. unfold Cpt,nl_ in K1. destruct Ci' as [E1|[E1|E1]]; destruct Cj' as [E2|[E2|E2]]; try congruence; destruct Ck' as [E3|[E3|E3]]; try congruence; rewrite E1,E2,E3 in K1; cbn [pred] in K1; destruct r as [|[|[|r]]]; try lia; cb R1; lia. Qed.
Lemma cas_inf : Inf_ (y0 m) nn0 -> False.
Proof. intro I. (* le mouvement resterait trop longtemps sans alignement *)
   assert (Cg: forall t, 0<=t<=t5 -> continuous (fun t => /(8*ecart m 2 3 t*ecart m 1 3 t*ecart m 1 2 t)) t).
   { intros t Ht. assert (Ht': A<t<B) by lra. pose proof (ecp m A B N t 2 3 Ht' c2 c3 ltac:(lia)) as P1. pose proof (ecp m A B N t 1 3 Ht' c1 c3 ltac:(lia)) as P2. pose proof (ecp m A B N t 1 2 Ht' c1 c2 ltac:(lia)) as P3.
     pose proof (dec m A B N t 2 3 Ht' c2 c3 ltac:(lia)) as D1. pose proof (dec m A B N t 1 3 Ht' c1 c3 ltac:(lia)) as D2. pose proof (dec m A B N t 1 2 Ht' c1 c2 ltac:(lia)) as D3. eapply cont_der. apply (dinv (fun t => 8*ecart m 2 3 t*ecart m 1 3 t*ecart m 1 2 t)). der. assert (0<8*ecart m 2 3 t*ecart m 1 3 t*ecart m 1 2 t) by (repeat apply Rmult_lt_0_compat; lra). lra. }
   destruct (majf _ 0 t5 ltac:(lra) Cg) as [M [M0 HM]]. set (T0 := t5*(M+1)+1). assert (HT0: 0<T0) by (unfold T0; nra). destruct (I T0 HT0) as [f [Af [Bf [N' [D [HB [C R]]]]]]].
   assert (Hth: t5<th f T0). { destruct (Rlt_dec t5 (th f T0)) as [|L]; auto. exfalso. assert (L': th f T0<=t5) by lra. destruct (depart_ m A B N A0 B0 Ar NA f Af Bf D) as [ep [ps0 [Ep E0]]].
     pose proof (suivi m A B N A0 B0 Ar NA f Af Bf D ep ps0 Ep E0 t5 ltac:(lra) T0 ltac:(lra) L') as Sv. assert (Lo: forall u, 0<=u<=T0 -> /(M+1)<=lam (f u)).
     { intros u Hu. destruct (Sv u Hu) as [[P1 [P2 P3]] E]. pose proof (th_mono m f Af Bf D u T0 ltac:(lra) ltac:(lra)) as M1. pose proof (th_mono m f Af Bf D 0 u ltac:(lra) ltac:(lra)) as M2. rewrite th0 in M2. assert (Hu': A<th f u<B) by lra.
       pose proof (ecp m A B N (th f u) 2 3 Hu' c2 c3 ltac:(lia)) as Q1. pose proof (ecp m A B N (th f u) 1 3 Hu' c1 c3 ltac:(lia)) as Q2. pose proof (ecp m A B N (th f u) 1 2 Hu' c1 c2 ltac:(lia)) as Q3. pose proof (E 8%nat ltac:(lia)) as e1. pose proof (E 9%nat ltac:(lia)) as e2. pose proof (E 10%nat ltac:(lia)) as e3. cbn [Zh Yn] in e1,e2,e3.
       assert (Iv: forall a b, /a = /b -> a = b) by (intros a b H; rewrite <- (Rinv_inv a),<- (Rinv_inv b); now rewrite H). apply Iv in e1,e2,e3. unfold lam. rewrite e1,e2,e3. pose proof (HM (th f u) ltac:(lra)) as K. cbv beta in K. assert (P: 0<8*ecart m 2 3 (th f u)*ecart m 1 3 (th f u)*ecart m 1 2 (th f u)) by (repeat apply Rmult_lt_0_compat; lra). set (w := 8*ecart m 2 3 (th f u)*ecart m 1 3 (th f u)*ecart m 1 2 (th f u)) in *. rewrite Rabs_right in K by (apply Rle_ge,Rlt_le,Rinv_0_lt_compat; exact P).
       rewrite <- (Rinv_inv w). apply Rinv_le_contravar. now apply Rinv_0_lt_compat. lra. }
     pose proof (mono_neg (fun t => /(M+1)*t-th f t) (fun t => /(M+1)*1-lam (f t)) 0 T0 ltac:(lra)) as Q. cbv beta in Q. rewrite th0 in Q. assert (Q2: /(M+1)*T0-th f T0<=/(M+1)*0-0). { apply Q. intros t Ht. apply dsub. apply dsca. apply (is_derive_id t). apply (dth m f Af Bf D). pose proof (Jf m f Af Bf D). lra. intros t Ht. pose proof (Lo t Ht). lra. }
     assert (Q3: /(M+1)*T0 = t5+/(M+1)) by (unfold T0; field; lra). assert (0</(M+1)) by (apply Rinv_0_lt_compat; lra). lra. }
   destruct (ant f Af Bf D T0 t5 ltac:(lra) ltac:(lra)) as [T' [HT' E5]]. destruct (atteint f Af Bf D T0 N' T' C HT' HB E5) as [K1 [K2 [K3 K4]]]. unfold nl_ in *. unfold corps in *. destruct Ci as [E1|[E1|E1]]; destruct Cj as [E2|[E2|E2]]; try congruence; destruct Ck as [E3|[E3|E3]]; try congruence; rewrite E1,E2,E3 in *; cbn [pred] in *; lia. Qed.
Theorem absurde : NCn (y0 m) nn0 -> False. Proof. intros [H|H]; [exact (cas_inf H)|exact (cas_ev H)]. Qed.
End F.
(* LA REGLE, sachant que la carte des departs (V,T) est couverte *)
Theorem regle (Dm:DOM6) m A B t1 t2 t3 t4 t5 a b c x : newton m A B -> A<0 -> arret m 0 -> ~aligne m 0 -> 0<t1 -> t1<t2 -> t2<t3 -> t3<t4 -> t4<t5 -> t5<B ->
 (forall t, 0<t<=t5 -> aligne m t -> t = t1 \/ t = t2 \/ t = t3 \/ t = t4 \/ t = t5) -> corps a -> corps b -> corps c -> corps x -> a<>b -> b<>c -> a<>c -> milieu m a t1 -> milieu m b t2 -> milieu m c t3 -> milieu m b t4 -> milieu m x t5 -> x = a.
Proof. intros HN A0 Ar NA h1 h2 h3 h4 h5 h6 To Ca Cb Cc Cx nab nbc nac M1 M2 M3 M4 M5. destruct (Nat.eq_dec x a) as [E|E]; auto. exfalso. assert (Mv: x = b \/ x = c) by (unfold corps in *; lia).
 apply (absurde m A B t1 t2 t3 t4 t5 a b c x); auto. exact (depart6 Dm m A B HN A0 ltac:(lra) NA). Qed.
