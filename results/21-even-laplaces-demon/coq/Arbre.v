(* L'arbre des departs : chaque suite finie d'absences donne un intervalle du chemin de depart ; deux suites differentes donnent des intervalles disjoints,
   et chaque intervalle contient un depart dont l'astre 3 s'echappe. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Classical. From Coquelicot Require Import Coquelicot.
Require Import Outils Topo1 Phy Loin Orb Depart Passage Fen Chemin Chemin2 Chemin3 Orbite Absence Suites Asym Cheminf. Import ListNotations. Open Scope R_scope.
(* l'instant du retour est unique *)
Lemma Rev_u r p a b : Box r p -> T1<a -> T1<b -> Rx (Dep r p) a -> Rx (Dep r p) b -> a = b.
Proof. intro B. assert (Q: forall a b, T1<a -> a<b -> Rx (Dep r p) a -> Rx (Dep r p) b -> False).
 { clear a b. intros a b La ab Ra Rb. set (x := Dep r p) in *. pose proof (Inv_Dep _ _ B) as I. fold x in I. destruct (sortie _ _ B) as [Z1 [W1 [H1 _]]]. fold x in Z1,W1,H1.
   destruct (retour _ _ _ _ _ _ (Dcz _ I) (Dcw _ I) (Iv_ _ I) T1 Z1 ltac:(lra) a Ra H1) as [c [_ [_ [Za [Wa _]]]]]. destruct (retour _ _ _ _ _ _ (Dcz _ I) (Dcw _ I) (Iv_ _ I) T1 Z1 ltac:(lra) b Rb H1) as [c' [_ [_ [Zb _]]]].
   pose proof (w_mon _ _ _ _ _ _ (Dcz _ I) (Dcw _ I) (Iv_ _ I) T1 Z1 b (proj1 Rb)) as Wm.
   destruct (MVT_cor2 (cz x) (fun t => 2*cr x t*cw x t) a b ab) as [e [Ee He]]. intros e _. apply is_derive_Reals. apply (Dcz _ I). pose proof (Wm a e ltac:(lra) ltac:(lra)) as We. destruct (Iv_ _ I e) as [_ [r0 _]].
   assert (0<2*cr x e*-cw x e*(b-a)) by (apply Rmult_lt_0_compat; [apply Rmult_lt_0_compat; lra|lra]). lra. }
 intros La Lb Ra Rb. destruct (Rtotal_order a b) as [L|[E|L]]; auto. exfalso. exact (Q a b La L Ra Rb). exfalso. exact (Q b a Lb L Rb Ra). Qed.
Lemma Exc_u n n' r p r1 p1 r2 p2 : Box r p -> Exc n r p r1 p1 -> Exc n' r p r2 p2 -> n = n' /\ r1 = r2 /\ p1 = p2.
Proof. intros B [a [La [Ta [Ra [_ [_ [-> ->]]]]]]] [b [Lb [Tb [Rb [_ [_ [-> ->]]]]]]]. pose proof (Rev_u r p a b B La Lb Ra Rb) as E. subst b. split; auto. pose proof PI_RGT_0 as PP.
 assert (Q: forall n n':nat, (n<n')%nat -> INR n'*(2*PI)-PI/6<=INR n*(2*PI)+PI/6 -> False). { clear -PP. intros n n' L H'. assert (INR n+1<=INR n') by (rewrite <- S_INR; now apply le_INR). assert ((INR n+1)*(2*PI)<=INR n'*(2*PI)) by (apply Rmult_le_compat_r; lra). lra. }
 destruct (Nat.lt_trichotomy n n') as [L|[E|L]]; auto; exfalso. apply (Q n n' L). lra. apply (Q n' n L). lra. Qed.
(* une suite finie d'absences, de (r,p) a (r',p') *)
Fixpoint Rch (l:list nat) (r p r' p':R) : Prop := match l with [] => r' = r /\ p' = p | n::l => exists r1 p1, Box r1 p1 /\ Exc n r p r1 p1 /\ Rch l r1 p1 r' p' end.
Lemma Rch_u l : forall r p r1 p1 r2 p2, Box r p -> Rch l r p r1 p1 -> Rch l r p r2 p2 -> r1 = r2 /\ p1 = p2.
Proof. induction l as [|n l IH]; intros r p r1 p1 r2 p2 B H1 H2. destruct H1 as [-> ->],H2 as [-> ->]. auto. destruct H1 as [a [b [B1 [E1 R1]]]],H2 as [a' [b' [B2 [E2 R2]]]]. destruct (Exc_u _ _ _ _ _ _ _ _ B E1 E2) as [_ [<- <-]]. exact (IH _ _ _ _ _ _ B1 R1 R2). Qed.
Lemma Rch_snoc l n : forall r p r1 p1 r2 p2, Rch l r p r1 p1 -> Box r2 p2 -> Exc n r1 p1 r2 p2 -> Rch (l++[n]) r p r2 p2.
Proof. induction l as [|m l IH]; intros r p r1 p1 r2 p2 H1 B2 E2; cbn [app Rch] in *. destruct H1 as [-> ->]. exists r2,p2. auto. destruct H1 as [a [b [B1 [E1 R1]]]]. exists a,b. split; auto. split; auto. exact (IH _ _ _ _ _ _ R1 B2 E2). Qed.
Lemma Rch_box l : forall r p r' p', Box r p -> Rch l r p r' p' -> Box r' p'.
Proof. induction l as [|n l IH]; intros r p r' p' B H'. now destruct H' as [-> ->]. destruct H' as [a [b [B1 [_ R1]]]]. exact (IH _ _ _ _ B1 R1). Qed.
(* apres ces absences, le mouvement est celui qui part de (r',p'), au signe pres *)
Lemma Rch_sh l : (forall n, In n l -> (4<=n)%nat) -> forall r p r' p', Box r p -> Rch l r p r' p' -> exists tau sg, 0<=tau /\ (sg = 1 \/ sg = -1) /\ forall E, zx r' p' E = sg*zx r p (E+tau) /\ wx r' p' E = sg*wx r p (E+tau).
Proof. induction l as [|n l IH]; intros H4 r p r' p' B H'. - destruct H' as [-> ->]. exists 0,1. split. lra. split. auto. intro E. rewrite Rplus_0_r. split; ring.
 - destruct H' as [a [b [B1 [E1 R1]]]]. destruct (IH ltac:(intros; apply H4; now right) _ _ _ _ B1 R1) as [t2 [s2 [L2 [S2 Q2]]]]. destruct (absence n r p a b (H4 n (or_introl eq_refl)) B B1 E1) as [t1 [L1 [_ [Zs [Ws _]]]]]. exists (t2+t1),(-s2). split. lra. split. destruct S2; [right|left]; lra.
   intro E. destruct (Q2 E) as [-> ->]. rewrite Zs,Ws. replace (E+(t2+t1)) with (E+t2+t1) by ring. split; ring. Qed.
Lemma FC_B2 (N:nat) l : (forall n, In n l -> (4<=n<=N)%nat) -> forall r p r' p', Box r p -> Rch l r p r' p' -> forall E, 0<=E<=INR (length l) -> Rabs (zx r p E)<=142+720*hi N.
Proof. assert (Hh: forall n, (n<=N)%nat -> 0<=hi n<=hi N). { intros n L. split. apply hi0. unfold hi. apply le_INR in L. pose proof PI_RGT_0. nra. } induction l as [|n l IH]; intros H4 r p r' p' B F E HE.
 - simpl in HE. replace E with 0 by lra. rewrite z00 by auto. pose proof (Hh N (le_n N)). lra.
 - destruct F as [a [b [B1 [E1 R1]]]]. cbn [length] in HE. rewrite S_INR in HE. destruct (H4 n (or_introl eq_refl)) as [H41 H42]. destruct (absence n r p a b H41 B B1 E1) as [tau [L1 [Lh [Zs [_ [Zm _]]]]]]. destruct (Rle_dec E tau). pose proof (Hh n H42). pose proof (Zm E ltac:(lra)). lra. replace E with ((E-tau)+tau) by ring. rewrite <- (Ropp_involutive (zx r p (E-tau+tau))),<- Zs,Rabs_Ropp. apply (IH ltac:(intros; apply H4; now right) a b r' p' B1 R1). lra. Qed.
(* les noeuds de l'arbre *)
Section Arbre.
Variables gr0 gp0 : R->R. Hypothesis C0 : Chem gr0 gp0.
Definition Noeud (l:list nat) (a b:R) := 0<=a /\ a<b /\ b<=1 /\ exists gr gp c0 c1, Chem gr gp /\ ((0<c1 /\ a = c0 /\ b = c1+c0) \/ (c1<0 /\ a = c1+c0 /\ b = c0)) /\ forall t, 0<=t<=1 -> Rch l (gr0 (c1*t+c0)) (gp0 (c1*t+c0)) (gr t) (gp t).
Lemma racine : Noeud [] 0 1.
Proof. split. lra. split. lra. split. lra. exists gr0,gp0,0,1. split; auto. split. left. lra. intros t _. replace (1*t+0) with t by ring. split; reflexivity. Qed.
Lemma cl_id t : 0<=t<=1 -> cl t = t. Proof. intro H'. unfold cl. rewrite (Rabs_right t),Rabs_left1 by lra. field. Qed.
Lemma enfant (N0:nat) (PC : forall n, (N0<=n)%nat -> forall gr gp, Chem gr gp -> exists t1 t2, 0<=t1 /\ t1<t2 /\ t2<=1 /\ exists gr' gp', Chem gr' gp' /\ forall t, Exc n (gr ((t1-t2)*cl t+t2)) (gp ((t1-t2)*cl t+t2)) (gr' t) (gp' t)) l a b n : (N0<=n)%nat -> Noeud l a b -> exists a' b', a<=a' /\ b'<=b /\ Noeud (l++[n]) a' b'.
Proof. intros Hn [a0 [ab [b1 [gr [gp [c0 [c1 [C [S R]]]]]]]]]. destruct (PC n Hn gr gp C) as [t1 [t2 [T0 [T12 [T21 [gr' [gp' [C' X]]]]]]]].
 assert (Rn: forall t, 0<=t<=1 -> Rch (l++[n]) (gr0 (c1*(t1-t2)*t+(c1*t2+c0))) (gp0 (c1*(t1-t2)*t+(c1*t2+c0))) (gr' t) (gp' t)). { intros t Ht. specialize (X t). rewrite cl_id in X by auto. replace (c1*(t1-t2)*t+(c1*t2+c0)) with (c1*((t1-t2)*t+t2)+c0) by ring. apply (Rch_snoc l n _ _ _ _ _ _ (R ((t1-t2)*t+t2) ltac:(nra))); auto. apply C'. }
 destruct S as [[P [Ea Eb]]|[P [Ea Eb]]].
 - exists (c1*t1+c0),(c1*t2+c0). split. nra. split. nra. split. nra. split. nra. split. nra. exists gr',gp',(c1*t2+c0),(c1*(t1-t2)). split; auto. split. right. split. nra. split; ring. exact Rn.
 - exists (c1*t2+c0),(c1*t1+c0). split. nra. split. nra. split. nra. split. nra. split. nra. exists gr',gp',(c1*t2+c0),(c1*(t1-t2)). split; auto. split. left. split. nra. split; ring. exact Rn. Qed.
Lemma dans_n l a b s : Noeud l a b -> a<=s<=b -> exists r' p', Rch l (gr0 s) (gp0 s) r' p'.
Proof. intros [a0 [ab [b1 [gr [gp [c0 [c1 [C [S R]]]]]]]]] Hs. assert (n1: c1<>0) by lra. set (t := (s-c0)/c1). assert (Et: s = c1*t+c0) by (unfold t; field; auto). assert (Ht: 0<=t<=1) by (destruct S as [[P [Ea Eb]]|[P [Ea Eb]]]; split; nra). exists (gr t),(gp t). rewrite Et. now apply R. Qed.
Lemma Rch_last l n : forall r p r' p', Rch (l++[n]) r p r' p' -> exists r1 p1 r2 p2, Rch l r p r1 p1 /\ Exc n r1 p1 r2 p2.
Proof. induction l as [|m l IH]; intros r p r' p' H'; cbn [app Rch] in *. destruct H' as [a [b [_ [E1 _]]]]. exists r,p,a,b. auto. destruct H' as [a [b [B1 [E1 R1]]]]. destruct (IH _ _ _ _ R1) as [r1 [p1 [r2 [p2 [Q1 Q2]]]]]. exists r1,p1,r2,p2. split; auto. exists a,b. auto. Qed.
Lemma disjoints l a b n a' b' n' s : Noeud (l++[n]) a b -> Noeud (l++[n']) a' b' -> a<=s<=b -> a'<=s<=b' -> n = n'.
Proof. intros N N' Hs Hs'. assert (B: Box (gr0 s) (gp0 s)) by apply C0. destruct (dans_n _ _ _ _ N Hs) as [r' [p' Q]]. destruct (dans_n _ _ _ _ N' Hs') as [r2 [p2 Q']]. destruct (Rch_last _ _ _ _ _ _ Q) as [x [y [x' [y' [Q1 Q2]]]]]. destruct (Rch_last _ _ _ _ _ _ Q') as [u [v [u' [v' [Q3 Q4]]]]].
 destruct (Rch_u _ _ _ _ _ _ _ B Q1 Q3) as [<- <-]. exact (proj1 (Exc_u _ _ _ _ _ _ _ _ (Rch_box _ _ _ _ _ B Q1) Q2 Q4)). Qed.
(* chaque noeud contient un depart qui s'echappe *)
Lemma fuite l a b : (forall n, In n l -> (4<=n)%nat) -> Noeud l a b -> exists s v, a<=s<=b /\ v<>0 /\ (forall M, exists t1, forall t, t1<=t -> M<=Rabs (zx (gr0 s) (gp0 s) t)) /\ (forall e, 0<e -> exists t1, forall t, t1<=t -> Rabs (wx (gr0 s) (gp0 s) t-v)<=e).
Proof. intros H4 [a0 [ab [b1 [gr [gp [c0 [c1 [C [S R]]]]]]]]]. set (s := c1*1+c0). assert (Hs: a<=s<=b) by (unfold s; lra). specialize (R 1 ltac:(lra)). fold s in R. assert (B: Box (gr0 s) (gp0 s)) by apply C0. pose proof (Rch_box _ _ _ _ _ B R) as B'. destruct C as [_ [_ [_ [_ G1]]]].
 destruct (Rch_sh l H4 _ _ _ _ B R) as [tau [sg [T0 [Sg Q]]]]. pose proof (Inv_Dep _ _ B') as I'. destruct (sortie _ _ B') as [Z1 [W1 [_ [_ [Gp _]]]]]. destruct (hyper (Dep (gr 1) (gp 1)) I' T1 (4/100000) ltac:(lra) Z1 (proj1 W1) (Gp G1)) as [_ [Q1 [v [v0 Q2]]]].
 exists s,(sg*v). split; auto. split. destruct Sg as [->| ->]; lra. split.
 - intro M. destruct (Q1 (Rabs M)) as [t1 H1]. exists (t1+tau). intros t Ht. destruct (Q (t-tau)) as [E _]. replace (t-tau+tau) with t in E by ring. specialize (H1 (t-tau) ltac:(lra)). change (cz (Dep (gr 1) (gp 1)) (t-tau)) with (zx (gr 1) (gp 1) (t-tau)) in H1. rewrite E in H1. pose proof (Rle_abs M). pose proof (Rle_abs (sg*zx (gr0 s) (gp0 s) t)) as H2. rewrite Rabs_mult in H2. replace (Rabs sg) with 1 in H2 by (destruct Sg as [->| ->]; [rewrite Rabs_R1|rewrite Rabs_left]; lra). lra.
 - intros e e0. destruct (Q2 e e0) as [t1 H1]. exists (t1+tau). intros t Ht. destruct (Q (t-tau)) as [_ E]. replace (t-tau+tau) with t in E by ring. specialize (H1 (t-tau) ltac:(lra)). change (cw (Dep (gr 1) (gp 1)) (t-tau)) with (wx (gr 1) (gp 1) (t-tau)) in H1. rewrite E in H1. destruct Sg as [->| ->]. replace (wx (gr0 s) (gp0 s) t-1*v) with (1*wx (gr0 s) (gp0 s) t-v) by ring. exact H1. rewrite <- Rabs_Ropp. replace (-(wx (gr0 s) (gp0 s) t- -1*v)) with (-1*wx (gr0 s) (gp0 s) t-v) by ring. exact H1. Qed.
End Arbre.
