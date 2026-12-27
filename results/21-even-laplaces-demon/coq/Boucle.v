(* Une machine qui ne se trompe jamais reste muette pour un depart dont les trois astres restent ensemble. *)
From Coq Require Import Reals ZArith Arith Lra Lia Psatz List Classical. From Coquelicot Require Import Coquelicot.
Require Import Outils Topo1 Phy Loin Orb Depart Passage Fen Chemin Chemin2 Chemin3 Orbite Absence Suites Asym Horloge Fates Final20 Cheminf Rat Machine Arbre Arc Outils2 Ana Temps. Import ListNotations. Open Scope R_scope.
Notation zs s := (zx r0 (gp1 s)). Notation ws s := (wx r0 (gp1 s)).
Lemma Is s : Inv (Dep r0 (gp1 s)). Proof. apply Inv_Dep,chem1. Qed. Lemma X7s s : Dep r0 (gp1 s) 7%nat = 0. Proof. reflexivity. Qed.
Lemma cz_c E s0 e : 0<e -> exists d, 0<d /\ forall s, Rabs (s-s0)<d -> Rabs (zs s E-zs s0 E)<e.
Proof. intro e0. destruct chem1 as [Cr [Cp [Bx _]]]. pose proof (Rabs_pos E) as E0. destruct (proche (fun _ => r0) gp1 Cr Cp Bx s0 (Rabs E+1) e ltac:(lra) e0) as [d [d0 Hd]]. exists d. split; auto. intros s Hs. apply (Hd s Hs E) with (i := 2%nat); [|lia]. pose proof (Rle_abs E). pose proof (Rle_abs (-E)) as Q. rewrite Rabs_Ropp in Q. lra. Qed.
(* du calcul au mouvement *)
Lemma hyp_fate s v : v<>0 -> (forall M, exists t1, forall t, t1<=t -> M<=Rabs (zs s t)) -> (forall e, 0<e -> exists t1, forall t, t1<=t -> Rabs (ws s t-v)<=e) -> has_fate (mvt s) 1 Hyperbolic.
Proof. intros v0 Q1 Q2. set (x := Dep r0 (gp1 s)). pose proof (Is s) as I. fold x in I. assert (X7: x 7%nat = 0) by reflexivity. assert (Gr: forall t1 t, 160*Rabs t1<=t -> t1<=ec x (1*t)). { intros t1 t Ht. pose proof (Rabs_pos t1). pose proof (Rle_abs t1). pose proof (ec_mon x I X7 0 (1*t) ltac:(lra)) as Q. rewrite (ec_0 x I X7) in Q. lra. }
 unfold has_fate. cbv zeta. split; [|split].
 - exists 80. intros t _. change (dist (pE x 0 (ec x (1*t))) (pE x 1 (ec x (1*t)))<=80). rewrite d01_ by auto. destruct (Bn_ x I (ec x (1*t))) as [_ [Rb _]]. lra.
 - intro M. destruct (Q1 M) as [t1 H1]. exists (160*Rabs t1). intros t Ht. change (M<=dist (pE x 0 (ec x (1*t))) (pE x 2 (ec x (1*t))) /\ M<=dist (pE x 1 (ec x (1*t))) (pE x 2 (ec x (1*t)))). rewrite d02_,d12_ by auto. pose proof (dk_b x I (ec x (1*t))) as [K _]. specialize (H1 _ (Gr t1 t Ht)). fold x in H1. lra.
 - exists (fun j => match j with 2%nat => v/3 | _ => 0 end). split. lra. intros e e0. destruct (Q2 e e0) as [t1 H1]. exists (160*Rabs t1). intros t Ht j Hj. change (Rabs (vE x 2 (ec x (1*t)) j-match j with 2%nat => v/3 | _ => 0 end)<=e). specialize (H1 _ (Gr t1 t Ht)). fold x in H1.
   destruct j as [|[|[|j]]]; [| | |lia]; cbn [vE]; try (replace (0-0) with 0 by ring; rewrite Rabs_R0; lra). replace (cw x (ec x (1*t))/3-v/3) with ((cw x (ec x (1*t))-v)*/3) by field. rewrite Rabs_mult,(Rabs_right (/3)) by lra. pose proof (Rabs_pos (cw x (ec x (1*t))-v)). lra. Qed.
Lemma bor_fate s M : (forall E, 0<=E -> Rabs (zs s E)<=M) -> has_fate (mvt s) 1 Bounded.
Proof. intro Q. pose proof (Is s) as I. pose proof (X7s s) as X7. set (x := Dep r0 (gp1 s)) in *. apply (fate_gen x I 1 (cz x) (cw x) (fun t => ec x (1*t))).
 - intros t Ht. pose proof (ec_mon x I X7 0 (1*t) ltac:(lra)) as H. rewrite (ec_0 x I X7) in H. lra.
 - intros E HE. exists (cT x E). split. pose proof (T_mon x I 0 E ltac:(lra)) as H. rewrite (T_0 x I X7) in H. lra. rewrite Rmult_1_l. apply (ec_T x I X7).
 - intros t Ht. split; reflexivity. - exists M. exact Q. Qed.
Section B.
Variable N0:nat.
Hypothesis PC : forall n, (N0<=n)%nat -> forall gr gp, Chem gr gp -> exists t1 t2, 0<=t1 /\ t1<t2 /\ t2<=1 /\ exists gr' gp', Chem gr' gp' /\ forall t, Exc n (gr ((t1-t2)*cl t+t2)) (gp ((t1-t2)*cl t+t2)) (gr' t) (gp' t).
Definition N1 := Nat.max N0 4.
Definition ok (l:list nat) := forall n, In n l -> (N1<=n<=S N1)%nat.
Notation Nd := (Noeud (fun _ => r0) gp1).
Definition Mo := 142+720*hi (S N1).
Lemma ok4 l : ok l -> forall n, In n l -> (4<=n<=S N1)%nat. Proof. intros H n Hn. specialize (H n Hn). unfold N1 in *. lia. Qed.
Lemma ok_s l n : ok l -> (N1<=n<=S N1)%nat -> ok (l++[n]). Proof. intros H K m Hm. apply in_app_iff in Hm as [Hm|[<-|[]]]; auto. Qed.
Lemma fils l a b n : ok l -> Nd l a b -> (N1<=n<=S N1)%nat -> exists a' b', a<=a' /\ b'<=b /\ ok (l++[n]) /\ Nd (l++[n]) a' b'.
Proof. intros O N Hn. destruct (enfant _ _ N0 PC l a b n ltac:(unfold N1 in Hn; lia) N) as [a' [b' [H1 [H2 H3]]]]. exists a',b'. split; auto. split; auto. split; auto. now apply ok_s. Qed.
Lemma evite Z : forall l a b, ok l -> Nd l a b -> exists l' a' b', ok l' /\ Nd l' a' b' /\ a<=a' /\ b'<=b /\ forall z, In z Z -> ~(a'<=z<=b').
Proof. induction Z as [|z Z IH]; intros l a b O N. exists l,a,b. split; auto. split; auto. split. lra. split. lra. intros z [].
 destruct (fils l a b N1 O N ltac:(lia)) as [a1 [b1 [H1 [H2 [O1 K1]]]]]. destruct (fils l a b (S N1) O N ltac:(lia)) as [a2 [b2 [H3 [H4 [O2 K2]]]]].
 assert (S: exists l' a' b', ok l' /\ Nd l' a' b' /\ a<=a' /\ b'<=b /\ ~(a'<=z<=b')). { destruct (classic (a1<=z<=b1)) as [I1|I1]. exists (l++[S N1]),a2,b2. split; auto. split; auto. split; auto. split; auto. intro I2. pose proof (disjoints _ _ chem1 l a1 b1 N1 a2 b2 (S N1) z K1 K2 I1 I2). lia. exists (l++[N1]),a1,b1. auto. }
 destruct S as [l3 [a3 [b3 [O3 [K3 [A3 [B3 Z3]]]]]]]. destruct (IH l3 a3 b3 O3 K3) as [l' [a' [b' [O' [K' [A' [B' Z']]]]]]]. exists l',a',b'. split; auto. split; auto. split. lra. split. lra. intros u [<-|Hu]; auto. intro G. apply Z3. lra. Qed.
Lemma prolonge k : forall l a b, ok l -> Nd l a b -> exists l' a' b', ok l' /\ Nd l' a' b' /\ a<=a' /\ b'<=b /\ (k<=length l')%nat.
Proof. induction k as [|k IH]; intros l a b O N. exists l,a,b. split; auto. split; auto. split. lra. split. lra. lia. destruct (IH l a b O N) as [l1 [a1 [b1 [O1 [K1 [A1 [B1 L1]]]]]]]. destruct (fils l1 a1 b1 N1 O1 K1 ltac:(lia)) as [a2 [b2 [H3 [H4 [O2 K2]]]]]. exists (l1++[N1]),a2,b2. split; auto. split; auto. split. lra. split. lra. rewrite app_length. simpl. lia. Qed.
Lemma borne_k l a b s : ok l -> Nd l a b -> a<=s<=b -> forall E, 0<=E<=INR (length l) -> Rabs (zs s E)<=Mo.
Proof. intros O N Hs E HE. destruct (dans_n _ _ _ _ _ s N Hs) as [r' [p' R]]. apply (FC_B2 (S N1) l (ok4 l O) r0 (gp1 s) r' p'); auto. apply chem1. Qed.
Definition Bp (s:R) := forall E, 0<=E -> Rabs (zs s E)<=Mo.
Lemma ferme (T s:R) : (forall e, 0<e -> exists s', (forall E, 0<=E<=T -> Rabs (zs s' E)<=Mo) /\ Rabs (s'-s)<e) -> forall E, 0<=E<=T -> Rabs (zs s E)<=Mo.
Proof. intros H E HE. apply Rnot_lt_le. intro G. destruct (cz_c E s (Rabs (zs s E)-Mo) ltac:(lra)) as [d [d0 Hd]]. destruct (H d d0) as [s' [H1 H2]]. specialize (Hd s' H2). specialize (H1 E HE). assert (Rabs (zs s E)<=Rabs (zs s' E)+Rabs (zs s' E-zs s E)); [|lra]. replace (zs s E) with (zs s' E+-(zs s' E-zs s E)) at 1 by ring. eapply Rle_trans; [apply Rabs_triang|]. rewrite Rabs_Ropp. lra. Qed.
Lemma ferme_i a b s : (forall e, 0<e -> exists s', a<=s'<=b /\ Rabs (s'-s)<e) -> a<=s<=b.
Proof. intro H. split; apply Rnot_lt_le; intro G. destruct (H (a-s) ltac:(lra)) as [s' [H1 H2]]. apply Rabs_lt_between in H2. lra. destruct (H (s-b) ltac:(lra)) as [s' [H1 H2]]. apply Rabs_lt_between in H2. lra. Qed.
Lemma borne l a b : ok l -> Nd l a b -> exists s, a<=s<=b /\ Bp s.
Proof. intros O N. destruct (compacite (fun k s => a<=s<=b /\ forall E, 0<=E<=INR k -> Rabs (zs s E)<=Mo) a b) as [s Hs].
 - intro k. destruct (prolonge k l a b O N) as [l' [a' [b' [O' [K' [A' [B' L']]]]]]]. assert (Hab: a'<b') by apply K'. exists a'. split. lra. intros E HE. apply (borne_k l' a' b'); auto. lra. apply le_INR in L'. lra.
 - intros k s [H1 H2]. split; auto. intros E HE. apply H2. rewrite S_INR. lra. - now intros k s [H1 _].
 - intros k s H. split. apply ferme_i. intros e e0. destruct (H e e0) as [s' [[H1 _] H2]]. now exists s'. apply ferme. intros e e0. destruct (H e e0) as [s' [[_ H1] H2]]. now exists s'.
 - exists s. split. apply (Hs 0%nat). intros E HE. destruct (nfloor_ex E HE) as [n [_ Hn]]. apply (Hs (S n)). rewrite S_INR. lra. Qed.
(* la machine *)
Variable P : motion -> Prop. Hypothesis P1 : forall m, has_fate m 1 Hyperbolic -> P m. Hypothesis P2 : forall m, has_fate m 1 Bounded -> ~P m.
Variable M : machine. Hypothesis NW : forall s, 0<=s<=1 -> (answers M (mvt s) (arc s) true -> P (mvt s)) /\ (answers M (mvt s) (arc s) false -> ~P (mvt s)).
Variable L : nat -> nat -> R.
Notation cf s k := (after M (mvt s) (arc s) k).
Definition Un (k:nat) (x y:R) := exists q f, (forall r s0, x<=s0<=y -> Ana (f r) x y s0) /\ forall s, x<=s<=y -> fst (cf s k) = q /\ forall r, snd (cf s k) r = f r s.
Definition St (k:nat) (x y:R) := 0<=x /\ y<=1 /\ (exists l a b, ok l /\ Nd l a b /\ x<a /\ b<y) /\ Un k x y /\ forall j, (j<k)%nat -> forall s, x<=s<=y -> exists r, arc s r<>L j r.
Lemma Un_inc k x y x' y' : x<=x' -> y'<=y -> Un k x y -> Un k x' y'.
Proof. intros H1 H2 [q [f [R E]]]. exists q,f. split. intros r s0 Hs. apply (ana_inc _ x y); auto. apply R. lra. intros s Hs. apply E. lra. Qed.
Lemma muette k x y : St k x y -> forall s yes, x<=s<=y -> program M (fst (cf s k))<>Answer yes.
Proof. intros [X0 [Y1 [[l [a [b [O [N [La Lb]]]]]] [[q [f [_ E]]] _]]]] s yes Hs A. rewrite (proj1 (E s Hs)) in A. assert (An: forall s, x<=s<=y -> answers M (mvt s) (arc s) yes) by (intros u Hu; exists k; now rewrite (proj1 (E u Hu))). assert (ab: a<b) by apply N.
 destruct (borne l a b O N) as [s2 [H2 B2]]. destruct (fuite _ _ chem1 l a b (fun n Hn => proj1 (ok4 l O n Hn)) N) as [s1 [v [H1 [v0 [Q1 Q2]]]]]. pose proof (NW s1 ltac:(lra)) as [_ W1]. pose proof (NW s2 ltac:(lra)) as [W2 _]. pose proof (An s1 ltac:(lra)) as A1. pose proof (An s2 ltac:(lra)) as A2.
 destruct yes. exact (P2 _ (bor_fate s2 Mo B2) (W2 A2)). exact (W1 A1 (P1 _ (hyp_fate s1 v v0 Q1 Q2))). Qed.
Lemma suit s k : cf s (S k) = step M (mvt s) (cf s k). Proof. reflexivity. Qed.
(* une valeur exceptionnelle est prise partout, ou en un nombre fini de points *)
Lemma exc F l x y : x<y -> (forall s0, x<=s0<=y -> Ana F x y s0) -> (exists e, forall s, x<=s<=y -> F s = e) \/ exists Z, forall s, x<=s<=y -> In (F s) l -> In s Z.
Proof. intros xy A. induction l as [|e l IH]. right. exists []. intros s _ []. destruct IH as [IH|[Z HZ]]; auto. destruct (ana_zeros (fun s => F s-e) x y xy) as [Z0|[W HW]]. intros s0 Hs. apply ana_o; auto. apply ana_c. left. exists e. intros s Hs. specialize (Z0 s Hs). lra. right. exists (Z++W). intros s Hs [E|E]; apply in_or_app; [right; apply HW; auto; lra|left; auto]. Qed.
(* une instruction : il y a un nombre fini de points a eviter, puis tout se passe de la meme facon *)
Lemma pas k x y : 0<=x -> x<y -> y<=1 -> Un k x y -> (forall s yes, x<=s<=y -> program M (fst (cf s k))<>Answer yes) -> exists Z, forall x' y', x<=x' -> x'<y' -> y'<=y -> (forall z, In z Z -> ~(x'<=z<=y')) -> Un (S k) x' y'.
Proof. intros X0 xy Y1 [q [f [R E]]] NA. assert (Pq: forall yes, program M q<>Answer yes) by (intros yes A; apply (NA x yes ltac:(lra)); now rewrite (proj1 (E x ltac:(lra)))).
 assert (Rr: forall r x' y', x<=x' -> y'<=y -> forall s0, x'<=s0<=y' -> Ana (f r) x' y' s0) by (intros r x' y' H1 H2 s0 Hs; apply (ana_inc _ x y); auto; apply R; lra).
 assert (Ec: forall a g next x' y', x<=x' -> y'<=y -> (forall s0, x'<=s0<=y' -> Ana g x' y' s0) -> (forall s, x'<=s<=y' -> step M (mvt s) (cf s k) = (next,write (snd (cf s k)) a (g s))) -> Un (S k) x' y').
 { intros a g next x' y' H1 H2 Rg Sg. exists next,(fun r => if Nat.eqb r a then g else f r). split. intros r s0 Hs. destruct (Nat.eqb r a); auto. intros s Hs. rewrite suit,Sg by auto. cbn [fst snd]. split; auto. intro r. unfold write. destruct (Nat.eqb r a); auto. apply E. lra. }
 assert (Sq: forall s, x<=s<=y -> step M (mvt s) (cf s k) = match program M q with Answer _ => cf s k | Constant a c next => (next,write (snd (cf s k)) a c) | Compute a o b c next => (next,write (snd (cf s k)) a (compute o (f b s) (f c s)))
  | Apply a u _ b next => (next,write (snd (cf s k)) a (u (f b s))) | Position a i j b next => (next,write (snd (cf s k)) a (pos (mvt s) i (f b s) j)) | Velocity a i j b next => (next,write (snd (cf s k)) a (vel (mvt s) i (f b s) j))
  | Compare b c smaller not_smaller => (if Rlt_dec (f b s) (f c s) then smaller else not_smaller,snd (cf s k)) end).
 { intros s Hs. destruct (E s Hs) as [E1 E2]. destruct (cf s k) as [q' g]. cbn [fst snd] in *. subst q'. unfold step. destruct (program M q); rewrite ?E2; reflexivity. }
 destruct (program M q) as [yes|a c next|a o b c next|a u uo b next|a i j b next|a i j b next|b c sm ns] eqn:Pr; [now destruct (Pq yes)| | | | | |].
 - exists []. intros x' y' H1 H2 H3 _. apply (Ec a (fun _ => c) next); auto. intros; apply ana_c. intros s Hs. apply Sq. lra.
 - destruct o.
   + exists []. intros x' y' H1 H2 H3 _. apply (Ec a (fun s => f b s+f c s) next); auto. intros s0 Hs. apply ana_p; auto. intros s Hs. apply Sq. lra.
   + exists []. intros x' y' H1 H2 H3 _. apply (Ec a (fun s => f b s-f c s) next); auto. intros s0 Hs. apply ana_o; auto. intros s Hs. apply Sq. lra.
   + exists []. intros x' y' H1 H2 H3 _. apply (Ec a (fun s => f b s*f c s) next); auto. intros s0 Hs. apply ana_m; auto. intros s Hs. apply Sq. lra.
   + destruct (ana_zeros (f c) x y xy (R c)) as [Z0|[Z HZ]].
     * exists []. intros x' y' H1 H2 H3 _. apply (Ec a (fun s => f b s*/0) next); auto. intros s0 Hs. apply (ana_m (f b) (fun _ => /0)); auto. apply ana_c. intros s Hs. rewrite (Sq s ltac:(lra)). cbn [compute]. unfold Rdiv. now rewrite (Z0 s ltac:(lra)).
     * exists Z. intros x' y' H1 H2 H3 HN. apply (Ec a (fun s => f b s*/f c s) next); auto. intros s0 Hs. apply (ana_m (f b) (fun s => /f c s)); auto. apply ana_inv; auto. intro F0. apply (HN s0); auto. apply HZ; auto. lra. intros s Hs. apply Sq. lra.
 - destruct uo as [l Hl] eqn:Uo. destruct (exc (f b) l x y xy (R b)) as [[e He]|[Z HZ]].
   + exists []. intros x' y' H1 H2 H3 _. apply (Ec a (fun _ => u e) next); auto. intros; apply ana_c. intros s Hs. rewrite (Sq s ltac:(lra)). now rewrite (He s ltac:(lra)).
   + exists Z. intros x' y' H1 H2 H3 HN. apply (Ec a (fun s => u (f b s)) next); auto. intros s0 Hs. apply ana_comp; auto. apply Hl. intro G. apply (HN s0); auto. apply HZ; auto. lra. intros s Hs. apply Sq. lra.
 - exists []. intros x' y' H1 H2 H3 _. apply (Ec a (fun s => pos (mvt s) i (f b s) j) next); auto. intros s0 Hs. apply (obs_ana x' y' s0 (f b) i j); auto; lra. intros s Hs. apply Sq. lra.
 - exists []. intros x' y' H1 H2 H3 _. apply (Ec a (fun s => vel (mvt s) i (f b s) j) next); auto. intros s0 Hs. apply (obs_ana x' y' s0 (f b) i j); auto; lra. intros s Hs. apply Sq. lra.
 - set (g := fun s => f b s-f c s). assert (Rg: forall x' y', x<=x' -> y'<=y -> forall s0, x'<=s0<=y' -> Ana g x' y' s0) by (intros x' y' H1 H2 s0 Hs; apply ana_o; auto). assert (Fin: forall x' y' nx, x<=x' -> y'<=y -> (forall s, x'<=s<=y' -> (if Rlt_dec (f b s) (f c s) then sm else ns) = nx) -> Un (S k) x' y').
   { intros x' y' nx H1 H2 Hn. exists nx,f. split. intros r s0 Hs. apply Rr; auto. intros s Hs. rewrite suit,Sq by lra. cbn [fst snd]. split. now apply Hn. apply E. lra. }
   destruct (ana_zeros g x y xy (Rg x y ltac:(lra) ltac:(lra))) as [Z0|[Z HZ]].
   + exists []. intros x' y' H1 H2 H3 _. apply (Fin x' y' ns); auto. intros s Hs. specialize (Z0 s ltac:(lra)). unfold g in Z0. destruct (Rlt_dec (f b s) (f c s)); auto. lra.
   + exists Z. intros x' y' H1 H2 H3 HN. destruct (ana_signe g x' y' ltac:(lra) (Rg x' y' H1 H3)) as [G|G]. intros s Hs F0. apply (HN s); auto. apply HZ; auto. lra.
     * apply (Fin x' y' sm); auto. intros s Hs. specialize (G s Hs). unfold g in G. destruct (Rlt_dec (f b s) (f c s)); auto. lra.
     * apply (Fin x' y' ns); auto. intros s Hs. specialize (G s Hs). unfold g in G. destruct (Rlt_dec (f b s) (f c s)); auto. exfalso. apply G. lra. Qed.
Lemma avance k x y : St k x y -> exists c, St (S k) (gau c) (dro c) /\ x<=gau c /\ dro c<=y.
Proof. intro S0. pose proof (muette k x y S0) as Mu. destruct S0 as [X0 [Y1 [[l [a [b [O [N [La Lb]]]]]] [U V]]]]. assert (ab: a<b) by apply N. destruct (pas k x y X0 ltac:(lra) Y1 U Mu) as [Z HZ].
 assert (Zs: exists W, forall s, x<=s<=y -> (forall r, arc s r = L k r) -> In s W). { destruct (classic (exists s, x<=s<=y /\ forall r, arc s r = L k r)) as [[u [Hu Eu]]|A]. exists [u]. intros s Hs Es. left. apply arc_inj; try lra. intro r. now rewrite Es,Eu. exists []. intros s Hs Es. apply A. now exists s. } destruct Zs as [W HW].
 destruct (evite (Z++W) l a b O N) as [l' [a' [b' [O' [N' [A' [B' HN]]]]]]]. assert (ab': a'<b') by apply N'. destruct (marge (Z++W) x a' b' y ltac:(lra) ltac:(lra) ltac:(lra) HN) as [x1 [y1 [H1 [H2 HM]]]]. destruct (code x1 a' b' y1 ltac:(lra) ltac:(lra) ltac:(lra) ltac:(lra)) as [c [G1 G2]]. exists c. split; [|lra].
 assert (Av: forall z, In z (Z++W) -> ~(gau c<=z<=dro c)) by (intros z Hz G; apply (HM z Hz); lra). split. lra. split. lra. split. exists l',a',b'. split; auto. split; auto. lra. split. apply HZ; try lra. intros z Hz. apply Av. apply in_or_app. now left.
 intros j Hj s Hs. destruct (Nat.eq_dec j k) as [->|n]; [|apply V; [lia|lra]]. apply NNPP. intro A. apply (Av s); auto. apply in_or_app. right. apply HW. lra. intro r. apply NNPP. intro B. apply A. now exists r. Qed.
Lemma depart0 : exists c, St 0 (gau c) (dro c).
Proof. destruct (evite [0;1] [] 0 1) as [l [a [b [O [N [A [B HN]]]]]]]. intros n []. apply racine,chem1. assert (ab: a<b) by apply N. pose proof (HN 0 ltac:(simpl; auto)) as N0'. pose proof (HN 1 ltac:(simpl; auto)) as N1'. destruct (code 0 a b 1 ltac:(lra)) as [c [G1 G2]]; try lra. exists c. split. lra. split. lra. split. exists l,a,b. split; auto. split; auto. lra. split; [|intros; lia].
 exists (first M),(fun r s => arc s r). split. intros r s0 Hs. apply rat_ana; auto. apply (rat_inc _ 0 1); try lra. apply arc_rat. intros s Hs. split; auto. Qed.
Fixpoint su (k:nat) : {c | St k (gau c) (dro c)} := match k with O => choisit _ depart0 | S k => let p := su k in let r := choisit _ (avance k _ _ (proj2_sig p)) in exist _ (proj1_sig r) (proj1 (proj2_sig r)) end.
Lemma su_i k : gau (proj1_sig (su k))<=gau (proj1_sig (su (S k))) /\ dro (proj1_sig (su (S k)))<=dro (proj1_sig (su k)).
Proof. cbn [su proj1_sig]. exact (proj2 (proj2_sig (choisit _ (avance k _ _ (proj2_sig (su k)))))). Qed.
Theorem silence : exists s, has_fate (mvt s) 1 Bounded /\ (forall n, exists r, arc s r<>L n r) /\ forall yes, ~answers M (mvt s) (arc s) yes.
Proof. destruct (compacite (fun k s => gau (proj1_sig (su k))<=s<=dro (proj1_sig (su k)) /\ Bp s) 0 1) as [s Hs].
 - intro k. destruct (proj2_sig (su k)) as [_ [_ [[l [a [b [O [N [La Lb]]]]]] _]]]. destruct (borne l a b O N) as [s [H1 H2]]. exists s. split; auto. lra.
 - intros k s [H1 H2]. split; auto. pose proof (su_i k). lra. - intros k s [H1 _]. destruct (proj2_sig (su k)) as [X0 [Y1 _]]. lra.
 - intros k s H. split. apply ferme_i. intros e e0. destruct (H e e0) as [s' [[H1 _] H2]]. now exists s'. intros E HE. apply (ferme E s); [|lra]. intros e e0. destruct (H e e0) as [s' [[_ H1] H2]]. exists s'. split; auto. intros E' HE'. apply H1. lra.
 - exists s. split. apply (bor_fate s Mo). apply (Hs 0%nat). split.
   + intro n. destruct (proj2_sig (su (S n))) as [_ [_ [_ [_ V]]]]. apply (V n ltac:(lia) s). apply (Hs (S n)).
   + intros yes [n A]. exact (muette n _ _ (proj2_sig (su n)) s yes (proj1 (Hs n)) A). Qed.
End B.
