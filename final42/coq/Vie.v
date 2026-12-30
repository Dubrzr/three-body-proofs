(* Tout chemin infini du reseau est suivi par une solution definie pour tout E, et une seule. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool. From Bignums Require Import BigZ. From Coquelicot Require Import Coquelicot.
Require Import Num Suite Reste Prog Pentes Calc CalcOk CalcOk2 Cartes Etape Etape2 Etape3 Lien LienOk LienOk2 LienOk3 Controle ControleOk ControleOk2 Cones Cones2 Phys Passage Passage2 Passage3 Passage5 Passage6 Noeuds Chaine Chemins Colle Etoile Unique Morceau.
Import ListNotations. Open Scope R_scope.
Lemma choixA (A:Type) (a0:A) (P:nat->A->Prop) n : (forall i, (i<n)%nat -> exists a, P i a) -> exists F, forall i, (i<n)%nat -> P i (F i).
Proof. induction n; intro H. exists (fun _ => a0). intros i Hi. lia. destruct IHn as [F HF]. intros i Hi. apply H. lia. destruct (H n ltac:(lia)) as [a Ha]. exists (fun i => if Nat.eqb i n then a else F i). intros i Hi. destruct (Nat.eqb_spec i n) as [->|D]; auto. apply HF. lia. Qed.
Section Vie.
Variables (l:list maillon) (kb:BigZ.t). Hypothesis HK:(0<=zz kb)%Z. Notation ro := (rho kb).
Record unite (m:maillon) (N:nat->(nat->R)->(nat->R)->R) (f:(nat->R)->R->list R) : Prop := Un_ {
 o1 : contr ro (63/64) N;
 o2 : forall j x xi, (j<4)%nat -> bx ro x -> bx ro xi -> Rabs (N j x xi)<=63/64*ro;
 o3 : forall x, bx ro x -> (exists dl, 0<dl /\ forall t, -dl<t<duree m+dl -> newton (mI m) (vr (mW m)) (f x) t) /\ forall r, (r<4)%nat -> nth (3+r) (f x 0) 0 = pt (mF m) x r;
 o4 : forall x xi, bx ro x -> bx ro xi -> ((forall j, (j<4)%nat -> N j x xi = pj j x xi) <-> forall r, (r<4)%nat -> nth (3+r) (f x (duree m)) 0 = pt (mF' m) xi r) }.
Lemma unite_ex m : bon kb m -> exists a:(nat->(nat->R)->(nat->R)->R)*((nat->R)->R->list R), unite m (fst a) (snd a).
Proof. destruct m as [I W g F F' G]. intro B. unfold bon in B. destruct B as [f [(A1&A2&A3&A4) _]]. set (T:=duree (Ma I W g F F' G)) in *.
 exists (fun i x xi => pi_ i x xi-defaut G F' (f x T) xi i,f). cbn [fst snd]. pose proof (ro0 kb HK) as R0. assert (BB: forall x, bx ro x -> boite kb 4 x) by (intros x H; now apply boite_bx). split; cbn [mI mW mF mF']; fold T.
 - split. intros i x xi Hi Hx Hxi. eapply Rle_trans. apply A2; auto. lra. intros i x x' xi xi' M Hi H1 H2 _ _ H3 H4. apply A3; auto.
 - intros j x xi Hj Hx Hxi. apply A2; auto.
 - intros x Hx. destruct (A1 x (BB x Hx)) as [B1 B2]. split; [exact B2|exact B1].
 - intros x xi Hx Hxi. split; intro H.
   + intros r Hr. apply A4 with (r:=r); auto. intros i Hi. specialize (H i Hi). unfold pj in H. unfold pi_ in H. destruct (Nat.ltb i 2); lra.
   + intros j Hj. assert (D: defaut G F' (f x T) xi j = 0). { unfold defaut. rewrite (spg_ext _ _ (fun _ => 0)). unfold spg. field. apply eq_IZR_contrapositive. discriminate. intros r Hr. rewrite (H r Hr). ring. } rewrite D. unfold pj,pi_. destruct (Nat.ltb j 2); ring. Qed.
Definition mm (i:nat) := nth i l nul.
Definition outil (a:nat->(nat->(nat->R)->(nat->R)->R)*((nat->R)->R->list R)) := forall i, (i<length l)%nat -> unite (mm i) (fst (a i)) (snd (a i)).
Lemma outils : List.Forall (bon kb) l -> exists a, outil a.
Proof. intro H. rewrite List.Forall_forall in H. apply (choixA _ (fun _ _ _ => 0,fun _ _ => []) (fun i a => unite (mm i) (fst a) (snd a))). intros i Hi. apply unite_ex. apply H,nth_In,Hi. Qed.
Section Avec.
Variables (a:nat->(nat->(nat->R)->(nat->R)->R)*((nat->R)->R->list R)) (HO:outil a).
Definition N0 (e:arete) (i:nat) (x xi:nat->R) := if ret e then fst (a (num e)) (3-i)%nat (inv4 xi) (inv4 x) else fst (a (num e)) i x xi.
Definition NN (e:Z->arete) (J:Z->nat->R) (k:Z) (i:nat) (x xi:nat->R) := if Nat.ltb i 2 then N0 (e k) i x (fois (J k) xi) else J k i*N0 (e k) i x (fois (J k) xi).
Definition regle (e:Z->arete) (J:Z->nat->R) := forall k, (num (e k)<length l)%nat /\ pm (J k).
Definition suivi e J X := bon_ ro X /\ fixe (NN e J) X.
Lemma fois_bx J x : pm J -> bx ro x -> bx ro (fois J x). Proof. intros H B i Hi. unfold fois. rewrite pm_abs by auto. now apply B. Qed.
Lemma N0_contr e : (num e<length l)%nat -> contr ro (63/64) (N0 e).
Proof. intro Hn. destruct (o1 _ _ _ (HO _ Hn)) as [C1 C2]. unfold N0. destruct (ret e).
 - split. intros j x xi Hj Hx Hxi. apply C1; [lia|now apply inv4_bx|now apply inv4_bx]. intros j x x' xi xi' M Hj H1 H2 H3 H4 H5 H6. apply C2; try lia; try (now apply inv4_bx); intros j' Hj'; unfold inv4; [apply H6|apply H5]; lia.
 - split; auto. Qed.
Lemma NN_contr e J : regle e J -> forall k, contr ro (63/64) (NN e J k).
Proof. intros H k. destruct (H k) as [Hn HJ]. apply (signes kb (N0 (e k)) (J k) HJ). now apply N0_contr. Qed.
Lemma suivi_ex e J : regle e J -> exists X, suivi e J X.
Proof. intro H. pose proof (ro0 kb HK) as R0. destruct (chaine_existe ro (63/64) (NN e J) ltac:(lra) ltac:(lra) (NN_contr e J H)) as [B F]. eexists. split; eauto. Qed.
Lemma suivi_un e J X Y : regle e J -> suivi e J X -> suivi e J Y -> forall k i, (i<4)%nat -> X k i = Y k i.
Proof. intros H [B F] [B' F']. pose proof (ro0 kb HK) as R0. apply (chaine_unique ro (63/64) (NN e J)); auto; try lra. now apply NN_contr. Qed.
Lemma N0_64 e i x xi : (num e<length l)%nat -> (i<4)%nat -> bx ro x -> bx ro xi -> Rabs (N0 e i x xi)<=63/64*ro.
Proof. intros Hn Hi Hx Hxi. unfold N0. destruct (ret e); apply (o2 _ _ _ (HO _ Hn)); auto; try lia; now apply inv4_bx. Qed.
Lemma suivi_64 e J X : regle e J -> suivi e J X -> forall k i, (i<4)%nat -> Rabs (X k i)<=63/64*ro.
Proof. intros H [B F] k i Hi. destruct (Nat.ltb i 2) eqn:Q.
 - pose proof (F k i Hi) as K. unfold pj,NN in K. rewrite Q in K. rewrite <- K. destruct (H k) as [Hn HJ]. apply N0_64; auto. now apply fois_bx.
 - pose proof (F (k-1)%Z i Hi) as K. unfold pj,NN in K. rewrite Q in K. replace (k-1+1)%Z with k in K by lia. rewrite <- K. destruct (H (k-1)%Z) as [Hn HJ]. rewrite pm_abs by auto. apply N0_64; auto. now apply fois_bx. Qed.
(* la trajectoire sur le lien k *)
Definition zk (e:Z->arete) (J:Z->nat->R) (X:Z->nat->R) (k:Z) : R->list R := snd (a (num (e k))) (if ret (e k) then inv4 (fois (J k) (X (k+1)%Z)) else X k).
Definition Wk (e:arete) := vr (mW (mm (num e))). Definition Tk (e:arete) := duree (mm (num e)). Definition Ik (e:arete) := mI (mm (num e)).
Lemma sgn_signe e r : (r<4)%nat -> sgn (sx e) (sy e) (sg_ (ret e)) r = signe e r.
Proof. intro Hr. unfold signe. destruct r as [|[|[|[|r]]]]; try lia; destruct (ret e); cbn [sgn sg_]; ring. Qed.
Lemma bouts e J X k : regle e J -> suivi e J X -> (exists dl, 0<dl /\ forall t, -dl<t<Tk (e k)+dl -> newton (Ik (e k)) (Wk (e k)) (zk e J X k) t) /\ forall r, (r<4)%nat ->
 signe (e k) r*nth (3+r) (zk e J X k (if ret (e k) then Tk (e k) else 0)) 0 = debut l (e k) (X k) r /\ signe (e k) r*nth (3+r) (zk e J X k (if ret (e k) then 0 else Tk (e k))) 0 = fin l (e k) (fois (J k) (X (k+1)%Z)) r.
Proof. intros H [B F]. destruct (H k) as [Hn HJ]. pose proof (HO _ Hn) as [_ _ O3 O4]. pose proof (B k) as Bk. pose proof (fois_bx _ _ HJ (B (k+1)%Z)) as Bk'. set (xi:=fois (J k) (X (k+1)%Z)) in *.
 assert (Q: forall i, (i<4)%nat -> N0 (e k) i (X k) xi = pj i (X k) xi). { intros i Hi. pose proof (F k i Hi) as K. unfold NN,pj in K. fold xi in K. unfold pj. destruct (Nat.ltb i 2); auto. unfold xi at 2,fois. rewrite <- K. now rewrite pm_2. }
 unfold zk,Tk,Ik,Wk,debut,fin,lien_. fold (mm (num (e k))). fold xi. unfold N0 in Q. destruct (ret (e k)).
 - assert (I1: bx ro (inv4 xi)) by now apply inv4_bx. assert (I2: bx ro (inv4 (X k))) by now apply inv4_bx. destruct (O3 _ I1) as [D E0]. split; [exact D|]. assert (E1: forall r, (r<4)%nat -> nth (3+r) (snd (a (num (e k))) (inv4 xi) (duree (mm (num (e k))))) 0 = pt (mF' (mm (num (e k)))) (inv4 (X k)) r).
   { apply O4; auto. intros j Hj. specialize (Q (3-j)%nat ltac:(lia)). replace (3-(3-j))%nat with j in Q by lia. rewrite Q. unfold pj,inv4. destruct (Nat.ltb_spec j 2),(Nat.ltb_spec (3-j) 2); try lia; reflexivity. }
   intros r Hr. now rewrite E0,E1.
 - destruct (O3 _ Bk) as [D E0]. split; [exact D|]. pose proof (proj1 (O4 _ _ Bk Bk') Q) as E1. intros r Hr. now rewrite E0,E1. Qed.
(* les instants *)
Definition laps (e:arete) := lap (Wk e) (Tk e).
Fixpoint haut (e:Z->arete) (E0:R) (n:nat) := match n with O => E0 | S n => haut e E0 n+laps (e (Z.of_nat n)) end.
Fixpoint bas (e:Z->arete) (E0:R) (n:nat) := match n with O => E0 | S n' => bas e E0 n'-laps (e (-Z.of_nat n)%Z) end.
Definition tp (e:Z->arete) (E0:R) (k:Z) := if Z_lt_dec k 0 then bas e E0 (Z.to_nat (-k)) else haut e E0 (Z.to_nat k).
Lemma tp0 e E0 : tp e E0 0%Z = E0. Proof. reflexivity. Qed.
Lemma tp_s e E0 k : tp e E0 (k+1)%Z = tp e E0 k+laps (e k).
Proof. unfold tp. destruct (Z_lt_dec (k+1) 0) as [A|A],(Z_lt_dec k 0) as [B|B]; try lia.
 - replace (Z.to_nat (-k)) with (S (Z.to_nat (-(k+1)))) by lia. cbn [bas]. replace (-Z.of_nat (S (Z.to_nat (-(k+1)))))%Z with k by lia. ring.
 - assert (k = -1)%Z by lia. subst k. change (Z.to_nat (-1+1)) with 0%nat. change (Z.to_nat (- -1)) with 1%nat. cbn [bas haut]. change (-Z.of_nat 1)%Z with (-1)%Z. ring.
 - replace (Z.to_nat (k+1)) with (S (Z.to_nat k)) by lia. cbn [haut]. now rewrite Z2Nat.id by lia. Qed.
Definition deb (e:arete) := debph (ret e) (Ik e) (Wk e) (Tk e). Definition finp (e:arete) := finph (ret e) (Ik e) (Wk e) (Tk e).
Definition rythme (e:Z->arete) := forall k, meme (finp (e k)) (deb (e (k+1)%Z)).
Lemma meme_tr x y z : meme x y -> meme y z -> meme x z. Proof. intros [A B] [C D]. split; congruence. Qed.
Lemma meme_sy x y : meme x y -> meme y x. Proof. intros [A B]. split; congruence. Qed.
Lemma tp_ph e E0 : meme E0 (deb (e 0%Z)) -> rythme e -> forall k, meme (tp e E0 k) (deb (e k)).
Proof. intros H0 HR. assert (A: forall n, meme (tp e E0 (Z.of_nat n)) (deb (e (Z.of_nat n)))).
 { induction n. exact H0. replace (Z.of_nat (S n)) with (Z.of_nat n+1)%Z by lia. rewrite tp_s. eapply meme_tr; [|apply HR]. unfold finp. rewrite <- lap_fin. now apply meme_plus. }
 assert (B: forall n, meme (tp e E0 (-Z.of_nat n)%Z) (deb (e (-Z.of_nat n)%Z))).
 { induction n. exact H0. set (k:=(-Z.of_nat (S n))%Z). assert (K: (k+1 = -Z.of_nat n)%Z) by (unfold k; lia). rewrite <- K in IHn. rewrite tp_s in IHn. pose proof (meme_tr _ _ _ IHn (meme_sy _ _ (HR k))) as M. unfold finp in M. rewrite <- lap_fin in M. apply (meme_plus _ _ (-laps (e k))) in M. unfold laps in M. replace (tp e E0 k+lap (Wk (e k)) (Tk (e k))+-lap (Wk (e k)) (Tk (e k))) with (tp e E0 k) in M by ring.
   replace (debph (ret (e k)) (Ik (e k)) (Wk (e k)) (Tk (e k))+lap (Wk (e k)) (Tk (e k))+-lap (Wk (e k)) (Tk (e k))) with (deb (e k)) in M by (unfold deb; ring). exact M. }
 intro k. destruct (Z_lt_dec k 0). replace k with (-Z.of_nat (Z.to_nat (-k)))%Z by lia. apply B. replace k with (Z.of_nat (Z.to_nat k)) by lia. apply A. Qed.
Lemma pluspetit : (forall i, (i<length l)%nat -> 0<duree (mm i)) -> exists de, 0<de /\ forall i, (i<length l)%nat -> de<=lap (vr (mW (mm i))) (duree (mm i)).
Proof. intro H. assert (P: forall i, (i<length l)%nat -> 0<lap (vr (mW (mm i))) (duree (mm i))). { intros i Hi. unfold lap. pose proof (atan_increasing (vr (mW (mm i))) (vr (mW (mm i))+duree (mm i)) ltac:(pose proof (H i Hi); lra)). lra. } clear H. generalize (length l) P. intro n. clear P. induction n; intro P. exists 1. split; [lra|]. intros i Hi. lia.
 destruct IHn as [d [D1 D2]]. intros i Hi. apply P. lia. exists (Rmin d (lap (vr (mW (mm n))) (duree (mm n)))). split. apply Rmin_pos; auto. intros i Hi. destruct (Nat.eq_dec i n) as [->|Q]. apply Rmin_r. eapply Rle_trans; [apply Rmin_l|]. apply D2. lia. Qed.
Definition signes_ (e:Z->arete) := forall k, un (sx (e k)) /\ un (sy (e k)).
Definition morck e J X E0 k := morc (zk e J X k) (sx (e k)) (sy (e k)) (ret (e k)) (Wk (e k)) (Tk (e k)) (tp e E0 k).
Lemma morck_ok e J X E0 : regle e J -> suivi e J X -> signes_ e -> rythme e -> meme E0 (deb (e 0%Z)) -> (forall i, (i<length l)%nat -> 0<duree (mm i)) -> forall k,
 (exists dl, 0<dl /\ forall E, tp e E0 k-dl<E<tp e E0 (k+1)%Z+dl -> vrai (morck e J X E0 k) E) /\ forall r, (r<4)%nat -> morck e J X E0 k (tp e E0 k) r = debut l (e k) (X k) r /\ morck e J X E0 k (tp e E0 (k+1)%Z) r = fin l (e k) (fois (J k) (X (k+1)%Z)) r.
Proof. intros H S SS HR H0 HT k. destruct (bouts e J X k H S) as [D B]. destruct (SS k) as [S1 S2]. destruct (H k) as [Hn _]. pose proof (HT _ Hn) as T0. pose proof (tp_ph e E0 H0 HR k) as PH.
 destruct (morceau (zk e J X k) (sx (e k)) (sy (e k)) (ret (e k)) (Ik (e k)) (Wk (e k)) (Tk (e k)) (tp e E0 k) S1 S2 (Rlt_le _ _ T0) PH D) as (A1&A2&A3). rewrite tp_s. split. exact A1. intros r Hr. destruct (B r Hr) as [B1 B2]. unfold morck,laps. rewrite A2,A3,sgn_signe by exact Hr. split; assumption. Qed.
Theorem vie e J X E0 : regle e J -> chemin l e J -> suivi e J X -> signes_ e -> rythme e -> meme E0 (deb (e 0%Z)) -> (forall i, (i<length l)%nat -> 0<duree (mm i)) ->
 exists q, etoile q /\ forall k r, (r<4)%nat -> q (tp e E0 k) r = debut l (e k) (X k) r.
Proof. intros H HC S SS HR H0 HT. pose proof (morck_ok e J X E0 H S SS HR H0 HT) as M. destruct (pluspetit HT) as [de [D1 D2]].
 assert (DS: forall k, tp e E0 k+de<=tp e E0 (k+1)%Z). { intro k. rewrite tp_s. destruct (H k) as [Hn _]. pose proof (D2 _ Hn). unfold laps,Wk,Tk. lra. }
 assert (RC: forall k r, (r<4)%nat -> morck e J X E0 k (tp e E0 (k+1)%Z) r = morck e J X E0 (k+1)%Z (tp e E0 (k+1)%Z) r). { intros k r Hr. destruct (M k) as [_ M1]. destruct (M (k+1)%Z) as [_ M2]. rewrite (proj2 (M1 r Hr)),(proj1 (M2 r Hr)). destruct (HC k) as (_&HJ&R). rewrite R by exact Hr. unfold debut. f_equal. destruct (ret (e (k+1)%Z)); apply pt_ext; intros i Hi; unfold inv4,fois; apply pm_2; auto; lia. }
 exists (col (morck e J X E0) (tp e E0) de). split.
 - intro E. unfold vrai. apply (col_ok champ libre (morck e J X E0) (tp e E0) de D1 DS champ_ext); [|exact RC]. intro k. destruct (M k) as [[dl [Q1 Q2]] _]. exists dl. split; [exact Q1|]. intros t Ht. apply (Q2 t Ht).
 - intros k r Hr. rewrite (col_eq (morck e J X E0) (tp e E0) de D1 DS RC k) by (auto; pose proof (DS k); lra). apply (proj1 (proj2 (M k) r Hr)). Qed.
End Avec.
End Vie.
