(* Reciproque pour un chemin parcouru a l'endroit ; chemins qui coincident dans le passe ; controles sur les entiers. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool. From Bignums Require Import BigZ. From Coquelicot Require Import Coquelicot.
Require Import Num Suite Reste Prog Pentes Calc CalcOk CalcOk2 Cartes Etape Etape2 Etape3 Lien LienOk LienOk2 LienOk3 Controle ControleOk ControleOk2 Cones Cones2 Phys Passage Passage2 Passage3 Passage5 Passage6 Noeuds Chaine Chemins Colle Etoile Unique Morceau Vie.
Import ListNotations. Open Scope R_scope.
Section Ret.
Variables (l:list maillon) (kb:BigZ.t). Hypothesis HK:(0<=zz kb)%Z. Notation ro := (rho kb).
Variables (a:nat->(nat->(nat->R)->(nat->R)->R)*((nat->R)->R->list R)) (HO:outil l kb a).
Hypothesis HT:forall i, (i<length l)%nat -> 0<duree (mm l i).
Theorem retour e J Y E0 q : regle l e J -> chemin l e J -> signes_ e -> rythme l e -> meme E0 (deb l (e 0%Z)) -> (forall k, ret (e k) = false) -> (forall k, bx ro (Y k)) -> etoile q ->
 (forall k r, (r<4)%nat -> q (tp l e E0 k) r = debut l (e k) (Y k) r) -> suivi kb a e J Y.
Proof. intros H HC SS HR H0 RF B Q HQ. split; [exact B|]. intros k i Hi. destruct (H k) as [Hn HJ]. pose proof (HO _ Hn) as [_ _ O3 O4]. destruct (SS k) as [S1 S2]. pose proof (HT _ Hn) as T0. pose proof (tp_ph l e E0 H0 HR k) as PH.
 pose proof (fois_bx kb _ _ HJ (B (k+1)%Z)) as Bk'. set (xi:=fois (J k) (Y (k+1)%Z)) in *. set (z:=snd (a (num (e k))) (Y k)). destruct (O3 _ (B k)) as [D ZE0]. fold z in D,ZE0. pose proof (RF k) as Rk.
 destruct (morceau z (sx (e k)) (sy (e k)) (ret (e k)) (Ik l (e k)) (Wk l (e k)) (Tk l (e k)) (tp l e E0 k) S1 S2 (Rlt_le _ _ T0) PH D) as ([dl [D1 D2]]&A2&A3). change (lap (Wk l (e k)) (Tk l (e k))) with (laps l (e k)) in *. rewrite <- tp_s in A3,D2.
 set (m:=morc z (sx (e k)) (sy (e k)) (ret (e k)) (Wk l (e k)) (Tk l (e k)) (tp l e E0 k)) in *. assert (L: tp l e E0 k<=tp l e E0 (k+1)%Z). { rewrite tp_s. unfold laps,lap. pose proof (atan_increasing (Wk l (e k)) (Wk l (e k)+Tk l (e k)) ltac:(unfold Tk; lra)). lra. }
 assert (E1: forall r, (r<4)%nat -> q (tp l e E0 (k+1)%Z) r = m (tp l e E0 (k+1)%Z) r).
 { intros r Hr. apply (unic (tp l e E0 k) (tp l e E0 (k+1)%Z) q m); auto; try lra. intros t _. apply Q. intros t Ht. apply D2. lra. intros r' Hr'. rewrite A2,HQ,sgn_signe,Rk by auto. rewrite ZE0 by auto. unfold debut,lien_. rewrite Rk. reflexivity. }
 assert (E2: forall r, (r<4)%nat -> nth (3+r) (z (duree (mm l (num (e k))))) 0 = pt (mF' (mm l (num (e k)))) xi r).
 { intros r Hr. pose proof (E1 r Hr) as K. rewrite A3,HQ,sgn_signe,Rk in K by auto. destruct (HC k) as (_&_&R). specialize (R xi r Hr). unfold fin,lien_ in R. rewrite Rk in R.
   assert (X: debut l (e (k+1)%Z) (fois (J k) xi) r = debut l (e (k+1)%Z) (Y (k+1)%Z) r). { unfold debut. f_equal. destruct (ret (e (k+1)%Z)); apply pt_ext; intros j Hj; unfold xi,inv4,fois; apply pm_2; auto; lia. }
   rewrite X,K in R. assert (N: signe (e k) r<>0). { unfold signe. rewrite Rk. destruct S1 as [-> | ->],S2 as [-> | ->]; destruct r as [|[|[|r]]]; lra. } apply Rmult_eq_reg_l in R; auto. }
 pose proof (proj2 (O4 _ _ (B k) Bk') E2) as F. unfold NN,N0. rewrite Rk. fold xi. unfold pj in *. specialize (F i Hi). destruct (Nat.ltb i 2). exact F. rewrite F. unfold xi,fois. now apply pm_2. Qed.
(* deux chemins qui ont les memes liens et les memes raccords avant l'instant k0 *)
Lemma queue e J e' J' X Y k0 : regle l e J -> regle l e' J' -> suivi kb a e J X -> suivi kb a e' J' Y -> (forall k, (k<k0)%Z -> num (e k) = num (e' k) /\ ret (e k) = ret (e' k) /\ forall i, J k i = J' k i) ->
 forall n k, (k<=k0-Z.of_nat n)%Z -> pres ((63/64)^n*(2*ro)) (X k) (Y k).
Proof. intros H H' [B F] [B' F'] S. pose proof (ro0 kb HK) as R0. assert (EN: forall k i x xi, (k<k0)%Z -> (i<4)%nat -> NN a e J k i x xi = NN a e' J' k i x xi).
 { intros k i x xi Hk Hi. destruct (S k Hk) as (S1&S2&S3). unfold NN,N0. rewrite S1,S2. assert (Q: fois (J k) xi = fois (J' k) xi) by (apply FunctionalExtensionality.functional_extensionality; intro j; unfold fois; now rewrite S3). rewrite Q,(S3 i). reflexivity. }
 induction n; intros k Hk i Hi. cbn [pow]. rewrite Rmult_1_l. eapply Rle_trans. apply Rabs_triang. rewrite Rabs_Ropp. pose proof (B k i Hi). pose proof (B' k i Hi). lra.
 cbn [pow]. rewrite Rmult_assoc. destruct (Nat.ltb i 2) eqn:Q.
 - pose proof (F k i Hi) as K. pose proof (F' k i Hi) as K'. unfold pj in K,K'. rewrite Q in K,K'. rewrite <- K,<- K',EN by (auto; lia). apply (cl _ _ _ (NN_contr l kb a HO e' J' H' k)); auto; apply IHn; lia.
 - pose proof (F (k-1)%Z i Hi) as K. pose proof (F' (k-1)%Z i Hi) as K'. unfold pj in K,K'. rewrite Q in K,K'. replace (k-1+1)%Z with k in K,K' by lia. rewrite <- K,<- K',EN by (auto; lia). apply (cl _ _ _ (NN_contr l kb a HO e' J' H' (k-1)%Z)); auto; apply IHn; lia. Qed.
(* un chemin palindrome : la solution est la meme dans les deux sens *)
Lemma miroir e J X : regle l e J -> suivi kb a e J X -> (forall k, num (e k) = num (e (-1-k)%Z) /\ ret (e k) = negb (ret (e (-1-k)%Z))) -> (forall k i, (i<4)%nat -> J k i = J (-2-k)%Z (3-i)%nat) ->
 forall k i, (i<4)%nat -> X k i = J (-1-k)%Z (3-i)%nat*X (-k)%Z (3-i)%nat.
Proof. intros H S He HJ. pose proof S as S'. destruct S' as [B F]. set (Y:=fun k => inv4 (fois (J (-1-k)%Z) (X (-k)%Z))). assert (PJ: forall k, pm (J k)) by (intro k; apply H).
 assert (SY: suivi kb a e J Y). { split. intro k. unfold Y. apply inv4_bx. now apply fois_bx. intros k i Hi. destruct (He k) as [He1 He2].
   assert (V: fois (J k) (Y (k+1)%Z) = inv4 (X (-1-k)%Z) \/ True) by now right. clear V.
   assert (V: forall j, (j<4)%nat -> fois (J k) (Y (k+1)%Z) j = inv4 (X (-1-k)%Z) j). { intros j Hj. unfold fois,Y,inv4,fois. replace (-1-(k+1))%Z with (-2-k)%Z by lia. replace (-(k+1))%Z with (-1-k)%Z by lia. rewrite (HJ k j Hj). apply pm_2; [apply PJ|lia]. }
   assert (V': forall j, (j<4)%nat -> inv4 (Y k) j = fois (J (-1-k)%Z) (X (-k)%Z) j). { intros j Hj. unfold Y,inv4. f_equal; lia. }
   (* le lien k, parcouru dans un sens, est le lien -1-k parcouru dans l'autre *)
   assert (M: forall j x x' y y', (j<4)%nat -> bx ro x -> bx ro x' -> (forall i, (i<4)%nat -> x i = y i) -> (forall i, (i<4)%nat -> x' i = y' i) -> bx ro y -> bx ro y' -> forall u, (u<length l)%nat -> fst (a u) j x x' = fst (a u) j y y').
   { intros j x x' y y' Hj Bx Bx' E1 E2 By By' u Hu. apply cond_eq. intros eps He'. pose proof (o1 _ _ _ _ (HO u Hu)) as C. eapply Rle_lt_trans. apply (cl _ _ _ C j x y x' y' 0); auto. intros t Ht. rewrite E1,Rminus_diag_eq,Rabs_R0 by auto. lra. intros t Ht. rewrite E2,Rminus_diag_eq,Rabs_R0 by auto. lra. lra. }
   pose proof (F (-1-k)%Z) as G. destruct (H k) as [Hn HJk]. destruct (H (-1-k)%Z) as [Hn' HJk'].
   assert (B1: bx ro (fois (J (-1-k)%Z) (X (-k)%Z))) by (now apply fois_bx). assert (B2: bx ro (inv4 (X (-1-k)%Z))) by (now apply inv4_bx).
   assert (B3: bx ro (Y k)) by (unfold Y; now apply inv4_bx). assert (B4: bx ro (Y (k+1)%Z)) by (unfold Y; apply inv4_bx; now apply fois_bx). assert (B5: bx ro (fois (J k) (Y (k+1)%Z))) by (now apply fois_bx).
   assert (T: forall j, (j<4)%nat -> N0 a (e k) j (Y k) (fois (J k) (Y (k+1)%Z)) = pj j (Y k) (fois (J k) (Y (k+1)%Z))).
   { intros j Hj. pose proof (G (3-j)%nat ltac:(lia)) as K. replace (-1-k+1)%Z with (-k)%Z in K by lia. assert (K1: N0 a (e (-1-k)%Z) (3-j)%nat (X (-1-k)%Z) (fois (J (-1-k)%Z) (X (-k)%Z)) = pj (3-j)%nat (X (-1-k)%Z) (fois (J (-1-k)%Z) (X (-k)%Z))).
     { unfold NN,pj in K. unfold pj. destruct (Nat.ltb (3-j) 2); auto. unfold fois at 2. rewrite <- K. rewrite pm_2; auto. lia. }
     unfold N0 in *. rewrite He1,He2. destruct (ret (e (-1-k)%Z)); cbn [negb].
     - rewrite (M j (Y k) (fois (J k) (Y (k+1)%Z)) (inv4 (fois (J (-1-k)%Z) (X (-k)%Z))) (inv4 (X (-1-k)%Z))); auto; try (now apply inv4_bx). replace (3-(3-j))%nat with j in K1 by lia. rewrite K1. unfold pj. destruct (Nat.ltb_spec (3-j) 2),(Nat.ltb_spec j 2); try lia. rewrite V by auto. reflexivity. reflexivity.
     - rewrite (M (3-j)%nat (inv4 (fois (J k) (Y (k+1)%Z))) (inv4 (Y k)) (X (-1-k)%Z) (fois (J (-1-k)%Z) (X (-k)%Z))); auto; try lia; try (now apply inv4_bx). rewrite K1. unfold pj. destruct (Nat.ltb_spec (3-j) 2),(Nat.ltb_spec j 2); try lia. rewrite V by auto. reflexivity. reflexivity. intros t Ht. unfold inv4 at 1. rewrite V by lia. apply inv4_2. exact Ht. }
   unfold NN. specialize (T i Hi). unfold pj in *. destruct (Nat.ltb i 2). exact T. rewrite T. unfold fois. apply pm_2; auto. }
 intros k i Hi. rewrite (suivi_un l kb HK a HO e J X Y H S SY k i Hi). reflexivity. Qed.
End Ret.
