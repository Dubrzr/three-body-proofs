(* Tout chemin infini dans le reseau est suivi par une solution et une seule. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool. From Bignums Require Import BigZ. From Coquelicot Require Import Coquelicot.
Require Import Num Suite Reste Prog Pentes Calc CalcOk CalcOk2 Cartes Etape Etape2 Etape3 Lien LienOk LienOk2 LienOk3 Controle ControleOk ControleOk2 Cones Cones2 Phys Passage Passage2 Passage3 Passage5 Passage6 Noeuds Chaine.
Import ListNotations. Open Scope R_scope.
(* une arete : un lien, ou son image par une symetrie ; sx, sy = +-1 : signes sur les axes ; ret : lien parcouru a l'envers *)
Section L.
Variable (l:list maillon).
Definition nul := Ma true 0%bigZ (Simple []) (Rep [] []) (Rep [] []) [].
Record arete := Ar { num:nat; sx:R; sy:R; ret:bool }.   (* num : rang du lien dans la liste l *)
Definition lien_ (e:arete) := nth (num e) l nul.
Definition signe (e:arete) (r:nat) : R := (match r with 0%nat | 2%nat => sx e | _ => sy e end)*(if ret e then match r with 0%nat | 1%nat => 1 | _ => -1 end else 1).
Definition debut (e:arete) (x:nat->R) (r:nat) : R := signe e r*(if ret e then pt (mF' (lien_ e)) (inv4 x) r else pt (mF (lien_ e)) x r).
Definition fin (e:arete) (x:nat->R) (r:nat) : R := signe e r*(if ret e then pt (mF (lien_ e)) (inv4 x) r else pt (mF' (lien_ e)) x r).
Definition etat (z:R->list R) (t:R) (r:nat) := nth (3+r) (z t) 0.
(* l'etat p est mene a l'etat q par la solution qui suit l'arete e *)
Definition mene (e:arete) (p q:nat->R) : Prop := exists z:R->list R, (exists dl, 0<dl /\ forall t, -dl<t<duree (lien_ e)+dl -> newton (mI (lien_ e)) (vr (mW (lien_ e))) z t) /\
 forall r, (r<4)%nat -> p r = signe e r*etat z (if ret e then duree (lien_ e) else 0) r /\ q r = signe e r*etat z (if ret e then 0 else duree (lien_ e)) r.
Definition pm (J:nat->R) := forall i, (i<4)%nat -> J i = 1 \/ J i = -1.
Definition fois (J x:nat->R) (i:nat) := J i*x i.
Section S.
Variables (kb:BigZ.t). Hypothesis HK:(0<=zz kb)%Z. Notation ro := (rho kb). Notation boite := (boite kb 4).
Lemma boite_bx x : boite x <-> bx ro x. Proof. split; intros H i Hi; specialize (H i Hi). now apply Rabs_le. now apply Rabs_le_between. Qed.
Lemma inv4_bx x : bx ro x -> bx ro (inv4 x). Proof. intros H i Hi. apply H. lia. Qed.
Lemma inv4_2 x i : (i<4)%nat -> inv4 (inv4 x) i = x i. Proof. intro Hi. unfold inv4. f_equal. lia. Qed.
Lemma pt_ext F x y r : (forall i, (i<4)%nat -> x i = y i) -> pt F x r = pt F y r. Proof. intro H. unfold pt. now rewrite !H by lia. Qed.
(* l'application contractante d'un lien, dans les deux sens *)
Lemma direct m : bon kb m -> exists N, contr ro (63/64) N /\ forall x xi, bx ro x -> bx ro xi -> (forall i, (i<4)%nat -> N i x xi = pj i x xi) ->
 exists z, (exists dl, 0<dl /\ forall t, -dl<t<duree m+dl -> newton (mI m) (vr (mW m)) z t) /\ forall r, (r<4)%nat -> etat z 0 r = pt (mF m) x r /\ etat z (duree m) r = pt (mF' m) xi r.
Proof. destruct m as [I W g F F' G]. intro B. unfold bon in B. destruct B as [f [(A1&A2&A3&A4) _]]. cbn [mI mW mF mF']. set (T:=duree (Ma I W g F F' G)) in *.
 exists (fun i x xi => pi_ i x xi-defaut G F' (f x T) xi i). split.
 - split. intros i x xi Hi Hx Hxi. eapply Rle_trans. apply A2; auto; now apply boite_bx. pose proof (ro0 kb HK). lra. intros i x x' xi xi' M Hi H1 H2 _ _ H3 H4. apply A3; auto; now apply boite_bx.
 - intros x xi Hx Hxi H. destruct (A1 x (proj2 (boite_bx x) Hx)) as [B1 [dl [D0 D1]]]. exists (f x). split. exists dl. auto. intros r Hr. split. now apply B1. unfold etat. apply A4 with (r:=r); auto. intros i Hi. specialize (H i Hi). unfold pj in H. unfold pi_ in H. destruct (Nat.ltb i 2); lra. Qed.
(* changer le signe de certaines coordonnees du noeud d'arrivee *)
Lemma pm_abs J i x : pm J -> (i<4)%nat -> Rabs (J i*x) = Rabs x. Proof. intros H Hi. destruct (H i Hi) as [-> | ->]; [now rewrite Rmult_1_l|]. rewrite Rabs_mult. replace (Rabs (-1)) with 1 by (rewrite Rabs_left; lra). ring. Qed.
Lemma pm_2 J i x : pm J -> (i<4)%nat -> J i*(J i*x) = x. Proof. intros H Hi. destruct (H i Hi) as [-> | ->]; ring. Qed.
Lemma signes N J : pm J -> contr ro (63/64) N -> contr ro (63/64) (fun i x xi => if Nat.ltb i 2 then N i x (fois J xi) else J i*N i x (fois J xi)).
Proof. intros HJ [C1 C2]. assert (BF: forall x, bx ro x -> bx ro (fois J x)) by (intros x H i Hi; unfold fois; rewrite pm_abs by auto; now apply H). assert (PF: forall x y M, pres M x y -> pres M (fois J x) (fois J y)) by (intros x y M H i Hi; unfold fois; rewrite <- Rmult_minus_distr_l,pm_abs by auto; now apply H). split.
 - intros i x xi Hi Hx Hxi. destruct (Nat.ltb i 2). apply C1; auto. rewrite pm_abs by auto. apply C1; auto.
 - intros i x x' xi xi' M Hi H1 H2 H3 H4 H5 H6. destruct (Nat.ltb i 2). apply C2; auto. rewrite <- Rmult_minus_distr_l,pm_abs by auto. apply C2; auto. Qed.
(* un chemin : l'arete k finit au noeud ou l'arete k+1 commence, au signe de certaines coordonnees pres *)
Definition chemin (e:Z->arete) (J:Z->nat->R) := forall k, (num (e k)<length l)%nat /\ pm (J k) /\ forall x r, (r<4)%nat -> fin (e k) x r = debut (e (k+1)%Z) (fois (J k) x) r.
Definition suit (e:arete) (N:nat->(nat->R)->(nat->R)->R) := contr ro (63/64) N /\ forall x xi, bx ro x -> bx ro xi -> (forall i, (i<4)%nat -> N i x xi = pj i x xi) -> mene e (debut e x) (fin e xi).
Lemma choix (P:nat->(nat->(nat->R)->(nat->R)->R)->Prop) n : (forall i, (i<n)%nat -> exists N, P i N) -> exists F, forall i, (i<n)%nat -> P i (F i).
Proof. induction n; intro H. exists (fun _ _ _ _ => 0). intros i Hi. lia. destruct IHn as [F HF]. intros i Hi. apply H. lia. destruct (H n ltac:(lia)) as [N HN]. exists (fun i => if Nat.eqb i n then N else F i). intros i Hi. destruct (Nat.eqb_spec i n) as [->|D]; auto. apply HF. lia. Qed.
Theorem existe e J : List.Forall (bon kb) l -> chemin e J -> exists X:Z->nat->R, (forall k, bx ro (X k)) /\ forall k, mene (e k) (debut (e k) (X k)) (debut (e (k+1)%Z) (X (k+1)%Z)).
Proof. intros TB H. rewrite List.Forall_forall in TB.
 (* une contraction par lien et par sens ; les signes sx, sy n'interviennent pas dans la contraction *)
 assert (C0: forall b:bool, exists F, forall i, (i<length l)%nat -> forall s1 s2, suit (Ar i s1 s2 b) (F i)).
 { intro b. apply (choix (fun i N => forall s1 s2, suit (Ar i s1 s2 b) N)). intros i Hi. assert (B: bon kb (nth i l nul)) by (apply TB,nth_In,Hi). destruct (direct _ B) as [N [C D]]. destruct b.
   - exists (fun i x xi => N (3-i)%nat (inv4 xi) (inv4 x)). intros s1 s2. destruct C as [C1 C2]. split.
     + split. intros j x xi Hj Hx Hxi. apply C1; [lia|now apply inv4_bx|now apply inv4_bx]. intros j x x' xi xi' M Hj H1 H2 H3 H4 H5 H6. apply C2; try lia; try (now apply inv4_bx); intros j' Hj'; unfold inv4; [apply H6|apply H5]; lia.
     + intros x xi Hx Hxi K. destruct (D (inv4 xi) (inv4 x) (inv4_bx _ Hxi) (inv4_bx _ Hx)) as [z [Z1 Z2]]. { intros j Hj. specialize (K (3-j)%nat ltac:(lia)). replace (3-(3-j))%nat with j in K by lia. rewrite K. unfold pj,inv4. destruct (Nat.ltb_spec j 2),(Nat.ltb_spec (3-j) 2); try lia; reflexivity. }
       exists z. split. exact Z1. intros r Hr. destruct (Z2 r Hr) as [Z3 Z4]. unfold debut,fin,lien_ in *. cbn [ret num] in *. split; [now rewrite <- Z4|now rewrite <- Z3].
   - exists N. intros s1 s2. split; auto. intros x xi Hx Hxi K. destruct (D x xi Hx Hxi K) as [z [Z1 Z2]]. exists z. split. exact Z1. intros r Hr. destruct (Z2 r Hr) as [Z3 Z4]. unfold debut,fin,lien_ in *. cbn [ret num] in *. split; [now rewrite <- Z3|now rewrite <- Z4]. }
 destruct (C0 true) as [F1 HF1]. destruct (C0 false) as [F0 HF0].
 set (N0:=fun k => if ret (e k) then F1 (num (e k)) else F0 (num (e k))). assert (S0: forall k, suit (e k) (N0 k)). { intro k. destruct (H k) as [Hn _]. unfold N0. destruct (e k) as [n0 a b r]. cbn [num ret] in *. destruct r; [apply HF1|apply HF0]; auto. }
 set (N:=fun k i x xi => if Nat.ltb i 2 then N0 k i x (fois (J k) xi) else J k i*N0 k i x (fois (J k) xi)).
 assert (CN: forall k, contr ro (63/64) (N k)). { intro k. destruct (H k) as (_&HJ&_). apply (signes (N0 k) (J k) HJ). apply S0. }
 pose proof (ro0 kb HK) as R0. destruct (chaine_existe ro (63/64) N ltac:(lra) ltac:(lra) CN) as [B FX]. set (X:=lim N) in *. exists X. split; [exact B|]. intro k. destruct (H k) as (_&HJ&R). destruct (S0 k) as [_ SU].
 assert (BF: bx ro (fois (J k) (X (k+1)%Z))) by (intros i Hi; unfold fois; rewrite pm_abs by auto; now apply B). destruct (SU (X k) (fois (J k) (X (k+1)%Z)) (B k) BF) as [z [Z1 Z2]].
 { intros i Hi. specialize (FX k i Hi). unfold N,pj in FX. unfold pj. destruct (Nat.ltb i 2). exact FX. unfold fois at 2. rewrite <- FX. now rewrite pm_2. }
 exists z. split; [exact Z1|]. intros r Hr. destruct (Z2 r Hr) as [Z3 Z4]. split; [exact Z3|]. rewrite <- Z4,R by auto. unfold debut. f_equal. destruct (ret (e (k+1)%Z)); apply pt_ext; intros i Hi; unfold inv4,fois; symmetry; apply pm_2; auto; lia. Qed.
End S.
(* controle, sur les entiers, que l'arete e se raccorde a l'arete e' avec les signes J *)
Definition si (a b:BigZ.t) (rv:bool) (r:nat) : BigZ.t := (match r with 0%nat | 2%nat => a | _ => b end*(if rv then match r with 0%nat | 1%nat => 1 | _ => -1 end else 1))%bigZ.
Definition cote (j:nat) (rv:bool) := if rv then (3-j)%nat else j.
Definition raccb (n:nat) (a b:BigZ.t) (rv:bool) (n':nat) (a' b':BigZ.t) (rv':bool) (J:nat->BigZ.t) : bool :=
 let F := if rv then mF (nth n l nul) else mF' (nth n l nul) in let F' := if rv' then mF' (nth n' l nul) else mF (nth n' l nul) in
 tout4 (fun r => eqz (si a b rv r*cc F r) (si a' b' rv' r*cc F' r) && tout4 (fun j => eqz (si a b rv r*bb F (cote j rv) r) (J j*(si a' b' rv' r*bb F' (cote j rv') r)))).
Definition arz n (a b:BigZ.t) rv := Ar n (IZR (zz a)) (IZR (zz b)) rv.
Lemma si_ok n a b rv r : (r<4)%nat -> IZR (zz (si a b rv r)) = signe (arz n a b rv) r.
Proof. intro Hr. unfold si,signe,arz. cbn [sx sy ret]. rewrite BigZ.spec_mul,mult_IZR. do 4 (destruct r as [|r]; [destruct rv; reflexivity|]). lia. Qed.
Theorem raccb_ok n a b rv n' a' b' rv' J : raccb n a b rv n' a' b' rv' J = true -> forall x r, (r<4)%nat -> fin (arz n a b rv) x r = debut (arz n' a' b' rv') (fois (fun j => IZR (zz (J j))) x) r.
Proof. intros H x r Hr. unfold raccb in H. cbv zeta in H. pose proof (tout4_ok _ H r Hr) as K. cbv beta in K. apply andb_prop in K. destruct K as [K0 K1]. apply eqz_ok,vrz in K0. rewrite !vr_mul in K0.
 set (F:=if rv then mF (nth n l nul) else mF' (nth n l nul)) in *. set (F':=if rv' then mF' (nth n' l nul) else mF (nth n' l nul)) in *.
 assert (B: forall j, (j<4)%nat -> vr (si a b rv r*bb F (cote j rv) r)%bigZ = vr (J j*(si a' b' rv' r*bb F' (cote j rv') r))%bigZ) by (intros j Hj; exact (vrz _ _ (eqz_ok _ _ (tout4_ok _ K1 j Hj)))). pose proof (B 0%nat ltac:(lia)) as B0. pose proof (B 1%nat ltac:(lia)) as B1. pose proof (B 2%nat ltac:(lia)) as B2. pose proof (B 3%nat ltac:(lia)) as B3. clear B K1 H. rewrite !vr_mul in B0,B1,B2,B3.
 rewrite (si_ok n),(si_ok n') in K0,B0,B1,B2,B3 by exact Hr. unfold fin,debut,lien_,arz in *. cbn [ret num] in *. replace (if rv then pt (mF (nth n l nul)) (inv4 x) r else pt (mF' (nth n l nul)) x r) with (pt F (if rv then inv4 x else x) r) by (unfold F; destruct rv; reflexivity). replace (if rv' then pt (mF' (nth n' l nul)) (inv4 (fois (fun j => IZR (zz (J j))) x)) r else pt (mF (nth n' l nul)) (fois (fun j => IZR (zz (J j))) x) r) with (pt F' (if rv' then inv4 (fois (fun j => IZR (zz (J j))) x) else fois (fun j => IZR (zz (J j))) x) r) by (unfold F'; destruct rv'; reflexivity). clearbody F F'. set (s:=signe _ r) in *. set (s':=signe (Ar n' _ _ _) r) in *.
 destruct rv,rv'; cbn [cote Nat.sub] in *; unfold pt,inv4,fois; cbn [Nat.sub]; change cC with cc; change cB with bb; rewrite (Rmult_plus_distr_l s),(Rmult_plus_distr_l s'),K0; f_equal; match goal with |- s*(?a0*?u0+?a1*?u1+?a2*?u2+?a3*?u3) = _ => transitivity (a0*(s*u0)+a1*(s*u1)+a2*(s*u2)+a3*(s*u3)); [ring|rewrite B0,B1,B2,B3; ring] end. Qed.
End L.
