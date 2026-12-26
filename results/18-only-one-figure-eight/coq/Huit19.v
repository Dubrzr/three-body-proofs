(* Un arbre de coupes prouve que des rectangles recouvrent tout le domaine des departs, sauf la petite boite. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool. From Bignums Require Import BigN BigZ. From Coquelicot Require Import Coquelicot.
Require Import Huit5 Huit6 Huit7 Huit8 Num Gen1 Gen2 Gen3 Gen4 Gen5 Prog Champ Poly Poly2 Pas Flot ProgH Huit1 Huit3 Huit4 Huit9 Huit10 Huit14 Huit17 Net. Require Statement9. Import ListNotations. Open Scope R_scope.
Section A.
Variable bo:rect.
Definition u16 := IZR (2^16).
Definition dansR (r:rect) (p la:R) := let '(P,DP,L,DL) := r in Rabs (p*u16-IZR P)<=IZR DP /\ Rabs (la*u16-IZR L)<=IZR DL.
Lemma demi x c d : Rabs (x-IZR c)<=IZR (2*d) -> Rabs (x-IZR (c-d))<=IZR d \/ Rabs (x-IZR (c+d))<=IZR d.
Proof. rewrite mult_IZR,minus_IZR,plus_IZR. intro H. apply Rabs_le_between in H. destruct (Rle_dec x (IZR c)); [left|right]; apply Rabs_le; lra. Qed.
Theorem couvre_ok t : forall r L p la, feuilles bo t r = Some L -> dansR r p la -> 3*(p*p+la)<5/2 -> (exists r', In r' L /\ dansR r' p la) \/ dansR bo p la.
Proof. induction t as [| | |a IHa b IHb|a IHa b IHb]; intros [[[P DP] LL] DL] L p la E D Hd; cbn [feuilles] in E.
 - injection E as <-. left. exists (P,DP,LL,DL). split. now left. exact D.
 - destruct (dehorsZ (P,DP,LL,DL)) eqn:Q; [|discriminate]. exfalso. unfold dehorsZ in Q. apply andb_true_iff in Q as [Q1 Q2]. apply Z.leb_le in Q1,Q2. apply IZR_le in Q1,Q2. rewrite !mult_IZR,!plus_IZR,!mult_IZR,!minus_IZR in Q2. rewrite minus_IZR in Q1. change (IZR (2^32)) with (u16*u16) in Q2 || (replace (IZR (2^32)) with (u16*u16) in Q2 by (unfold u16; rewrite <- mult_IZR; reflexivity)). change (IZR (2^16)) with u16 in Q2.
   destruct D as [D1 D2]. apply Rabs_le_between in D1,D2. assert (u0: 0<u16) by (unfold u16; now apply IZR_lt). remember (IZR P-IZR DP) as x eqn:Ex. remember (IZR LL-IZR DL) as w eqn:Ew. assert (x*x<=p*u16*(p*u16)) by (apply Rmult_le_compat; lra). assert (w*u16<=la*u16*u16) by (apply Rmult_le_compat_r; lra). assert (3*(p*p+la)*(u16*u16)<5/2*(u16*u16)) by (apply Rmult_lt_compat_r; [now apply Rmult_lt_0_compat|exact Hd]). lra.
 - destruct (dans_bo bo (P,DP,LL,DL)) eqn:Q; [|discriminate]. right. unfold dans_bo in Q. destruct bo as [[[P' DP'] L'] DL']. apply andb_true_iff in Q as [Q Q4]. apply andb_true_iff in Q as [Q Q3]. apply andb_true_iff in Q as [Q1 Q2]. apply Z.leb_le in Q1,Q2,Q3,Q4. apply IZR_le in Q1,Q2,Q3,Q4. rewrite !minus_IZR in Q1,Q3. rewrite !plus_IZR in Q2,Q4. destruct D as [D1 D2]. apply Rabs_le_between in D1,D2. split; apply Rabs_le; lra.
 - destruct (Z.eqb DP (2*(DP/2))) eqn:Z0; [|discriminate]. apply Z.eqb_eq in Z0. set (d := (DP/2)%Z) in *. destruct (feuilles bo a (P-d,d,LL,DL)%Z) as [x|] eqn:Ea; [|discriminate]. destruct (feuilles bo b (P+d,d,LL,DL)%Z) as [y|] eqn:Eb; [|discriminate]. injection E as <-. destruct D as [D1 D2]. rewrite Z0 in D1. destruct (demi _ _ _ D1) as [G|G].
   + destruct (IHa _ _ p la Ea (conj G D2) Hd) as [[r' [I1 I2]]|I]; auto. left. exists r'. split; auto. apply in_or_app. auto.
   + destruct (IHb _ _ p la Eb (conj G D2) Hd) as [[r' [I1 I2]]|I]; auto. left. exists r'. split; auto. apply in_or_app. auto.
 - destruct (Z.eqb DL (2*(DL/2))) eqn:Z0; [|discriminate]. apply Z.eqb_eq in Z0. set (d := (DL/2)%Z) in *. destruct (feuilles bo a (P,DP,LL-d,d)%Z) as [x|] eqn:Ea; [|discriminate]. destruct (feuilles bo b (P,DP,LL+d,d)%Z) as [y|] eqn:Eb; [|discriminate]. injection E as <-. destruct D as [D1 D2]. rewrite Z0 in D2. destruct (demi _ _ _ D2) as [G|G].
   + destruct (IHa _ _ p la Ea (conj D1 G) Hd) as [[r' [I1 I2]]|I]; auto. left. exists r'. split; auto. apply in_or_app. auto.
   + destruct (IHb _ _ p la Eb (conj D1 G) Hd) as [[r' [I1 I2]]|I]; auto. left. exists r'. split; auto. apply in_or_app. auto. Qed.
End A.
Lemma net_ok x : net x = true -> iz x = IZR (a16 x)*(Poly.u1/u16).
Proof. intro H. unfold net in H. apply Z.eqb_eq in H. rewrite H at 1. rewrite mult_IZR. assert (E: Poly.u1/u16 = IZR (2^40)). { unfold u16. replace Poly.u1 with (IZR (2^16)*IZR (2^40)) by (rewrite <- mult_IZR; vm_compute; reflexivity). field. apply not_0_IZR. discriminate. } rewrite E. ring. Qed.
Lemma pos_dans x c d : net c = true -> net d = true -> (0<a16 d)%Z -> Rabs (x*u16-IZR (a16 c))<=IZR (a16 d) -> exists u, Rabs u<=1 /\ x = (iz c+iz d*u)/Poly.u1.
Proof. intros Hc Hd d0 H. apply net_ok in Hc,Hd. apply IZR_lt in d0. pose proof u1p as Up. assert (u0: 0<u16) by (unfold u16; now apply IZR_lt). exists ((x*u16-IZR (a16 c))/IZR (a16 d)). split. unfold Rdiv. rewrite Rabs_mult,(Rabs_right (/IZR (a16 d))) by (apply Rle_ge,Rlt_le; now apply Rinv_0_lt_compat). apply (Rmult_le_reg_r (IZR (a16 d))); auto. rewrite Rmult_assoc,Rinv_l; lra. rewrite Hc,Hd. field. repeat split; lra. Qed.
Lemma eqr_ok a b : eqr a b = true -> a = b. Proof. destruct a as [[[p dp] l] dl]. destruct b as [[[P DP] L] DL]. unfold eqr. intro H. apply andb_true_iff in H as [H h4]. apply andb_true_iff in H as [H h3]. apply andb_true_iff in H as [h1 h2]. apply Z.eqb_eq in h1,h2,h3,h4. now subst. Qed.
Theorem partout m A B T (bk:boi) (L:list cas) t : Statement9.eight_arc m A B T -> 0<=pA m -> netb bk = true -> forallb netc L = true -> forallb essai L = true -> couvert bk t (map rcas L) = true -> dans_boite bk (pA m) (qA m*qA m).
Proof. intros H p0 Nb Nc Es Cv. unfold couvert in Cv. destruct (feuilles (rboi bk) t toutZ) as [R|] eqn:F; [|discriminate]. pose proof (ar_dom m A B T H) as Hd. set (p := pA m) in *. set (la := qA m*qA m) in *. assert (l0: 0<=la) by (unfold la; pose proof (Rle_0_sqr (qA m)) as Q; exact Q).
 assert (D: dansR toutZ p la). { assert (p<1) by nra. assert (la<1) by nra. unfold toutZ,dansR,u16. replace (IZR (2^16)) with (2*IZR (2^15)) by (rewrite <- mult_IZR; f_equal). assert (0<IZR (2^15)) by (now apply IZR_lt). set (w := IZR (2^15)) in *. split; apply Rabs_le; nra. }
 destruct (couvre_ok (rboi bk) t _ _ p la F D Hd) as [[r [I D']]|D'].
 - exfalso. rewrite forallb_forall in Cv. specialize (Cv r I). apply existsb_exists in Cv as [r' [I' Er]]. apply eqr_ok in Er. subst r'. apply in_map_iff in I' as [k [<- Ik]]. rewrite forallb_forall in Nc,Es. specialize (Nc k Ik). specialize (Es k Ik). apply (case_vide m A B T k H Es). unfold netc in Nc. apply andb_true_iff in Nc as [Nc n6]. apply andb_true_iff in Nc as [Nc n5]. apply andb_true_iff in Nc as [Nc n4]. apply andb_true_iff in Nc as [Nc n3]. apply andb_true_iff in Nc as [n1 n2]. apply Z.ltb_lt in n5,n6. destruct D' as [D1 D2].
   destruct (pos_dans p _ _ n1 n2 n5 D1) as [u [Hu Eu]]. destruct (pos_dans la _ _ n3 n4 n6 D2) as [v [Hv Ev]]. exists u,v. auto.
 - clear Nc. unfold netb in Nb. apply andb_true_iff in Nb as [Nc n6]. apply andb_true_iff in Nc as [Nc n5]. apply andb_true_iff in Nc as [Nc n4]. apply andb_true_iff in Nc as [Nc n3]. apply andb_true_iff in Nc as [n1 n2]. apply Z.ltb_lt in n5,n6. destruct D' as [D1 D2].
   destruct (pos_dans p _ _ n1 n2 n5 D1) as [u [Hu Eu]]. destruct (pos_dans la _ _ n3 n4 n6 D2) as [v [Hv Ev]]. exists u,v. unfold pk,lk. auto. Qed.
