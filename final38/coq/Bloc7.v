(* Depuis un etat du bloc : une solution qui en sort par une face, ou une solution qui y reste aussi longtemps qu'on veut. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool Classical. From Coquelicot Require Import Coquelicot.
Require Import Gen1 Gen2 Gen5 Prog Champ Flot Ech Loc Locok1 Bloc1 Bloc3 Bloc4 Bloc5 Bloc6 Exist. Require Ham. Import ListNotations. Open Scope R_scope.
Definition eq9 (x y:vec) := forall i, (i<9)%nat -> x i = y i.
Definition depuis (x:vec) (f:R->vec) (A B:R) := A<0 /\ 0<B /\ solB f A B /\ eq9 (f 0) x.
Lemma solB_inc f A B A' B' : A<=A' -> B'<=B -> solB f A B -> solB f A' B'. Proof. intros H K S t Ht. apply S. lra. Qed.
Lemma solB_dec f A B T : solB f A B -> solB (fun t => f (t-T)) (A+T) (B+T).
Proof. intros S t Ht i Hi. pose proof (S (t-T) ltac:(lra) i Hi) as D. eapply dval. apply (is_derive_comp (fun t => f t i) (fun t => t-T) t (F (f (t-T)) i) 1). exact D. eapply dval. apply dsub. apply (is_derive_id t). apply dcst. unfold one. simpl. ring. unfold scal. simpl. unfold mult. simpl. ring. Qed.
Lemma sol_solB f A B : solB f A B -> sol 9 p_base (oo o_base) (fun t i _ => f t i) A B.
Proof. intros S t Ht i s Hi. rewrite champ_base by auto. exact (S t Ht i Hi). Qed.
Lemma colleB f g T A B e : 0<e -> A<T<B -> solB f A (T+e) -> solB g (T-e) B -> eq9 (f T) (g T) -> solB (fun t => if Rle_dec t T then f t else g t) A B.
Proof. intros He HT Sf Sg E. pose proof (colle_sol 9 p_base (oo o_base) opB ooB _ _ T A B e He HT (sol_solB _ _ _ Sf) (sol_solB _ _ _ Sg) (fun i s Hi => E i Hi)) as K. apply (sol_comp _ _ _ false) in K. intros t Ht i Hi. pose proof (K t Ht i Hi) as D.
 apply (is_derive_ext (fun t => (if Rle_dec t T then fun i _ => f t i else fun i _ => g t i) i false)). intro u. destruct (Rle_dec u T); reflexivity. eapply dval. exact D. apply F_ext. intros k _. destruct (Rle_dec t T); reflexivity. Qed.
(* les coordonnees ne dependent que des neuf premieres composantes *)
Section Ex.
Variables x y : vec. Hypothesis E : eq9 x y.
Lemma mu_ext : mu_ x = mu_ y. Proof. unfold mu_. now rewrite !E by lia. Qed.
Lemma Nm_ext : eq9 (Nm x) (Nm y). Proof. intros i Hi. unfold Nm. rewrite mu_ext. cas i 9%nat; try lia; cbn [Sl]; rewrite ?E by lia; reflexivity. Qed.
Lemma bb_ext : bb x = bb y. Proof. unfold bb. now rewrite !E by lia. Qed.
Lemma yy_ext j : (j<3)%nat -> yy x j = yy y j. Proof. intro Hj. unfold yy,ob,uu. rewrite bb_ext. now rewrite !E by lia. Qed.
Lemma zc_ext j : (j<3)%nat -> zc x j = zc y j. Proof. intro Hj. unfold zc,ob,uu. rewrite bb_ext. now rewrite !E by lia. Qed.
Lemma zr3_ext : zr3 x = zr3 y. Proof. unfold zr3,redr,p3,c3_,mo3. rewrite !yy_ext,!zc_ext,E by lia. reflexivity. Qed.
Lemma zrd_ext : zrd x = zrd y. Proof. unfold zrd,redr,pd,cd_. rewrite !yy_ext,!zc_ext,E by lia. reflexivity. Qed.
Lemma InN_ext : InN x -> InN y.
Proof. intros [a b c d e f g h k]. constructor. - now rewrite <- !E by lia. - now rewrite <- E by lia. - now rewrite <- E by lia. - intros j Hj. rewrite <- yy_ext by auto. auto. - rewrite <- zc_ext by lia. auto. - now rewrite <- zrd_ext. - now rewrite <- E by lia. - now rewrite <- bb_ext. - rewrite <- (Kx_ext x y); auto. Qed.
End Ex.
Lemma InB_ext x y : eq9 x y -> InB x -> InB y.
Proof. intros E [M [I Z]]. pose proof (Nm_ext x y E) as N. split. now rewrite <- (mu_ext x y E). split. exact (InN_ext _ _ N I). now rewrite <- (zr3_ext _ _ N). Qed.
Lemma eq9_sym x y : eq9 x y -> eq9 y x. Proof. intros E i Hi. symmetry. now apply E. Qed.
Lemma borne_pt y : InB y -> forall i, (i<9)%nat -> Rabs (y i)<=4+2*mu_ y+y 8%nat.
Proof. intros [M [I Z]]. assert (P8: 0<=y 8%nat). { pose proof (N_e _ I) as E. unfold Nm in E. cbn [Sl] in E. destruct E as [E _]. replace (y 8%nat) with (y 8%nat/(/mu_ y)^2*(/mu_ y)^2) by (field; lra). apply Rmult_le_pos; auto. apply pow2_ge_0. }
 assert (GA: forall k, (k<3)%nat -> Rabs (y (2*k)%nat)<=2*mu_ y). { intros k Hk. pose proof (aa_b _ k I Hk) as Bk. replace (y (2*k)%nat) with (mu_ y*Nm y (2*k)%nat). apply Rabs_le. split; nra. unfold Nm. cas k 3%nat; try lia; cbn [Nat.mul Nat.add Sl]; field; lra. }
 assert (GB: forall k, (k<3)%nat -> Rabs (y (2*k+1)%nat)<=4). { intros k Hk. pose proof (bb_b _ k I Hk) as Bk. unfold Nm in Bk. cas k 3%nat; try lia; cbn [Nat.mul Nat.add Sl] in Bk; exact Bk. }
 pose proof (GA 0%nat ltac:(lia)) as G0. pose proof (GB 0%nat ltac:(lia)) as G1. pose proof (GA 1%nat ltac:(lia)) as G2. pose proof (GB 1%nat ltac:(lia)) as G3. pose proof (GA 2%nat ltac:(lia)) as G4. pose proof (GB 2%nat ltac:(lia)) as G5. cbn [Nat.mul Nat.add] in *. pose proof (N_6 _ I) as E6. pose proof (N_7 _ I) as E7. unfold Nm in E6,E7. cbn [Sl] in E6,E7.
 intros i Hi. cas i 9%nat; try lia; try lra. - rewrite E6,Rabs_R1. lra. - rewrite E7,Rabs_R1. lra. - rewrite Rabs_right; lra. Qed.
Definition sort_ (x:vec) := exists f A B s j, depuis x f A B /\ 0<=s<B /\ (forall u, 0<=u<=s -> InB (f u)) /\ (j<3)%nat /\ Rabs (yy (Nm (f s)) j) = s16 nRho.
Definition reste (x:vec) := forall T, 0<T -> exists f A B, depuis x f A B /\ T<B /\ forall u, 0<=u<=T -> InB (f u).
Theorem bloc_fin x : InB x -> sort_ x \/ reste x.
Proof. intro I. destruct (classic (sort_ x)) as [|N]; [now left|right].
 set (M := 4+2*mu_ x+x 8%nat). assert (HM: 0<=M). { pose proof (borne_pt x I 0%nat ltac:(lia)) as K. pose proof (Rabs_pos (x 0%nat)). unfold M. lra. }
 destruct (existe M HM) as [h1 [h0 Ex]]. set (h := h1/2). assert (Hh: 0<h<h1) by (unfold h; lra).
 assert (G: forall n, exists f A B, depuis x f A B /\ INR n*h<B /\ forall u, 0<=u<=INR n*h -> InB (f u)).
 { induction n as [|n [f [A [B [[HA [HB [S E0]]] [HT HI]]]]]].
  - destruct (Ex x (borne_pt x I)) as [f [S E0]]. exists f,(-h1),h1. split. (split; [lra|split; [lra|split; [exact S|exact E0]]]). split. simpl. lra. intros u Hu. simpl in Hu. replace u with 0 by lra. apply (InB_ext x); auto. now apply eq9_sym.
  - set (T := INR n*h) in *. assert (T0: 0<=T) by (apply Rmult_le_pos; [apply pos_INR|lra]). assert (IT: InB (f T)) by (apply HI; lra). assert (I0: InB (f 0)) by (apply HI; lra).
    assert (Bd: forall i, (i<9)%nat -> Rabs (f T i)<=M). { intros i Hi. pose proof (borne f A B S HA HB I0 T ltac:(lra) HI i Hi) as K. rewrite (mu_ext _ _ E0) in K. rewrite (E0 8%nat) in K by lia. exact K. }
    destruct (Ex (f T) Bd) as [g [Sg Eg]]. pose proof (solB_dec g (-h1) h1 T Sg) as Sg'. set (e := Rmin (B-T) h1). assert (He: 0<e /\ e<=B-T /\ e<=h1). { unfold e. repeat split. apply Rmin_glb_lt; lra. apply Rmin_l. apply Rmin_r. }
    set (k := fun t => if Rle_dec t T then f t else g (t-T)). assert (Sk: solB k A (h1+T)). { apply (colleB f (fun t => g (t-T)) T A (h1+T) e). lra. lra. apply (solB_inc f A B); auto; lra. apply (solB_inc _ (-h1+T) (h1+T)); auto; lra. intros i Hi. replace (T-T) with 0 by ring. symmetry. now apply Eg. }
    assert (E1: eq9 (k 0) x). { unfold k. destruct (Rle_dec 0 T); [exact E0|lra]. } assert (Hk0: InB (k 0)) by (apply (InB_ext x); auto; now apply eq9_sym).
    exists k,A,(h1+T). split. (split; [lra|split; [lra|split; [exact Sk|exact E1]]]). rewrite S_INR. replace ((INR n+1)*h) with (T+h) by (unfold T; ring). split. lra.
    destruct (sortie k A (h1+T) Sk HA ltac:(lra) Hk0 (T+h) ltac:(lra)) as [R|[s [Hs [R [j [Hj Ej]]]]]]; auto. exfalso. apply N. exists k,A,(h1+T),s,j. split. (split; [lra|split; [lra|split; [exact Sk|exact E1]]]). split. lra. auto. }
 intros T HT. destruct (INR_archimed h T ltac:(lra)) as [n Hn]. destruct (G n) as [f [A [B [D [HB HI]]]]]. exists f,A,B. split; auto. split. lra. intros u Hu. apply HI. lra. Qed.
