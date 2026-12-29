(* Le bloc le long d'un mouvement : derivees des coordonnees, et theoreme de sortie. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool Classical. From Coquelicot Require Import Coquelicot.
Require Import Gen1 Gen2 Gen5 Prog Champ Flot Ech Loc Locok1 Bloc1 Bloc3. Require Ham. Import ListNotations. Open Scope R_scope.
Definition mu_ (x:vec) := (x 0%nat+x 2%nat+x 4%nat)/3.
Definition Nm (x:vec) : vec := Sl (/mu_ x) x.
Definition InB (x:vec) := 0<mu_ x /\ InN (Nm x) /\ Rabs (zr3 (Nm x))<=s16 nZs.
Lemma ddiv0 (f:R->R) (t a c:R) : is_derive f t a -> is_derive (fun t => f t*/c) t (a*/c). Proof. intro H. apply (dval _ _ (a*/c+f t*0)). apply (dmul f (fun _ => /c) t a 0). exact H. apply dcst. ring. Qed.
Ltac der := lazymatch goal with
 | |- is_derive (fun _ => ?c) _ _ => apply dcst
 | |- is_derive (fun t => @?a t+@?b t) _ _ => apply (dadd a b); [der|der]
 | |- is_derive (fun t => @?a t-@?b t) _ _ => apply (dsub a b); [der|der]
 | |- is_derive (fun t => @?a t*@?b t) _ _ => apply (dmul a b); [der|der]
 | |- is_derive (fun t => @?a t/?c) _ _ => eapply (ddiv0 a _ _ c); der
 | |- is_derive (fun t => -@?a t) _ _ => apply (dopp a); der
 | |- _ => eassumption end.
Lemma dinv (f:R->R) (t a:R) : is_derive f t a -> f t<>0 -> is_derive (fun t => /f t) t (-a/(f t)^2). Proof. intros H N. now apply (is_derive_inv f t a). Qed.
Lemma ddiv (f:R->R) (t a c:R) : is_derive f t a -> is_derive (fun t => f t/c) t (a/c). Proof. apply ddiv0. Qed.
(* conservation de K *)
Lemma dK f A B t : solB f A B -> A<t<B -> f t 6%nat = 1 -> f t 7%nat = 1 -> is_derive (fun t => Kx (f t)) t 0.
Proof. intros S Ht E6 E7. assert (D: forall i, (i<9)%nat -> is_derive (fun t => f t i) t (Ham.Fh (f t) i)). { intros i Hi. rewrite <- Ham.F_h by auto. now apply (S t Ht). }
 pose proof (D 0%nat ltac:(lia)) as D0. pose proof (D 1%nat ltac:(lia)) as D1. pose proof (D 2%nat ltac:(lia)) as D2. pose proof (D 3%nat ltac:(lia)) as D3. pose proof (D 4%nat ltac:(lia)) as D4. pose proof (D 5%nat ltac:(lia)) as D5. pose proof (D 8%nat ltac:(lia)) as D8. clear D. cbn [Ham.Fh] in *.
 unfold Kx,Ham.Kh,Ham.r1,Ham.r2,Ham.r3,Ham.s,Ham.m1,Ham.m2,Ham.m3. eapply dval. der. clear. generalize (f t 0%nat) (f t 1%nat) (f t 2%nat) (f t 3%nat) (f t 4%nat) (f t 5%nat) (f t 8%nat). intros. Ham.hd. ring. Qed.
Lemma cst67 f A B : solB f A B -> forall s t, A<s<B -> A<t<B -> f t 6%nat = f s 6%nat /\ f t 7%nat = f s 7%nat /\ f t 8%nat = f s 8%nat.
Proof. intros S s t Hs Ht. repeat split; apply (par_cst f A B S); auto; lia. Qed.
Lemma K_cst f A B : solB f A B -> forall s, A<s<B -> f s 6%nat = 1 -> f s 7%nat = 1 -> forall t, A<t<B -> Kx (f t) = Kx (f s).
Proof. intros S s Hs E6 E7 t Ht. apply (cste (fun t => Kx (f t)) A B); auto. intros u Hu. destruct (cst67 f A B S s u Hs Hu) as [C6 [C7 _]]. apply (dK f A B); auto; congruence. Qed.
Lemma Kx_Sl l x : l<>0 -> Kx (Sl l x) = l^4*Kx x.
Proof. intro L. unfold Kx. cbn [Sl]. Ham.hd. field. exact L. Qed.
Lemma Kx_ext x y : (forall i, (i<9)%nat -> x i = y i) -> Kx x = Kx y. Proof. intro H. unfold Kx. now rewrite !H by lia. Qed.
(* derivee de l'etat normalise *)
Definition GN (x:vec) (i:nat) : R := match i with 0 => du x 0 | 1 => F x 1%nat | 2 => du x 1 | 3 => F x 3%nat | 4 => du x 2 | 5 => F x 5%nat | 8 => (2*x 8%nat*mA x)%R | _ => 0%R end%nat.
Lemma Sl_Nm x i : mu_ x<>0 -> (i<9)%nat -> Sl (mu_ x) (Nm x) i = x i.
Proof. intros H Hi. unfold Nm. cas i 9%nat; try lia; cbn [Sl]; try reflexivity; field; auto. Qed.
Lemma F_Nm x i : mu_ x<>0 -> (i<9)%nat -> F x i = (mu_ x)^3*(match i with 0|2|4 => mu_ x | _ => 1%R end%nat*F (Nm x) i).
Proof. intros H Hi. rewrite <- F_Sl by auto. apply F_ext. intros k Hk. symmetry. now apply Sl_Nm. Qed.
Section De.
Variables (f:R->vec)(A B t:R). Hypotheses (S:solB f A B)(Ht:A<t<B)(M0:mu_ (f t)<>0).
Notation m := (mu_ (f t)). Notation N := (Nm (f t)).
Lemma d_mu_ : is_derive (fun t => mu_ (f t)) t (m^4*mA N).
Proof. unfold mu_ at 1. eapply dval. apply ddiv. apply dadd. apply dadd. all: try (apply (S t Ht); lia). rewrite (F_Nm (f t) 0%nat),(F_Nm (f t) 2%nat),(F_Nm (f t) 4%nat) by (auto; lia). unfold mA. generalize (F N 0%nat) (F N 2%nat) (F N 4%nat) (mu_ (f t)). intros. field. Qed.
Lemma dN i : (i<9)%nat -> is_derive (fun t => Nm (f t) i) t (m^3*GN N i).
Proof. intro Hi. pose proof (dinv _ _ _ d_mu_ M0) as DI.
 assert (G: forall k, (2*k<6)%nat -> is_derive (fun t => /mu_ (f t)*f t (2*k)%nat) t (m^3*du N k)).
 { intros k Hk. eapply dval. apply dmul. exact DI. apply (S t Ht). lia. rewrite (F_Nm (f t)) by (auto; lia). unfold du. replace (match (2*k)%nat with 0|2|4 => m | _ => 1%R end%nat) with m by (cas k 3%nat; try lia; reflexivity). replace (N (2*k)%nat) with (/m*f t (2*k)%nat) by (cas k 3%nat; try lia; reflexivity). field. exact M0. }
 cas i 9%nat; try lia; cbn [GN].
 - exact (G 0%nat ltac:(lia)). - eapply dval. apply (S t Ht). lia. rewrite (F_Nm (f t)) by (auto; lia). ring.
 - exact (G 1%nat ltac:(lia)). - eapply dval. apply (S t Ht). lia. rewrite (F_Nm (f t)) by (auto; lia). ring.
 - exact (G 2%nat ltac:(lia)). - eapply dval. apply (S t Ht). lia. rewrite (F_Nm (f t)) by (auto; lia). ring.
 - eapply dval. apply (S t Ht). lia. rewrite F_par by lia. ring. - eapply dval. apply (S t Ht). lia. rewrite F_par by lia. ring.
 - apply (is_derive_ext_loc (fun t => f t 8%nat*(mu_ (f t)*mu_ (f t)))).
   { pose proof (cont_der _ _ _ d_mu_) as C. assert (L: locally t (fun u => mu_ (f u)<>0)). { exact (C (fun y => y<>0) (open_neq 0 m M0)). } eapply filter_imp; [|exact L]. intros u Hu. unfold Nm. cbn [Sl]. change (f u 8%nat*(mu_ (f u)*mu_ (f u)) = f u 8%nat/(/mu_ (f u))^2). field. exact Hu. }
   eapply dval. apply dmul. apply (S t Ht). lia. apply dmul; exact d_mu_. rewrite F_par by lia. unfold Nm. cbn [Sl]. fold N. field. exact M0. Qed.
Lemma d_uu j : (j<3)%nat -> is_derive (fun t => uu (Nm (f t)) j) t (m^3*du N j).
Proof. intro Hj. unfold uu. eapply dval. apply dsub. apply (dN (2*j)%nat). lia. apply dcst. cas j 3%nat; try lia; cbn [Nat.mul Nat.add GN]; ring. Qed.
Lemma d_bb : is_derive (fun t => bb (Nm (f t))) t (m^3*mB N).
Proof. unfold bb. eapply dval. apply ddiv. apply dadd. apply dadd. all: try (apply dN; lia). cbn [GN]. unfold mB. field. Qed.
Lemma d_ob j : (j<3)%nat -> is_derive (fun t => ob (Nm (f t)) j) t (m^3*dO N j).
Proof. intro Hj. unfold ob. eapply dval. apply dsub. apply (dN (2*j+1)%nat). lia. apply d_bb. unfold dO. cas j 3%nat; try lia; cbn [Nat.mul Nat.add GN]; ring. Qed.
Lemma d_yy j : (j<3)%nat -> is_derive (fun t => yy (Nm (f t)) j) t (m^3*dy N j).
Proof. intro Hj. unfold yy,dy. eapply dval. apply dsca. apply dsub. apply d_ob; auto. apply dsca. apply d_uu; auto. ring. Qed.
Lemma d_zc j : (j<3)%nat -> is_derive (fun t => zc (Nm (f t)) j) t (m^3*dz N j).
Proof. intro Hj. unfold zc,dz. eapply dval. apply dsca. apply dsub. apply dsca. apply d_uu; auto. apply d_ob; auto. ring. Qed.
Lemma d_e8 : is_derive (fun t => Nm (f t) 8%nat) t (m^3*(2*N 8%nat*mA N)). Proof. apply (dN 8%nat). lia. Qed.
Lemma d_zr3 : is_derive (fun t => zr3 (Nm (f t))) t (m^3*dz3 N).
Proof. pose proof (d_yy 0 ltac:(lia)) as Y0. pose proof (d_yy 1 ltac:(lia)) as Y1. pose proof (d_yy 2 ltac:(lia)) as Y2. pose proof (d_zc 0 ltac:(lia)) as Z0. pose proof (d_zc 1 ltac:(lia)) as Z1. pose proof (d_zc 2 ltac:(lia)) as Z2. pose proof d_e8 as E.
 unfold zr3,redr,p3,c3_,mo3. eapply dval. der. unfold dz3,dredr,p3,c3_,mo3. field. Qed.
Lemma d_zrd : is_derive (fun t => zrd (Nm (f t))) t (m^3*dzd N).
Proof. pose proof (d_yy 0 ltac:(lia)) as Y0. pose proof (d_yy 1 ltac:(lia)) as Y1. pose proof (d_yy 2 ltac:(lia)) as Y2. pose proof (d_zc 0 ltac:(lia)) as Z0. pose proof (d_zc 1 ltac:(lia)) as Z1. pose proof (d_zc 2 ltac:(lia)) as Z2. pose proof d_e8 as E.
 unfold zrd,redr,pd,cd_. eapply dval. der. unfold dzd,dredr,pd,cd_. ring. Qed.
End De.
