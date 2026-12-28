(* Symetries, constantes du mouvement et de la variation, solutions evidentes de l'equation linearisee. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool. From Coquelicot Require Import Coquelicot.
Require Import Gen1 Gen2 Gen5 Prog2 Boule2 Champ2 Flot2 Flot3 Flot4. Import ListNotations. Open Scope R_scope.
Ltac dv := match goal with
 | |- is_derive (fun t => @?a t+@?b t) _ _ => eapply (dadd a b); dv
 | |- is_derive (fun t => @?a t-@?b t) _ _ => eapply (dsub a b); dv
 | |- is_derive (fun t => -@?a t) _ _ => eapply (dopp a); dv
 | |- is_derive (fun t => ?c*@?a t) _ _ => eapply (dsca a c); dv
 | |- is_derive (fun t => @?a t*@?b t) _ _ => eapply (dmul a b); dv
 | |- is_derive (fun _ => ?c) _ _ => eapply (dcst c)
 | _ => idtac end.
Ltac feu f d Hx Hd := match goal with |- is_derive (fun t => f t ?k) _ _ => simple apply (Hx k); lia | |- is_derive (fun t => d t ?k) _ _ => simple apply (Hd k); lia | _ => idtac end.
Ltac unf := unfold Fa_,Fb_,pr,dG3,dG2,dG1,dq3,dq2,dq1,s3,s2,s1,X1,Y1,U1,V1,G3,G2,G1,q3,q2,q1,facR.
(* renversement du temps *)
Definition trv (x:vec) : vec := fun i => match i with 4 => -x 4 | 5 => -x 5 | 6 => -x 6 | 7 => -x 7 | _ => x i end%nat.
Definition sgv (i:nat) (a:R) := match i with 4 => a | 5 => a | 6 => a | 7 => a | _ => -a end%nat.
Lemma trv_trv x i : trv (trv x) i = x i. Proof. cas i 11%nat; cbn [trv]; ring. Qed.
Lemma F_trv x i : (i<11)%nat -> F (trv x) i = sgv i (F x i). Proof. intro H. cas i 11%nat; try lia; cbn [F sgv]; unf; cbn [trv]; ring. Qed.
Lemma L_trv x d i : (i<11)%nat -> L (trv x) (trv x) (trv d) i = sgv i (L x x d i). Proof. intro H. cas i 11%nat; try lia; cbn [L sgv]; unf; cbn [trv]; ring. Qed.
Lemma drev (f:R->R) t a : is_derive f (-t) a -> is_derive (fun t => f (-t)) t (-a).
Proof. intro H. eapply dval. apply (is_derive_comp f (fun t => -t)). exact H. apply (dopp (fun t => t)). apply (is_derive_id (K:=R_AbsRing)). match goal with |- scal ?a ?b = ?c => change (a*b = c) end. unfold one; simpl. ring. Qed.
Lemma dtrv (f:R->vec) (g:vec) t : (forall i, (i<11)%nat -> is_derive (fun t => f t i) (-t) (g i)) -> forall i, (i<11)%nat -> is_derive (fun t => trv (f (-t)) i) t (sgv i (g i)).
Proof. intros H i Hi. cas i 11%nat; try lia; cbn [trv sgv]; try (apply (drev (fun t => f t _)); apply H; lia); (eapply dval; [apply (dopp (fun t => f (-t) _)); apply (drev (fun t => f t _)); apply H; lia|ring]). Qed.
Lemma solB_trv f A B : solB f A B -> solB (fun t => trv (f (-t))) (-B) (-A).
Proof. intros H t Ht i Hi. rewrite F_trv by auto. apply (dtrv f (F (f (-t))) t); auto. intros j Hj. apply H; auto. lra. Qed.
Lemma solV_trv f d A B : solV f f d A B -> solV (fun t => trv (f (-t))) (fun t => trv (f (-t))) (fun t => trv (d (-t))) (-B) (-A).
Proof. intros H t Ht i Hi. rewrite L_trv by auto. apply (dtrv d (L (f (-t)) (f (-t)) (d (-t))) t); auto. intros j Hj. apply H; auto. lra. Qed.
(* decalage du temps *)
Lemma dshift (f:R->R) c t a : is_derive f (t+c) a -> is_derive (fun t => f (t+c)) t a.
Proof. intro H. eapply dval. apply (is_derive_comp f (fun t => t+c)). exact H. apply (dadd (fun t => t) (fun _ => c)). apply (is_derive_id (K:=R_AbsRing)). apply dcst. match goal with |- scal ?a ?b = ?c => change (a*b = c) end. unfold one; simpl. ring. Qed.
Lemma solB_dec f c A B : solB f A B -> solB (fun t => f (t+c)) (A-c) (B-c). Proof. intros H t Ht i Hi. apply (dshift (fun t => f t i)). apply H; auto. lra. Qed.
Lemma solV_dec f d c A B : solV f f d A B -> solV (fun t => f (t+c)) (fun t => f (t+c)) (fun t => d (t+c)) (A-c) (B-c). Proof. intros H t Ht i Hi. apply (dshift (fun t => d t i)). apply H; auto. lra. Qed.
(* constantes *)
Definition Lq (x:vec) := 10*(x 0%nat*x 5%nat-x 1%nat*x 4%nat)+8*(x 2%nat*x 7%nat-x 3%nat*x 6%nat)+15*(X1 x*V1 x-Y1 x*U1 x).
Definition dLq (x d:vec) := 10*((d 0%nat*x 5%nat+x 0%nat*d 5%nat)-(d 1%nat*x 4%nat+x 1%nat*d 4%nat))+8*((d 2%nat*x 7%nat+x 2%nat*d 7%nat)-(d 3%nat*x 6%nat+x 3%nat*d 6%nat))+15*((X1 d*V1 x+X1 x*V1 d)-(Y1 d*U1 x+Y1 x*U1 d)).
Definition dEn (x d:vec) := 10*(x 4%nat*d 4%nat+x 5%nat*d 5%nat)+8*(x 6%nat*d 6%nat+x 7%nat*d 7%nat)+15*(U1 x*U1 d+V1 x*V1 d)-35*(10*d 8%nat+8*d 9%nat+15*d 10%nat).
Lemma const (g:R->R) A B : (forall t, A<t<B -> is_derive g t 0) -> forall a b, A<a<B -> A<b<B -> g a = g b.
Proof. intros H a b Ha Hb. destruct (MVT_gen g a b (fun _ => 0)) as [c [Hc E]]. - intros x Hx. apply H. unfold Rmin,Rmax in Hx. destruct (Rle_dec a b); lra. - intros x Hx. apply continuity_pt_filterlim. eapply cont_der. apply H. unfold Rmin,Rmax in Hx. destruct (Rle_dec a b); lra. - lra. Qed.
Lemma Lq_cst f A B : solB f A B -> forall a b, A<a<B -> A<b<B -> Lq (f a) = Lq (f b).
Proof. intro H. apply (const (fun t => Lq (f t))). intros t Ht. unfold Lq,X1,Y1,U1,V1. eapply dval. dv; apply (H t Ht); lia. cbn [F]. unf. ring. Qed.
Lemma dLq_cst f d A B : solB f A B -> solV f f d A B -> forall a b, A<a<B -> A<b<B -> dLq (f a) (d a) = dLq (f b) (d b).
Proof. intros H K. apply (const (fun t => dLq (f t) (d t))). intros t Ht. pose proof (H t Ht) as Hx. pose proof (K t Ht) as Hd. unfold dLq,X1,Y1,U1,V1. eapply dval. dv; feu f d Hx Hd. cbn [F L]. unf. ring. Qed.
Lemma dEn_cst f d A B : solB f A B -> solV f f d A B -> forall a b, A<a<B -> A<b<B -> dEn (f a) (d a) = dEn (f b) (d b).
Proof. intros H K. apply (const (fun t => dEn (f t) (d t))). intros t Ht. pose proof (H t Ht) as Hx. pose proof (K t Ht) as Hd. unfold dEn,X1,Y1,U1,V1. eapply dval. dv; feu f d Hx Hd. cbn [F L]. unf. ring. Qed.
(* deux solutions evidentes : tourner le mouvement, le decaler dans le temps *)
Definition tourne (x:vec) : vec := fun i => match i with 0 => -x 1 | 1 => x 0 | 2 => -x 3 | 3 => x 2 | 4 => -x 5 | 5 => x 4 | 6 => -x 7 | 7 => x 6 | _ => R0 end%nat.
Lemma L_tourne x i : (i<11)%nat -> L x x (tourne x) i = tourne (F x) i. Proof. intro H. cas i 11%nat; try lia; cbn [L tourne F]; unf; cbn [tourne]; try change R0 with 0; ring. Qed.
Lemma sol_tourne f A B : solB f A B -> solV f f (fun t => tourne (f t)) A B.
Proof. intros H t Ht i Hi. rewrite L_tourne by auto. cas i 11%nat; try lia; cbn [tourne]; try (apply (dcst R0)); try (apply (H t Ht); lia); (apply (dopp (fun t => f t _)); apply (H t Ht); lia). Qed.
Lemma dF (f:R->vec) (d:vec) t : (forall i, (i<11)%nat -> is_derive (fun t => f t i) t (d i)) -> forall i, (i<11)%nat -> is_derive (fun t => F (f t) i) t (L (f t) (f t) d i).
Proof. intros H i Hi. cas i 11%nat; try lia; cbn [F L]; try (apply H; lia); (unfold Fa_,Fb_,s3,s2,s1,X1,Y1,U1,V1,G3,G2,G1,q3,q2,q1,facR; eapply dval; [dv; feu f f H H|unfold pr,dG3,dG2,dG1,dq3,dq2,dq1,X1,Y1,U1,V1,G3,G2,G1,q3,q2,q1; ring]). Qed.
Lemma sol_temps f A B : solB f A B -> solV f f (fun t => F (f t)) A B. Proof. intros H t Ht i Hi. apply dF; auto. Qed.
(* combinaisons *)
Lemma solV_lin f u w a b A B : solV f f u A B -> solV f f w A B -> solV f f (fun t k => a*u t k+b*w t k) A B.
Proof. intros H K t Ht i Hi. rewrite (L_plus _ _ (fun k => a*u t k) (fun k => b*w t k)),!L_scal. apply (dadd (fun t => a*u t i) (fun t => b*w t i)); apply dsca; auto. Qed.
Lemma solV_ext f u w A B : (forall t, A<t<B -> forall i, (i<11)%nat -> u t i = w t i) -> solV f f u A B -> solV f f w A B.
Proof. intros E H t Ht i Hi. rewrite <- (L_ext _ _ (u t)) by (intros; apply E; auto). apply is_derive_ext_loc with (fun t => u t i); [|apply H; auto]. assert (P0: 0<Rmin (t-A) (B-t)) by (apply Rmin_pos; lra). exists (mkposreal _ P0). intros y Hy. apply Rabs_lt_between' in Hy. simpl in Hy. pose proof (Rmin_l (t-A) (B-t)). pose proof (Rmin_r (t-A) (B-t)). apply E; auto. lra. Qed.
Lemma solB_ext f g A B : (forall t, A<t<B -> forall i, (i<11)%nat -> f t i = g t i) -> solB f A B -> solB g A B.
Proof. intros E H t Ht i Hi. rewrite <- (F_ext (f t)) by (intros; apply E; auto). apply is_derive_ext_loc with (fun t => f t i); [|apply H; auto]. assert (P0: 0<Rmin (t-A) (B-t)) by (apply Rmin_pos; lra). exists (mkposreal _ P0). intros y Hy. apply Rabs_lt_between' in Hy. simpl in Hy. pose proof (Rmin_l (t-A) (B-t)). pose proof (Rmin_r (t-A) (B-t)). apply E; auto. lra. Qed.
Lemma solV_base f g u A B : (forall t, A<t<B -> forall i, (i<11)%nat -> f t i = g t i) -> solV f f u A B -> solV g g u A B.
Proof. intros E H t Ht i Hi. rewrite <- (L_ext2 (f t) (f t)) by (intros; apply E; auto). now apply H. Qed.
