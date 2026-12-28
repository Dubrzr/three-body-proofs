(* Les similitudes (tourner, agrandir) transforment un mouvement en un mouvement ; l'energie. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool. From Coquelicot Require Import Coquelicot.
Require Import Gen1 Gen2 Gen5 Prog2 Boule2 Champ2 Flot2 Flot3 Mat2 Pasok2 Long2 Orb2 Geo2 Inv2. Import ListNotations. Open Scope R_scope.
Definition simi (mu c s:R) (x:vec) : vec := fun i => match i with
 | 0%nat => mu*mu*(c*x 0%nat-s*x 1%nat) | 1%nat => mu*mu*(s*x 0%nat+c*x 1%nat) | 2%nat => mu*mu*(c*x 2%nat-s*x 3%nat) | 3%nat => mu*mu*(s*x 2%nat+c*x 3%nat)
 | 4%nat => /mu*(c*x 4%nat-s*x 5%nat) | 5%nat => /mu*(s*x 4%nat+c*x 5%nat) | 6%nat => /mu*(c*x 6%nat-s*x 7%nat) | 7%nat => /mu*(s*x 6%nat+c*x 7%nat)
 | 8%nat => /(mu*mu)*x 8%nat | 9%nat => /(mu*mu)*x 9%nat | 10%nat => /(mu*mu)*x 10%nat | _ => 0 end.
Definition cub (mu:R) := mu*(mu*mu).
Ltac uF := cbn [F simi]; unfold Fa_,Fb_,facR,X1,Y1,U1,V1,G3,G2,G1,q3,q2,q1,s3,s2,s1,X1,Y1,U1,V1; cbn [simi].
Lemma rot_d c s a b u v : c*c+s*s = 1 -> (c*a-s*b)*(c*u-s*v)+(s*a+c*b)*(s*u+c*v) = a*u+b*v.
Proof. intro E. transitivity ((c*c+s*s)*(a*u+b*v)). ring. rewrite E. ring. Qed.
Lemma s_sim mu c s x : 0<mu -> c*c+s*s = 1 -> s3 (simi mu c s x) = mu*s3 x /\ s2 (simi mu c s x) = mu*s2 x /\ s1 (simi mu c s x) = mu*s1 x.
Proof. intros M E. unfold s3,s2,s1,X1,Y1,U1,V1. cbn [simi]. split; [|split].
 - transitivity (mu*((c*x 0%nat-s*x 1%nat)*(c*x 4%nat-s*x 5%nat)+(s*x 0%nat+c*x 1%nat)*(s*x 4%nat+c*x 5%nat))). field. lra. now rewrite rot_d.
 - transitivity (mu*((c*x 2%nat-s*x 3%nat)*(c*x 6%nat-s*x 7%nat)+(s*x 2%nat+c*x 3%nat)*(s*x 6%nat+c*x 7%nat))). field. lra. now rewrite rot_d.
 - transitivity (mu*((c*(x 0%nat+x 2%nat)-s*(x 1%nat+x 3%nat))*(c*(x 4%nat+x 6%nat)-s*(x 5%nat+x 7%nat))+(s*(x 0%nat+x 2%nat)+c*(x 1%nat+x 3%nat))*(s*(x 4%nat+x 6%nat)+c*(x 5%nat+x 7%nat)))). field. lra. now rewrite rot_d. Qed.
Lemma F_sim mu c s x i : 0<mu -> c*c+s*s = 1 -> (i<11)%nat -> F (simi mu c s x) i = /cub mu*simi mu c s (F x) i.
Proof. intros M E Hi. destruct (s_sim mu c s x M E) as [e3 [e2 e1]]. unfold cub. destruct (Nat.lt_ge_cases i 8) as [h|h].
 - cas i 8%nat; try lia; cbn [F simi]; unfold Fa_,Fb_,facR,X1,Y1,G3,G2,G1,q3,q2,q1; cbn [simi]; field; lra.
 - cas i 11%nat; try lia; cbn [F]; rewrite ?e3,?e2,?e1; cbn [simi F]; unfold facR,G3,G2,G1,q3,q2,q1; cbn [simi]; field; lra. Qed.
(* le mouvement transforme *)
Lemma cubp mu : 0<mu -> 0<cub mu. Proof. intro H. unfold cub. repeat apply Rmult_lt_0_compat; auto. Qed.
Lemma simi_lin mu c s i : exists a:nat->R, forall x, simi mu c s x i = a 0%nat*x 0%nat+a 1%nat*x 1%nat+a 2%nat*x 2%nat+a 3%nat*x 3%nat+a 4%nat*x 4%nat+a 5%nat*x 5%nat+a 6%nat*x 6%nat+a 7%nat*x 7%nat+a 8%nat*x 8%nat+a 9%nat*x 9%nat+a 10%nat*x 10%nat.
Proof. cas i 11%nat.
 exists (fun k => match k with 0%nat => mu*mu*c | 1%nat => -(mu*mu*s) | _ => 0 end). intro; cbn [simi]; ring. exists (fun k => match k with 0%nat => mu*mu*s | 1%nat => mu*mu*c | _ => 0 end). intro; cbn [simi]; ring.
 exists (fun k => match k with 2%nat => mu*mu*c | 3%nat => -(mu*mu*s) | _ => 0 end). intro; cbn [simi]; ring. exists (fun k => match k with 2%nat => mu*mu*s | 3%nat => mu*mu*c | _ => 0 end). intro; cbn [simi]; ring.
 exists (fun k => match k with 4%nat => /mu*c | 5%nat => -(/mu*s) | _ => 0 end). intro; cbn [simi]; ring. exists (fun k => match k with 4%nat => /mu*s | 5%nat => /mu*c | _ => 0 end). intro; cbn [simi]; ring.
 exists (fun k => match k with 6%nat => /mu*c | 7%nat => -(/mu*s) | _ => 0 end). intro; cbn [simi]; ring. exists (fun k => match k with 6%nat => /mu*s | 7%nat => /mu*c | _ => 0 end). intro; cbn [simi]; ring.
 exists (fun k => match k with 8%nat => /(mu*mu) | _ => 0 end). intro; cbn [simi]; ring. exists (fun k => match k with 9%nat => /(mu*mu) | _ => 0 end). intro; cbn [simi]; ring. exists (fun k => match k with 10%nat => /(mu*mu) | _ => 0 end). intro; cbn [simi]; ring.
 exists (fun _ => 0). intro; cbn [simi]; ring. Qed.
Lemma dscal (f:R->R) (a:R) t d : is_derive f t d -> is_derive (fun t => a*f t) t (a*d). Proof. intro H. now apply (is_derive_scal f t a d). Qed.
Lemma dadd (f g:R->R) t a b : is_derive f t a -> is_derive g t b -> is_derive (fun t => f t+g t) t (a+b). Proof. intros. now apply (is_derive_plus (V:=R_NormedModule) f g). Qed.
Lemma simi_d mu c s (f:R->vec) (v:vec) t i : (forall k, (k<11)%nat -> is_derive (fun t => f t k) t (v k)) -> is_derive (fun t => simi mu c s (f t) i) t (simi mu c s v i).
Proof. intro H. destruct (simi_lin mu c s i) as [a E]. rewrite E. apply (is_derive_ext (fun t => a 0%nat*f t 0%nat+a 1%nat*f t 1%nat+a 2%nat*f t 2%nat+a 3%nat*f t 3%nat+a 4%nat*f t 4%nat+a 5%nat*f t 5%nat+a 6%nat*f t 6%nat+a 7%nat*f t 7%nat+a 8%nat*f t 8%nat+a 9%nat*f t 9%nat+a 10%nat*f t 10%nat)). intro u. now rewrite E.
 repeat apply dadd; apply (dscal (fun t => f t _)); apply H; lia. Qed.
Lemma solB_sim f A B mu c s : 0<mu -> c*c+s*s = 1 -> solB f A B -> solB (fun t => simi mu c s (f (t/cub mu))) (A*cub mu) (B*cub mu).
Proof. intros M E H t Ht i Hi. pose proof (cubp mu M) as C. rewrite F_sim by auto. assert (Ht': A<t/cub mu<B). { split; apply Rmult_lt_reg_r with (cub mu); auto; unfold Rdiv; rewrite Rmult_assoc,Rinv_l by lra; lra. }
 pose proof (simi_d mu c s f (F (f (t/cub mu))) (t/cub mu) i (fun k Hk => H _ Ht' k Hk)) as D. assert (D2: is_derive (fun t => t/cub mu) t (/cub mu)). { apply (is_derive_ext (fun t => /cub mu*t)). intro; apply Rmult_comm. pose proof (dscal (fun t => t) (/cub mu) t 1 (is_derive_id (K:=R_AbsRing) t)) as D1. rewrite Rmult_1_r in D1. exact D1. }
 exact (is_derive_comp (V:=R_NormedModule) (fun t => simi mu c s (f t) i) (fun t => t/cub mu) t _ _ D D2). Qed.
Lemma simi_comp m1 c1 s1' m2 c2 s2' x i : m1<>0 -> m2<>0 -> simi m1 c1 s1' (simi m2 c2 s2' x) i = simi (m1*m2) (c1*c2-s1'*s2') (s1'*c2+c1*s2') x i.
Proof. intros H1 H2. cas i 11%nat; cbn [simi]; try (field; auto); try reflexivity. Qed.
Lemma simi_trv mu c s x i : simi mu c s (trv x) i = trv (simi mu c s x) i. Proof. cas i 11%nat; cbn [simi trv]; ring. Qed.
Lemma simi_ext mu c s x y i : (forall i, (i<11)%nat -> x i = y i) -> simi mu c s x i = simi mu c s y i. Proof. intro H. cas i 11%nat; cbn [simi]; rewrite ?H by lia; reflexivity. Qed.
Lemma simi_id x i : (i<11)%nat -> simi 1 1 0 x i = x i. Proof. intro H. cas i 11%nat; try lia; cbn [simi]; field. Qed.
(* energie *)
Definition En (x:vec) : R := (8*(x 6%nat*x 6%nat+x 7%nat*x 7%nat)+10*(x 4%nat*x 4%nat+x 5%nat*x 5%nat)+15*(U1 x*U1 x+V1 x*V1 x))/70-(8*x 9%nat+10*x 8%nat+15*x 10%nat).
Lemma En_sim mu c s x : 0<mu -> c*c+s*s = 1 -> En (simi mu c s x) = /(mu*mu)*En x.
Proof. intros M E. unfold En,U1,V1. cbn [simi].
 transitivity (/(mu*mu)*((8*((c*x 6%nat-s*x 7%nat)*(c*x 6%nat-s*x 7%nat)+(s*x 6%nat+c*x 7%nat)*(s*x 6%nat+c*x 7%nat))+10*((c*x 4%nat-s*x 5%nat)*(c*x 4%nat-s*x 5%nat)+(s*x 4%nat+c*x 5%nat)*(s*x 4%nat+c*x 5%nat))+15*((c*(x 4%nat+x 6%nat)-s*(x 5%nat+x 7%nat))*(c*(x 4%nat+x 6%nat)-s*(x 5%nat+x 7%nat))+(s*(x 4%nat+x 6%nat)+c*(x 5%nat+x 7%nat))*(s*(x 4%nat+x 6%nat)+c*(x 5%nat+x 7%nat))))/70-(8*x 9%nat+10*x 8%nat+15*x 10%nat))).
 field. lra. now rewrite !rot_d. Qed.
Lemma dmul (f g:R->R) t a b : is_derive f t a -> is_derive g t b -> is_derive (fun t => f t*g t) t (a*g t+f t*b).
Proof. intros H K. exact (is_derive_mult f g t a b H K Rmult_comm). Qed.
Lemma dsub (f g:R->R) t a b : is_derive f t a -> is_derive g t b -> is_derive (fun t => f t-g t) t (a-b). Proof. intros. now apply (is_derive_minus (V:=R_NormedModule) f g). Qed.
Lemma deq (f:R->R) t a b : a = b -> is_derive f t a -> is_derive f t b. Proof. now intros ->. Qed.
Lemma En_d f A B t : solB f A B -> A<t<B -> is_derive (fun t => En (f t)) t 0.
Proof. intros H Ht. assert (D: forall i, (i<11)%nat -> is_derive (fun t => f t i) t (F (f t) i)) by (intros; now apply H). unfold En,U1,V1.
 eapply deq. 2: { apply dsub. unfold Rdiv. eapply (dmul _ (fun _ => /70)). 2: apply (is_derive_const (V:=R_NormedModule)). apply dadd. apply dadd; apply dscal; apply dadd; apply dmul; apply D; lia. apply dscal. apply dadd; apply dmul; apply dadd; apply D; lia. apply dadd; [apply dadd|]; apply dscal; apply D; lia. }
 unfold zero; cbn [F]. unfold Fa_,Fb_,facR,X1,Y1,s3,s2,s1,G3,G2,G1,q3,q2,q1,U1,V1,X1,Y1. cbn. field. Qed.
Lemma cst_d (f:R->R) A B : (forall t, A<t<B -> is_derive f t 0) -> forall a b, A<a<B -> A<b<B -> f a = f b.
Proof. intros H a b Ha Hb. destruct (Rtotal_order a b) as [h|[->|h]]; auto. apply (eq_is_derive (V:=R_NormedModule) f a b); auto. intros t Ht. apply H. lra. symmetry. apply (eq_is_derive (V:=R_NormedModule) f b a); auto. intros t Ht. apply H. lra. Qed.
Theorem En_cst f A B : solB f A B -> forall a b, A<a<B -> A<b<B -> En (f a) = En (f b). Proof. intros H. apply (cst_d (fun t => En (f t))). intros t Ht. now apply (En_d f A B). Qed.
