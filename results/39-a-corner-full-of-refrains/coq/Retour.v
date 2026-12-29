(* Un tore presque invariant (un etat << good >>, regarde pour un seul parametre l) remplit toutes les conditions de Proche.v. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List FunctionalExtensionality. From Coquelicot Require Import Coquelicot. Require Import Serie Alg Four Four2 Deriv Div Div2 Subst Subst2 Ordre Appli Etat Tore Proche. Open Scope R_scope.
Lemma taf (f f':R->R) c M h : (forall t, is_derive f t (f' t)) -> (forall t, Rabs t<=Rabs h -> Rabs (f' t-c)<=M) -> Rabs (f h-f 0-c*h)<=M*Rabs h.
Proof. intros D B. destruct (MVT_gen f 0 h f') as [x [Hx E]]. intros; apply D. intros x _. apply derivable_continuous_pt. exists (f' x). apply is_derive_Reals. apply D.
 rewrite E. replace (f' x*(h-0)-c*h) with ((f' x-c)*h) by ring. rewrite Rabs_mult. apply Rmult_le_compat_r. apply Rabs_pos. apply B. unfold Rmin,Rmax in Hx. destruct (Rle_dec 0 h). rewrite !Rabs_right by lra. lra. rewrite !Rabs_left1 by lra. lra. Qed.
Lemma val_rem q rho W a d x y m : ser (fun n => wps rho (q n)) W -> 0<d -> 0<=a -> a+m+d<=rho -> bv x a -> bv y m -> Rabs (val q (vad x y)-val q x-der q x y)<=/d*/d*(m*m)*W.
Proof. intros HW d0 a0 ar Hx Hy. pose proof (rem_b (bsup_ok unit) q rho W HW (fun i _ => x i) (fun i _ => y i) a m d (bvs _ _ Hx) (bvs _ _ Hy) d0 a0 ar) as [_ B2]. exact (B2 tt). Qed.
Definition flip {L:Type} (F:L*(R*R)->R) (M:R) := forall l x y, Rabs (F (l,x)-F (l,y))<=M*(Rabs (fst x-fst y)+Rabs (snd x-snd y)).
Lemma perZ x k : cos (x+2*IZR k*PI) = cos x /\ sin (x+2*IZR k*PI) = sin x.
Proof. destruct k as [|p|p]. - replace (x+2*IZR 0*PI) with x by ring. auto. - replace (IZR (Z.pos p)) with (INR (Pos.to_nat p)) by (rewrite INR_IZR_INZ; f_equal; lia). now rewrite cos_period,sin_period.
 - set (y := x+2*IZR (Z.neg p)*PI). assert (E: x = y+2*INR (Pos.to_nat p)*PI). { unfold y. rewrite INR_IZR_INZ. replace (Z.of_nat (Pos.to_nat p)) with (-Z.neg p)%Z by lia. rewrite opp_IZR. ring. } rewrite E. now rewrite cos_period,sin_period. Qed.
Section G.
Context {L:Type} {cb:(L->R)->R->Prop}. Hypothesis C : calg cb.
Notation bd := (@bd L cb).
Lemma cau r F M c : 0<r -> bd r F M -> exists G, bd (r/2) G (2/r*M) /\ isd c F G.
Proof. intros r0 H. destruct (vc1 c) as [v1 v2]. destruct (bd_der C r (r/2) F _ (vc c) ltac:(lra) v1 v2 H) as [G [HG DG]]. exists G. split. replace (r/2) with (r-r/2) by field. eapply (b_le_ (cb:=cb)); [|exact HG]. right. field. lra.
 intros l x0 t. pose proof (DG l (along x0 (vc c) t)) as D. apply (is_derive_ext (fun u => (fun h => F (l,along (along x0 (vc c) t) (vc c) h)) (u-t))). intro u. cbv beta. rewrite along2. do 3 f_equal. ring.
 replace (G (l,along x0 (vc c) t)) with (1*G (l,along x0 (vc c) t)) by ring. apply (is_derive_comp (fun h => F (l,along (along x0 (vc c) t) (vc c) h)) (fun u => u-t)). now rewrite Rminus_eq_0. auto_derive; auto; ring. Qed.
Lemma bd_abs r F M p : 0<=r -> bd r F M -> Rabs (F p)<=M. Proof. intros r0 H. exact (ca_abs _ (bd_calg C r r0) _ _ p H). Qed.
Lemma lipF r F M : 0<r -> bd r F M -> flip F (2/r*M).
Proof. intros r0 H. destruct (cau r F M 0 r0 H) as [G0 [B0 D0]]. destruct (cau r F M 1 r0 H) as [G1 [B1 D1]]. intros l [x1 x2] [y1 y2]. cbn [fst snd].
 pose proof (taf (fun t => F (l,along (y1,x2) (vc 0) t)) (fun t => G0 (l,along (y1,x2) (vc 0) t)) 0 (2/r*M) (x1-y1) (D0 l (y1,x2))) as a. pose proof (taf (fun t => F (l,along (y1,y2) (vc 1) t)) (fun t => G1 (l,along (y1,y2) (vc 1) t)) 0 (2/r*M) (x2-y2) (D1 l (y1,y2))) as b. cbv beta in a,b.
 replace (along (y1,x2) (vc 0) (x1-y1)) with (x1,x2) in a by (unfold along; cbn; f_equal; ring). replace (along (y1,y2) (vc 1) (x2-y2)) with (y1,x2) in b by (unfold along; cbn; f_equal; ring). rewrite along0 in a,b.
 specialize (a ltac:(intros; rewrite Rminus_0_r; apply (bd_abs (r/2)); auto; lra)). specialize (b ltac:(intros; rewrite Rminus_0_r; apply (bd_abs (r/2)); auto; lra)).
 replace (F (l,(x1,x2))-F (l,(y1,y2))) with ((F (l,(x1,x2))-F (l,(y1,x2))-0*(x1-y1))+(F (l,(y1,x2))-F (l,(y1,y2))-0*(x2-y2))) by ring. rewrite Rmult_plus_distr_l. now apply ab_pl. Qed.
Lemma taylor (F G0 G1:L*(R*R)->R) M l x D ka : isd 0 F G0 -> isd 1 F G1 -> 0<=M -> flip G0 M -> flip G1 M -> b2 D ka -> Rabs (F (l,pls x D)-F (l,x)-(G0 (l,x)*fst D+G1 (l,x)*snd D))<=3*M*(ka*ka).
Proof. intros D0 D1 m0 L0 L1 [d1 d2]. destruct x as [x1 x2]. destruct D as [h1 h2]. unfold pls. cbn [fst snd] in *. pose proof (Rabs_pos h1) as p1. pose proof (Rabs_pos h2) as p2.
 pose proof (taf (fun t => F (l,along (x1+h1,x2) (vc 1) t)) (fun t => G1 (l,along (x1+h1,x2) (vc 1) t)) (G1 (l,(x1,x2))) (M*(2*ka)) h2 (D1 l (x1+h1,x2))) as a. pose proof (taf (fun t => F (l,along (x1,x2) (vc 0) t)) (fun t => G0 (l,along (x1,x2) (vc 0) t)) (G0 (l,(x1,x2))) (M*ka) h1 (D0 l (x1,x2))) as b. cbv beta in a,b.
 replace (along (x1+h1,x2) (vc 1) h2) with (x1+h1,x2+h2) in a by (unfold along; cbn; f_equal; ring). replace (along (x1,x2) (vc 0) h1) with (x1+h1,x2) in b by (unfold along; cbn; f_equal; ring). rewrite along0 in a,b.
 assert (a': Rabs (F (l,(x1+h1,x2+h2))-F (l,(x1+h1,x2))-G1 (l,(x1,x2))*h2)<=M*(2*ka)*Rabs h2).
 { apply a. intros t Ht. eapply Rle_trans. apply L1. apply Rmult_le_compat_l; auto. unfold along. cbn [fst snd vc]. replace (x1+h1+t*0-x1) with h1 by ring. replace (x2+t*1-x2) with t by ring. lra. }
 assert (b': Rabs (F (l,(x1+h1,x2))-F (l,(x1,x2))-G0 (l,(x1,x2))*h1)<=M*ka*Rabs h1).
 { apply b. intros t Ht. eapply Rle_trans. apply L0. apply Rmult_le_compat_l; auto. unfold along. cbn [fst snd vc]. replace (x1+t*1-x1) with t by ring. replace (x2+t*0-x2) with 0 by ring. rewrite Rabs_R0. lra. }
 replace (F (l,(x1+h1,x2+h2))-F (l,(x1,x2))-(G0 (l,(x1,x2))*h1+G1 (l,(x1,x2))*h2)) with ((F (l,(x1+h1,x2+h2))-F (l,(x1+h1,x2))-G1 (l,(x1,x2))*h2)+(F (l,(x1+h1,x2))-F (l,(x1,x2))-G0 (l,(x1,x2))*h1)) by ring.
 eapply Rle_trans. apply (ab_pl _ _ _ _ a' b'). assert (k0: 0<=ka) by lra. assert (m1: 0<=M*ka) by now apply Rmult_le_pos. assert (M*(2*ka)*Rabs h2<=M*(2*ka)*ka) by (apply Rmult_le_compat_l; lra). assert (M*ka*Rabs h1<=M*ka*ka) by (apply Rmult_le_compat_l; lra). lra. Qed.
(* les fonctions de bd sont 2pi-periodiques *)
Lemma bd_per r F M l x (m1 m2:Z) : bd r F M -> F (l,(fst x+2*PI*IZR m1,snd x+2*PI*IZR m2)) = F (l,x).
Proof. intros [s [_ [H _]]]. eapply ser_uni; [|apply (H (l,x))]. eapply ser_ext; [|apply (H (l,(fst x+2*PI*IZR m1,snd x+2*PI*IZR m2)))]. intro n. cbv beta. induction (s n) as [|t q IH]. reflexivity. unfold evl in *. cbn [fold_right]. rewrite IH. f_equal. unfold ev. cbn [fst snd].
 assert (E: ph (tk t) (fst x+2*PI*IZR m1,snd x+2*PI*IZR m2) = ph (tk t) x+2*IZR (fst (tk t)*m1+snd (tk t)*m2)*PI) by (unfold ph; cbn [fst snd]; rewrite plus_IZR,!mult_IZR; ring). rewrite E. now destruct (perZ (ph (tk t) x) (fst (tk t)*m1+snd (tk t)*m2)) as [-> ->]. Qed.
End G.
