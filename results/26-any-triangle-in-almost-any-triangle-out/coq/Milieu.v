(* L'etat au milieu, entre les deux rencontres : les corps 1 et 3 ont les vitesses (sqrt Y,0) et (r1,r2), avec r1^2+r2^2 = X, et l'energie cinetique vaut 1/2.
   Et un petit calcul de continuite pour les fonctions de quatre parametres. *)
From Coq Require Import Reals Lra Lia Psatz. From Coquelicot Require Import Coquelicot. Require Import Outil26 Kep. Open Scope R_scope.
Definition ct (g:(nat->R)->R) (z:nat->R) := forall h, 0<h -> exists r, 0<r /\ forall z', (forall i, (i<4)%nat -> Rabs (z' i-z i)<=r) -> Rabs (g z'-g z)<=h.
Lemma ct_c c z : ct (fun _ => c) z. Proof. intros h Hh. exists 1. split. lra. intros. rewrite Rminus_diag_eq,Rabs_R0 by auto. lra. Qed.
Lemma ct_p i z : (i<4)%nat -> ct (fun z => z i) z. Proof. intros Hi h Hh. exists h. split; auto. Qed.
Lemma ct_f (f:R->R) g z : continuous f (g z) -> ct g z -> ct (fun z => f (g z)) z.
Proof. intros C G h Hh. destruct (proj1 (filterlim_locally f (f (g z))) C (mkposreal h Hh)) as [d Hd]. pose proof (cond_pos d). destruct (G (d/2) ltac:(lra)) as [r [r0 R0]]. exists r. split; auto. intros z' Hz. specialize (Hd (g z')). apply Rlt_le. apply Hd. change (Rabs (g z'-g z)<d). specialize (R0 z' Hz). lra. Qed.
Lemma ct_two f g z a b : 0<a -> 0<b -> ct f z -> ct g z -> exists r, 0<r /\ forall z', (forall i, (i<4)%nat -> Rabs (z' i-z i)<=r) -> Rabs (f z'-f z)<=a /\ Rabs (g z'-g z)<=b.
Proof. intros Ha Hb F G. destruct (F a Ha) as [r1 [R1 H1]]. destruct (G b Hb) as [r2 [R2 H2]]. exists (Rmin r1 r2). split. now apply Rmin_glb_lt. intros z' Hz. pose proof (Rmin_l r1 r2). pose proof (Rmin_r r1 r2). split; [apply H1|apply H2]; intros i Hi; specialize (Hz i Hi); lra. Qed.
Lemma ct_plus f g z : ct f z -> ct g z -> ct (fun z => f z+g z) z.
Proof. intros F G h Hh. destruct (ct_two f g z (h/2) (h/2) ltac:(lra) ltac:(lra) F G) as [r [r0 H]]. exists r. split; auto. intros z' Hz. destruct (H z' Hz). replace (f z'+g z'-(f z+g z)) with ((f z'-f z)+(g z'-g z)) by ring. replace h with (h/2+h/2) by field. now apply ab2. Qed.
Lemma ct_mult f g z : ct f z -> ct g z -> ct (fun z => f z*g z) z.
Proof. intros F G h Hh. pose proof (Rabs_pos (f z)) as Fp. pose proof (Rabs_pos (g z)) as Gp. set (a := Rmin 1 (h/2/(Rabs (g z)+1))). assert (A1: 0<h/2/(Rabs (g z)+1)) by (apply Rdiv_lt_0_compat; lra). assert (a0: 0<a) by (apply Rmin_glb_lt; lra). assert (b0: 0<h/2/(Rabs (f z)+1)) by (apply Rdiv_lt_0_compat; lra).
 destruct (ct_two f g z a (h/2/(Rabs (f z)+1)) a0 b0 F G) as [r [r0 H]]. exists r. split; auto. intros z' Hz. destruct (H z' Hz) as [H1 H2]. pose proof (Rmin_l 1 (h/2/(Rabs (g z)+1))) as m1. pose proof (Rmin_r 1 (h/2/(Rabs (g z)+1))) as m2. fold a in m1,m2.
 replace (f z'*g z'-f z*g z) with ((f z'-f z)*g z+f z'*(g z'-g z)) by ring. assert (Fz: Rabs (f z')<=Rabs (f z)+1). { replace (f z') with (f z+(f z'-f z)) by ring. eapply Rle_trans. apply Rabs_triang. lra. }
 replace h with (h/2+h/2) by field. apply ab2. apply Rle_trans with (h/2/(Rabs (g z)+1)*(Rabs (g z)+1)). apply abm; lra. right. field. lra. apply Rle_trans with ((Rabs (f z)+1)*(h/2/(Rabs (f z)+1))). now apply abm. right. field. lra. Qed.
Lemma ct_ext f g z : (forall z, f z = g z) -> ct f z -> ct g z. Proof. intros E F h Hh. destruct (F h Hh) as [r [r0 H]]. exists r. split; auto. intros z' Hz. rewrite <- !E. auto. Qed.
Lemma ct_opp f z : ct f z -> ct (fun z => -f z) z. Proof. intro F. apply (ct_ext (fun z => -1*f z)). intro; ring. apply ct_mult; auto. apply ct_c. Qed.
Lemma ct_minus f g z : ct f z -> ct g z -> ct (fun z => f z-g z) z. Proof. intros F G. apply (ct_ext (fun z => f z+-g z)). intro; ring. apply ct_plus; auto. now apply ct_opp. Qed.
Lemma ct_inv f z : f z<>0 -> ct f z -> ct (fun z => /f z) z. Proof. intros N F. apply (ct_f Rinv f z); auto. apply (cont_d _ _ (-1/(f z)^2)). auto_derive; auto. field. auto. Qed.
Lemma ct_div f g z : g z<>0 -> ct f z -> ct g z -> ct (fun z => f z/g z) z. Proof. intros. apply ct_mult; auto. now apply ct_inv. Qed.
Lemma ct_sq f z : ct f z -> ct (fun z => f z^2) z. Proof. intro F. apply (ct_ext (fun z => f z*f z)). intro; ring. now apply ct_mult. Qed.
Lemma ct_sqrt f z : ct f z -> ct (fun z => sqrt (f z)) z. Proof. intro F. apply (ct_f sqrt f z); auto. apply continuous_sqrt. Qed.
Lemma ct_nr f g z : ct f z -> ct g z -> ct (fun z => nr (f z) (g z)) z. Proof. intros. unfold nr. apply (ct_sqrt (fun z => f z^2+g z^2)). apply ct_plus; now apply ct_sq. Qed.
Section Mi.
Variables m1 m2 m3 sg : R. Hypotheses (M1 : 0<m1) (M2 : 0<m2) (M3 : 0<m3) (Hsg : sg = 1 \/ sg = -1).
Definition dd X Y := (m2*(1-m1*Y-m3*X)-m1^2*Y-m3^2*X)/(2*m1*m3).
Definition bon X Y := 0<X /\ 0<Y /\ 0<X*Y-dd X Y^2.
Definition r1 X Y := dd X Y/sqrt Y. Definition r2 X Y := sg*sqrt (X*Y-dd X Y^2)/sqrt Y.
Definition vx X Y := -(m1*sqrt Y+m3*r1 X Y)/m2. Definition vy X Y := -(m3*r2 X Y)/m2.
Definition Px X Y := r1 X Y-vx X Y. Definition Py X Y := r2 X Y-vy X Y. Definition Wx X Y := sqrt Y-vx X Y. Definition Wy X Y := -vy X Y.
Lemma sg2 : sg*sg = 1. Proof. destruct Hsg as [->| ->]; ring. Qed.
Lemma rr X Y : bon X Y -> r1 X Y^2+r2 X Y^2 = X /\ sqrt Y*sqrt Y = Y /\ 0<sqrt Y /\ r1 X Y*sqrt Y = dd X Y.
Proof. intros [HX [HY HD]]. assert (S0: 0<sqrt Y) by now apply sqrt_lt_R0. assert (S1: sqrt Y*sqrt Y = Y) by (apply sqrt_sqrt; lra). assert (S2: sqrt (X*Y-dd X Y^2)*sqrt (X*Y-dd X Y^2) = X*Y-dd X Y^2) by (apply sqrt_sqrt; lra). split; [|split; [|split]]; auto; unfold r1,r2.
 - replace ((dd X Y/sqrt Y)^2+(sg*sqrt (X*Y-dd X Y^2)/sqrt Y)^2) with ((dd X Y^2+(sg*sg)*(sqrt (X*Y-dd X Y^2)*sqrt (X*Y-dd X Y^2)))/(sqrt Y*sqrt Y)) by (field; lra). rewrite sg2,S1,S2. field. lra. - field. lra. Qed.
Lemma ener X Y : bon X Y -> m1*Y+m2*(vx X Y^2+vy X Y^2)+m3*X = 1.
Proof. intro H. destruct (rr X Y H) as [R1 [R2 [R3 R4]]]. unfold vx,vy. replace (m2*((-(m1*sqrt Y+m3*r1 X Y)/m2)^2+(-(m3*r2 X Y)/m2)^2)) with ((m1^2*(sqrt Y*sqrt Y)+2*m1*m3*(r1 X Y*sqrt Y)+m3^2*(r1 X Y^2+r2 X Y^2))/m2) by (field; lra). rewrite R1,R2,R4. unfold dd. field. lra. Qed.
(* la paire 2-3 et le corps 1, puis la paire 1-2 et le corps 3 *)
Lemma cote_f X Y : bon X Y -> m2*m3/(m2+m3)*(Px X Y^2+Py X Y^2)+m1*(m1+m2+m3)/(m2+m3)*Y = 1.
Proof. intro H. pose proof (ener X Y H) as E. destruct (rr X Y H) as [R1 [R2 [R3 R4]]].
 assert (G: forall a r s v w, v = -(m1*a+m3*r)/m2 -> w = -(m3*s)/m2 -> m2*m3/(m2+m3)*((r-v)^2+(s-w)^2)+m1*(m1+m2+m3)/(m2+m3)*(a*a) = m1*(a*a)+m2*(v^2+w^2)+m3*(r^2+s^2)) by (intros; subst; field; lra).
 specialize (G (sqrt Y) (r1 X Y) (r2 X Y) (vx X Y) (vy X Y) eq_refl eq_refl). rewrite R1,R2,E in G. exact G. Qed.
Lemma cote_p X Y : bon X Y -> m1*m2/(m1+m2)*(Wx X Y^2+Wy X Y^2)+m3*(m1+m2+m3)/(m1+m2)*X = 1.
Proof. intro H. pose proof (ener X Y H) as E. destruct (rr X Y H) as [R1 [R2 [R3 R4]]].
 assert (G: forall a r s v w, v = -(m1*a+m3*r)/m2 -> w = -(m3*s)/m2 -> m1*m2/(m1+m2)*((a-v)^2+(-w)^2)+m3*(m1+m2+m3)/(m1+m2)*(r^2+s^2) = m1*(a*a)+m2*(v^2+w^2)+m3*(r^2+s^2)) by (intros; subst; field; lra).
 specialize (G (sqrt Y) (r1 X Y) (r2 X Y) (vx X Y) (vy X Y) eq_refl eq_refl). rewrite R1,R2,E in G. exact G. Qed.
Lemma centre_f X Y : (m2+m3)/(m1+m2+m3)*(Wx X Y-m3/(m2+m3)*Px X Y) = sqrt Y /\ (m2+m3)/(m1+m2+m3)*(Wy X Y-m3/(m2+m3)*Py X Y) = 0.
Proof. unfold Wx,Wy,Px,Py,vx,vy. split; field; lra. Qed.
Lemma centre_p X Y : (m1+m2)/(m1+m2+m3)*(Px X Y-m1/(m1+m2)*Wx X Y) = r1 X Y /\ (m1+m2)/(m1+m2+m3)*(Py X Y-m1/(m1+m2)*Wy X Y) = r2 X Y.
Proof. unfold Wx,Wy,Px,Py,vx,vy. split; field; lra. Qed.
Lemma PW X Y : bon X Y -> 0<Px X Y^2+Py X Y^2 /\ 0<Wx X Y^2+Wy X Y^2 /\ r2 X Y<>0.
Proof. intro H. destruct (rr X Y H) as [R1 [R2 [R3 R4]]]. destruct H as [HX [HY HD]]. assert (S: r2 X Y<>0). { unfold r2. assert (0<sqrt (X*Y-dd X Y^2)) by now apply sqrt_lt_R0. unfold Rdiv. apply Rmult_integral_contrapositive_currified. apply Rmult_integral_contrapositive_currified. destruct Hsg; lra. lra. apply Rinv_neq_0_compat. lra. }
 assert (Q: 0<r2 X Y^2) by (rewrite <- (pow2_abs); apply pow_lt; now apply Rabs_pos_lt). split; [|split; auto].
 - assert (E: Py X Y = r2 X Y*((m2+m3)/m2)) by (unfold Py,vy; field; lra). assert (0<((m2+m3)/m2)^2) by (apply pow_lt,Rdiv_lt_0_compat; lra). rewrite E. replace ((r2 X Y*((m2+m3)/m2))^2) with (r2 X Y^2*((m2+m3)/m2)^2) by ring. pose proof (pow2_ge_0 (Px X Y)). assert (0<r2 X Y^2*((m2+m3)/m2)^2) by now apply Rmult_lt_0_compat. lra.
 - assert (E: Wy X Y = r2 X Y*(m3/m2)) by (unfold Wy,vy; field; lra). assert (0<(m3/m2)^2) by (apply pow_lt,Rdiv_lt_0_compat; lra). rewrite E. replace ((r2 X Y*(m3/m2))^2) with (r2 X Y^2*(m3/m2)^2) by ring. pose proof (pow2_ge_0 (Wx X Y)). assert (0<r2 X Y^2*(m3/m2)^2) by now apply Rmult_lt_0_compat. lra. Qed.
(* continuite, comme fonctions de quatre parametres dont les deux premiers sont X et Y *)
Section Ct.
Variable y : nat->R. Hypothesis Hy : bon (y 0%nat) (y 1%nat).
Notation X_ := (fun y:nat->R => y 0%nat). Notation Y_ := (fun y:nat->R => y 1%nat).
Lemma ct_dd : ct (fun y => dd (y 0%nat) (y 1%nat)) y.
Proof. pose proof (ct_p 0 y ltac:(lia)) as X. pose proof (ct_p 1 y ltac:(lia)) as Y. unfold dd. apply ct_mult; [|apply ct_c]. repeat first [apply ct_minus|apply ct_mult|apply ct_c|assumption]. Qed.
Lemma ct_sY : ct (fun y => sqrt (y 1%nat)) y. Proof. apply (ct_sqrt (fun y => y 1%nat)). apply ct_p. lia. Qed.
Lemma sY0 : sqrt (y 1%nat)<>0. Proof. destruct (rr _ _ Hy) as [_ [_ [H _]]]. lra. Qed.
Lemma ct_r1 : ct (fun y => r1 (y 0%nat) (y 1%nat)) y. Proof. unfold r1. apply (ct_div (fun y => dd (y 0%nat) (y 1%nat)) (fun y => sqrt (y 1%nat))). apply sY0. apply ct_dd. apply ct_sY. Qed.
Lemma ct_r2 : ct (fun y => r2 (y 0%nat) (y 1%nat)) y. Proof. unfold r2. apply (ct_div (fun y => sg*sqrt (y 0%nat*y 1%nat-dd (y 0%nat) (y 1%nat)^2)) (fun y => sqrt (y 1%nat))). apply sY0. apply ct_mult. apply ct_c. apply (ct_sqrt (fun y => y 0%nat*y 1%nat-dd (y 0%nat) (y 1%nat)^2)). apply ct_minus. apply ct_mult; apply ct_p; lia. apply (ct_sq (fun y => dd (y 0%nat) (y 1%nat))). apply ct_dd. apply ct_sY. Qed.
Lemma ct_vx : ct (fun y => vx (y 0%nat) (y 1%nat)) y. Proof. unfold vx. apply (ct_mult (fun y => -(m1*sqrt (y 1%nat)+m3*r1 (y 0%nat) (y 1%nat))) (fun _ => /m2)); [|apply ct_c]. apply (ct_opp (fun y => m1*sqrt (y 1%nat)+m3*r1 (y 0%nat) (y 1%nat))). apply ct_plus; (apply ct_mult; [apply ct_c|]). apply ct_sY. apply ct_r1. Qed.
Lemma ct_vy : ct (fun y => vy (y 0%nat) (y 1%nat)) y. Proof. unfold vy. apply (ct_mult (fun y => -(m3*r2 (y 0%nat) (y 1%nat))) (fun _ => /m2)); [|apply ct_c]. apply (ct_opp (fun y => m3*r2 (y 0%nat) (y 1%nat))). apply ct_mult; [apply ct_c|]. apply ct_r2. Qed.
Lemma ct_PW : ct (fun y => Px (y 0%nat) (y 1%nat)) y /\ ct (fun y => Py (y 0%nat) (y 1%nat)) y /\ ct (fun y => Wx (y 0%nat) (y 1%nat)) y /\ ct (fun y => Wy (y 0%nat) (y 1%nat)) y.
Proof. pose proof ct_vx. pose proof ct_vy. unfold Px,Py,Wx,Wy. repeat split. apply ct_minus; auto. apply ct_r1. apply ct_minus; auto. apply ct_r2. apply ct_minus; auto. apply ct_sY. now apply ct_opp. Qed.
(* une petite boite autour de y ou tout reste bon *)
Lemma ct_bon : exists r, 0<r /\ forall y', (forall i, (i<4)%nat -> Rabs (y' i-y i)<=r) -> bon (y' 0%nat) (y' 1%nat).
Proof. destruct Hy as [HX [HY HD]]. assert (C: ct (fun y => y 0%nat*y 1%nat-dd (y 0%nat) (y 1%nat)^2) y). { apply ct_minus. apply ct_mult; apply ct_p; lia. apply (ct_sq (fun y => dd (y 0%nat) (y 1%nat))). apply ct_dd. }
 destruct (C ((y 0%nat*y 1%nat-dd (y 0%nat) (y 1%nat)^2)/2) ltac:(lra)) as [r [r0 H]]. exists (Rmin r (Rmin (y 0%nat/2) (y 1%nat/2))). split. repeat apply Rmin_glb_lt; lra. intros y' H'. pose proof (Rmin_l r (Rmin (y 0%nat/2) (y 1%nat/2))). pose proof (Rmin_r r (Rmin (y 0%nat/2) (y 1%nat/2))). pose proof (Rmin_l (y 0%nat/2) (y 1%nat/2)). pose proof (Rmin_r (y 0%nat/2) (y 1%nat/2)).
 pose proof (H' 0%nat ltac:(lia)) as A0. pose proof (H' 1%nat ltac:(lia)) as A1. specialize (H y' ltac:(intros i Hi; specialize (H' i Hi); lra)). cbv beta in H. apply ab_ in A0. apply ab_ in A1. apply ab_ in H. unfold bon. lra. Qed.
End Ct.
End Mi.
