(* Le cout d'un segment droit parcouru en tournant. *)
From Coq Require Import Reals Lra Lia Psatz Classical. From Coquelicot Require Import Coquelicot. Require Import Outil26 Gen5 Base30 Chaine30 Conc30 Lisse30 Exis30 Euler30 Etat30 Rot30 Triple30 Spin31 Exis31 Conc31 Rel31 Topo31 Lisse31 Relie31 RotS31 Coupe31 Seg31. Open Scope R_scope.
Definition nd e x y := s1 e (dfr x y)^2+s2 e (dfr x y)^2.
Definition t3 (f:nat->R) := f 0%nat+f 1%nat+f 2%nat.
Lemma nsq e z : ns e z^2 = s1 e z^2+s2 e z^2. Proof. unfold ns,nr. rewrite pow2_sqrt. reflexivity. pose proof (pow2_ge_0 (s1 e z)). pose proof (pow2_ge_0 (s2 e z)). lra. Qed.
Lemma W1_e dl z : W 1 1 1 dl z = t3 (fun e => /ns e z+dl*/ns e z^2). Proof. unfold W,tr,t3,mu. cbn [Nat.eqb]. ring. Qed.
Lemma QJ v : Q1 v (Jx v) = 0. Proof. rewrite Q1_e. unfold Jx. field. Qed.
Lemma QJl x y t : Q1 (dfr x y) (Jx (ligne x y t)) = Q1 (dfr x y) (Jx x). Proof. rewrite !Q1_e. unfold Jx,ligne,dfr. field. Qed.
Lemma Kl x y t : K1 (ligne x y t) = K1 x+t*Q1 x (dfr x y)+t^2*K1 (dfr x y). Proof. rewrite !K1_e,Q1_e. unfold ligne,dfr. field. Qed.
Lemma nl e x y t : ns e (ligne x y t)^2 = ns e x^2+t*(ns e y^2-ns e x^2-nd e x y)+t^2*nd e x y.
Proof. rewrite !nsq. destruct (ligne_s e x y t) as [-> ->]. unfold nd. assert (E: s1 e (dfr x y) = s1 e y-s1 e x /\ s2 e (dfr x y) = s2 e y-s2 e x) by (unfold dfr; destruct e as [|[|e]]; cbn [s1 s2]; split; ring). destruct E as [-> ->]. ring. Qed.
Lemma crw (ch x y:R->R) t : continuous ch t -> continuous x t -> continuous y t -> continuous (fun t => cos (ch t/4)*x t-sin (ch t/4)*y t) t /\ continuous (fun t => sin (ch t/4)*x t+cos (ch t/4)*y t) t.
Proof. intros H X Y. assert (C4: continuous (fun t => ch t/4) t). { unfold Rdiv. apply (ctm ch (fun _ => /4)); auto. apply continuous_const. } destruct (ccs (fun t => ch t/4) t C4) as [c s]. split. now apply crm. now apply crp. Qed.
Theorem segR dl h x y phi tau th (al be ga:nat->R) : 0<=dl -> 0<=h -> relS x -> relS y -> (forall e, (e<3)%nat -> 0<dt e x y) -> 0<xi x y -> 0<th ->
 (forall e, (e<3)%nat -> forall t, 0<=t<=1 -> /ns e (ligne x y t)<=al e-be e*ns e (ligne x y t)^2 /\ /ns e (ligne x y t)^2<=ga e) ->
 atteintS 1 1 1 dl h (rotS phi x) (rotS (phi+tau) y) (K1 (dfr x y)/th+tau*Q1 (dfr x y) (Jx x)/th+tau^2/th*((K1 x+K1 y)/2-K1 (dfr x y)/6)+th*(t3 (fun e => al e-be e*((ns e x^2+ns e y^2)/2-nd e x y/6))+dl*t3 ga+h)).
Proof. intros d0 h0 Rx Ry Hd Hx th0 Hc. destruct (segS x y Rx Ry Hd Hx) as [g [G4 [G1 [G2 [G3 [E0 E1]]]]]].
 assert (o1: 0<1) by lra. set (ch := fun t => phi+tau*t). set (v := dfr x y). set (p := fun t => rotS (ch t) (g t)). set (p' := fun t => tourne (ch t) tau (ligne x y t) v).
 set (A := K1 v/th+tau*Q1 v (Jx x)/th). set (N0 := fun e => ns e x^2). set (N1 := fun e => ns e y^2-ns e x^2-nd e x y). set (N2 := fun e => nd e x y).
 set (B0 := t3 (fun e => al e-be e*N0 e)+dl*t3 ga+h). set (B1 := t3 (fun e => be e*N1 e)). set (B2 := t3 (fun e => be e*N2 e)).
 set (G' := fun t => A+tau^2/th*(K1 x+t*Q1 x v+t^2*K1 v)+th*(B0-t*B1-t^2*B2)).
 set (G := fun t => t*A+tau^2/th*(t*K1 x+t^2/2*Q1 x v+t^3/3*K1 v)+th*(t*B0-t^2/2*B1-t^3/3*B2)).
 assert (Dch: forall t, is_derive ch t tau) by (intro t; unfold ch; auto_derive; auto; ring).
 assert (Cch: forall t, continuous ch t) by (intro t; apply (ex_derive_continuous ch); eexists; apply Dch).
 assert (P4: forall t i, (i<4)%nat -> rot (ch t) (ligne x y t) i = p t i). { intros t i Hi. unfold p. rewrite (rotS_10 (ch t) (g t) i) by lia. do 4 (destruct i as [|i]; [cbn [rot]; rewrite !G4 by lia; reflexivity|]). lia. }
 assert (Dl: forall t i, (i<4)%nat -> is_derive (fun t => ligne x y t i) t (v i)). { intros t i Hi. unfold ligne,v,dfr. auto_derive; auto. ring. }
 assert (F: atteintS 1 1 1 dl h (p 0) (p 1) (G 1-G 0)).
 { apply (aS_ab 1 1 1 o1 o1 o1 dl h 0 1 p p' (fun _ => th) G G'); auto; try lra.
   - intros u Hu i Hi. apply (is_derive_ext (fun t => rot (ch t) (ligne x y t) i)). intro t. now apply P4. apply (tourne_d ch tau (ligne x y) v u); auto.
   - intros u Hu i Hi. apply (tourne_c ch (fun _ => tau) (ligne x y) (fun _ => v)); auto. apply continuous_const. intros j Hj. apply (ex_derive_continuous (fun t => ligne x y t j)). eexists. now apply Dl. intros j Hj. apply continuous_const.
   - intros u Hu i Hi. apply (continuous_ext (fun t => rot (ch t) (g t) i)). intro t. symmetry. now apply rotS_10. apply rot_c; auto.
   - intros u Hu. exact (proj1 (rotS_relS (ch u) (g u) (G1 u Hu))).
   - intros u Hu. exact (proj2 (rotS_relS (ch u) (g u) (G1 u Hu))).
   - intros u Hu. destruct (G2 u Hu) as [c1 [c2 [c3 c4]]]. destruct (crw ch _ _ u (Cch u) c1 c2) as [q1 q2]. destruct (crw ch _ _ u (Cch u) c3 c4) as [q3 q4]. split; [exact q1|split; [exact q2|split; [exact q3|exact q4]]].
   - intros u Hu. apply continuous_const.
   - intros u Hu. unfold G,G'. auto_derive; auto. field. lra.
   - intros u Hu. unfold p',G'. rewrite Kq_tourne by exact o1. unfold p. rewrite rotS_W,W1_e. unfold v. rewrite QJl,Kl.
     assert (Ns: forall e, (e<3)%nat -> /ns e (g u)+dl*/ns e (g u)^2<=al e-be e*(N0 e+u*N1 e+u^2*N2 e)+dl*ga e).
     { intros e He. assert (E4: ext4 (g u) (ligne x y u)) by (intros i Hi; now apply G4). destruct (s_ext e _ _ E4) as [_ [_ ->]]. destruct (Hc e He u Hu) as [P Q]. rewrite nl in P. unfold N0,N1,N2. apply (Rmult_le_compat_l dl) in Q; auto. lra. }
     pose proof (Ns 0%nat ltac:(lia)) as n0. pose proof (Ns 1%nat ltac:(lia)) as n1. pose proof (Ns 2%nat ltac:(lia)) as n2. set (Wg := t3 (fun e => /ns e (g u)+dl*/ns e (g u)^2)).
     assert (WB: Wg+h<=B0-u*B1-u^2*B2) by (unfold Wg,B0,B1,B2,t3; lra).
     apply (Rmult_le_compat_l th) in WB; [|lra]. unfold A. fold v. replace ((K1 v+tau*Q1 v (Jx x)+tau^2*(K1 x+u*Q1 x v+u^2*K1 v))/th) with (K1 v/th+tau*Q1 v (Jx x)/th+tau^2/th*(K1 x+u*Q1 x v+u^2*K1 v)) by (field; lra). lra. }
 apply (aS_ext 1 1 1 dl h (p 0) (p 1)).
 - unfold p,ch. replace (phi+tau*0) with phi by ring. now apply rotS_ext.
 - unfold p,ch. replace (phi+tau*1) with (phi+tau) by ring. now apply rotS_ext.
 - eapply aS_le; [|exact F]. right. unfold G,A,B0,B1,B2,N0,N1,N2,t3. fold v. assert (Ky': K1 y = K1 x+Q1 x v+K1 v) by (unfold v; rewrite !K1_e,Q1_e; unfold dfr; field). rewrite Ky'. field. lra. Qed.
