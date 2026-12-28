(* Un morceau du chemin concurrent : cotes l (u^2 z + d (c + s u^3)), et son cout exact, cote par cote. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool Classical. From Coquelicot Require Import Coquelicot.
Require Import Outil26 Gen5 Base30 Chaine30 Conc30 Exis30 Lisse30 Euler30 Flot30 Conv30 Etat30 Limite30 Rot30 Donnee30 Taille30 Triple30 Lcb30 Paire30 Relev35 Cout35 Depart35. Open Scope R_scope.
Section C.
Variables m1 m2 m3 : R. Hypotheses (M1 : 0<m1) (M2 : 0<m2) (M3 : 0<m3).
Notation Kq := (Kq m1 m2 m3). Notation W := (W m1 m2 m3). Notation Ms := (Ms m1 m2 m3). Notation mu := (mu m1 m2 m3). Notation attl := (attl m1 m2 m3).
Section P.
Variables (h l Tc C0 kp d0 d1:R) (z:vec). Hypotheses (h0 : 0<=h) (l0 : 0<l) (T0 : 0<Tc) (EC : C0*(Ms*Tc) = l*l) (ET : 9*Tc = 2*C0*l) (k2 : kp*kp = 1).
Definition dde (e:nat) := match e with 0%nat => d0 | 1%nat => d1 | _ => d0-d1 end.
(* position : c1 c2 s1_ s2_ decrivent la ligne brisee sur ce morceau *)
Definition pos (c1 c2 a1 a2:R) (u:R) : vec := fun i => match i with 0%nat => l*(u^2*z 0%nat+d0*(c1+a1*u^3)) | 1%nat => l*(u^2*z 1%nat+d0*(kp*(c2+a2*u^3))) | 2%nat => l*(u^2*z 2%nat+d1*(c1+a1*u^3)) | 3%nat => l*(u^2*z 3%nat+d1*(kp*(c2+a2*u^3))) | _ => 0 end.
Definition posd (a1 a2:R) (u:R) : vec := fun i => match i with 0%nat => l*(2*u*z 0%nat+d0*(a1*(3*u^2))) | 1%nat => l*(2*u*z 1%nat+d0*(kp*(a2*(3*u^2)))) | 2%nat => l*(2*u*z 2%nat+d1*(a1*(3*u^2))) | 3%nat => l*(2*u*z 3%nat+d1*(kp*(a2*(3*u^2)))) | _ => 0 end.
Lemma pos_s e c1 c2 a1 a2 u : s1 e (pos c1 c2 a1 a2 u) = l*(u^2*s1 e z+dde e*(c1+a1*u^3)) /\ s2 e (pos c1 c2 a1 a2 u) = l*(u^2*s2 e z+dde e*(kp*(c2+a2*u^3))).
Proof. destruct e as [|[|e]]; cbn [s1 s2 pos dde]; split; ring. Qed.
Lemma posd_s e a1 a2 u : s1 e (posd a1 a2 u) = l*(2*u*s1 e z+dde e*(a1*(3*u^2))) /\ s2 e (posd a1 a2 u) = l*(2*u*s2 e z+dde e*(kp*(a2*(3*u^2)))).
Proof. destruct e as [|[|e]]; cbn [s1 s2 posd dde]; split; ring. Qed.
Definition nh e c1 c2 a1 a2 u := nr (u^2*s1 e z+dde e*(c1+a1*u^3)) (u^2*s2 e z+dde e*(kp*(c2+a2*u^3))).
Lemma pos_n e c1 c2 a1 a2 u : ns e (pos c1 c2 a1 a2 u) = l*nh e c1 c2 a1 a2 u.
Proof. unfold ns,nh. destruct (pos_s e c1 c2 a1 a2 u) as [-> ->]. set (x := u^2*s1 e z+_). set (y := u^2*s2 e z+_). apply Rsqr_inj. apply nr0. apply Rmult_le_pos; [lra|apply nr0]. unfold Rsqr. rewrite nr2. replace (l*nr x y*(l*nr x y)) with (l*l*(nr x y*nr x y)) by ring. rewrite nr2. ring. Qed.
Definition nz e := s1 e z^2+s2 e z^2.
Definition ke e a1 a2 u := dde e*(s1 e z*a1+s2 e z*(kp*a2))*u^2+dde e^2*(a1^2+a2^2)/2*u^3.
Definition S3 (f:nat->R) := mu 0*f 0%nat+mu 1*f 1%nat+mu 2*f 2%nat.
Theorem piece c1 c2 a1 a2 al be (B:nat->R) X : 0<al<be -> (forall e, (e<3)%nat -> forall u, al<=u<=be -> 0<nh e c1 c2 a1 a2 u /\ 2/3*u^2/nh e c1 c2 a1 a2 u<=B e) -> rel X -> ext4 X (pos c1 c2 a1 a2 al) ->
 exists Z, rel Z /\ ext4 Z (pos c1 c2 a1 a2 be) /\ attl h X Z (C0*S3 (fun e => (2/3*nz e+B e)*(be-al)+(ke e a1 a2 be-ke e a1 a2 al))+h*Tc*(be^3-al^3)).
Proof. intros Hab HB RX EX. pose proof (Ms0 m1 m2 m3 M1 M2 M3) as sp. assert (C00: 0<C0). { apply Rnot_le_lt. intro L. assert (0<Ms*Tc) by now apply Rmult_lt_0_compat. assert (0<l*l) by now apply Rmult_lt_0_compat. assert (C0*(Ms*Tc)<=0) by (apply Rmult_le_0_r; lra). lra. }
 assert (Dp: forall u i, (i<4)%nat -> is_derive (fun u => pos c1 c2 a1 a2 u i) u (posd a1 a2 u i)) by (intro u; apply q4; cbn [pos posd]; auto_derive; auto; ring).
 destruct (relever (pos c1 c2 a1 a2) al be X) as [P [P1 [P2 [P3 P4]]]]; auto. lra. { intros u Hu i Hi. eapply cont_d. now apply Dp. } { intros u Hu e He. rewrite pos_n. apply Rmult_lt_0_compat; auto. now apply (HB e He u Hu). }
 exists (P be). split. apply P2; lra. split. intros i Hi. now apply P1. apply (attl_ext m1 m2 m3 h (P al) (P be)); auto. intros i Hi; reflexivity.
 set (k := fun u => C0*S3 (fun e => ke e a1 a2 u)+h*Tc*u^3). set (k' := fun u => C0*S3 (fun e => 2*(dde e*(s1 e z*a1+s2 e z*(kp*a2)))*u+3*(dde e^2*(a1^2+a2^2)/2)*u^2)+h*Tc*(3*u^2)). set (c := C0*S3 (fun e => 2/3*nz e+B e)).
 replace (C0*S3 (fun e => (2/3*nz e+B e)*(be-al)+(ke e a1 a2 be-ke e a1 a2 al))+h*Tc*(be^3-al^3)) with (c*(be-al)+(k be-k al)) by (unfold c,k,S3; ring).
 apply (attl_chemin m1 m2 m3 M1 M2 M3 h al be P (posd a1 a2) (fun u => 3*Tc*u^2) k k'); auto; try lra.
 - intros u Hu i Hi. apply (is_derive_ext (fun u => pos c1 c2 a1 a2 u i)). intro v. symmetry. now apply P1. now apply Dp.
 - intros u Hu. apply q4; cbn [posd]; eapply cont_d; auto_derive; auto.
 - intros u Hu. assert (0<u^2) by (apply pow_lt; lra). apply Rmult_lt_0_compat; lra.
 - intros u Hu. eapply cont_d. auto_derive; auto.
 - intros u Hu. unfold k,k',S3,ke. auto_derive; auto. cbn [s1 s2 dde Base30.mu]. field.
 - intros u Hu. assert (u0: 0<u) by lra. assert (u2: 0<u^2) by now apply pow_lt. rewrite (W_ext m1 m2 m3 0 (P u) (pos c1 c2 a1 a2 u)) by (intros i Hi; now apply P1).
   assert (EK: Kq (posd a1 a2 u)/(3*Tc*u^2) = C0*S3 (fun e => 2/3*nz e+(2*(dde e*(s1 e z*a1+s2 e z*(kp*a2)))*u+3*(dde e^2*(a1^2+a2^2)/2)*u^2))).
   { apply (Rmult_eq_reg_r (3*Tc*u^2*(2*Ms))). 2:{ apply Rgt_not_eq. repeat apply Rmult_lt_0_compat; lra. } unfold Rdiv at 1. replace (Kq (posd a1 a2 u)*/(3*Tc*u^2)*(3*Tc*u^2*(2*Ms))) with (Kq (posd a1 a2 u)*(2*Ms)) by (field; split; lra).
     replace (C0*S3 (fun e => 2/3*nz e+(2*(dde e*(s1 e z*a1+s2 e z*(kp*a2)))*u+3*(dde e^2*(a1^2+a2^2)/2)*u^2))*(3*Tc*u^2*(2*Ms))) with (C0*(Ms*Tc)*(6*u^2*S3 (fun e => 2/3*nz e+(2*(dde e*(s1 e z*a1+s2 e z*(kp*a2)))*u+3*(dde e^2*(a1^2+a2^2)/2)*u^2)))) by ring. rewrite EC.
     assert (Q: forall e, s1 e (posd a1 a2 u)^2+s2 e (posd a1 a2 u)^2 = l*l*(6*u^2*(2/3*nz e+(2*(dde e*(s1 e z*a1+s2 e z*(kp*a2)))*u+3*(dde e^2*(a1^2+a2^2)/2)*u^2)))). { intro e. destruct (posd_s e a1 a2 u) as [-> ->]. unfold nz. replace ((l*(2*u*s1 e z+dde e*(a1*(3*u^2))))^2+(l*(2*u*s2 e z+dde e*(kp*(a2*(3*u^2)))))^2) with (l*l*(4*u^2*(s1 e z^2+s2 e z^2)+12*u^3*dde e*(s1 e z*a1+s2 e z*(kp*a2))+9*u^4*dde e^2*(a1^2+kp*kp*a2^2))) by ring. rewrite k2. field. }
     unfold Base30.Kq,tr. rewrite !Q. unfold S3. field. lra. }
   assert (EW: 3*Tc*u^2*W 0 (pos c1 c2 a1 a2 u)<=C0*S3 B). { unfold Base30.W,tr. rewrite !pos_n. assert (Q: forall e, (e<3)%nat -> 3*Tc*u^2*(mu e*(/(l*nh e c1 c2 a1 a2 u)+0*/(l*nh e c1 c2 a1 a2 u)^2))<=C0*(mu e*B e)).
     { intros e He. destruct (HB e He u Hu) as [n0 b]. pose proof (mu0 m1 m2 m3 M1 M2 M3 e) as mp. rewrite Rmult_0_l,Rplus_0_r. replace (3*Tc*u^2*(mu e*/(l*nh e c1 c2 a1 a2 u))) with (9*Tc*(mu e*(u^2/nh e c1 c2 a1 a2 u))/(3*l)) by (field; lra). rewrite ET. replace (2*C0*l*(mu e*(u^2/nh e c1 c2 a1 a2 u))/(3*l)) with (C0*(mu e*(2/3*u^2/nh e c1 c2 a1 a2 u))) by (field; lra). apply Rmult_le_compat_l. lra. apply Rmult_le_compat_l; lra. }
     pose proof (Q 0%nat ltac:(lia)). pose proof (Q 1%nat ltac:(lia)). pose proof (Q 2%nat ltac:(lia)). unfold S3. lra. }
   rewrite EK. unfold c,k'. unfold S3 in *. lra. Qed.
End P.
End C.
