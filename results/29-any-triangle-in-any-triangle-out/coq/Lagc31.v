(* Coordonnees de Lagrange d'un triangle : a = u+v, b = u z + v z', z = exp(-i pi/3). *)
From Coq Require Import Reals Lra Lia Psatz Classical. From Coquelicot Require Import Coquelicot. Require Import Outil26 Gen5 Base30 Chaine30 Exis30 Etat30 Rot30 Spin31 Coupe31 Tour31 Signe31. Open Scope R_scope.
Definition u1_ (x:vec) := x 0%nat/2+(x 1%nat/2-x 3%nat)*(sqrt 3/3). Definition u2_ (x:vec) := x 1%nat/2+(x 2%nat-x 0%nat/2)*(sqrt 3/3).
Definition v1_ (x:vec) := x 0%nat/2-(x 1%nat/2-x 3%nat)*(sqrt 3/3). Definition v2_ (x:vec) := x 1%nat/2-(x 2%nat-x 0%nat/2)*(sqrt 3/3).
Definition NU x := u1_ x^2+u2_ x^2. Definition NV x := v1_ x^2+v2_ x^2.
Definition pf (x:vec) P Q : vec := fun i => match i with 0%nat => P*u1_ x+Q*v1_ x | 1%nat => P*u2_ x+Q*v2_ x | 2%nat => P*(u1_ x/2+sqrt 3/2*u2_ x)+Q*(v1_ x/2-sqrt 3/2*v2_ x) | _ => P*(u2_ x/2-sqrt 3/2*u1_ x)+Q*(v2_ x/2+sqrt 3/2*v1_ x) end.
Lemma ss3 : sqrt 3^2 = 3. Proof. rewrite pow2_sqrt; lra. Qed.
Lemma pf_11 x : ext4 (pf x 1 1) x.
Proof. pose proof ss3 as E. intros i Hi. unfold pf,u1_,u2_,v1_,v2_. set (w := sqrt 3) in *. do 4 (destruct i as [|i]; [field [E]|]). lia. Qed.
Lemma NU_e x : NU x = K1 x-crs x*(sqrt 3/3) /\ NV x = K1 x+crs x*(sqrt 3/3).
Proof. pose proof ss3 as E. rewrite K1_e. unfold NU,NV,u1_,u2_,v1_,v2_,crs. set (w := sqrt 3) in *. split; field [E]. Qed.
Lemma pf_K x P Q : K1 (pf x P Q) = (P^2*NU x+Q^2*NV x)/2.
Proof. pose proof ss3 as E. rewrite K1_e. unfold pf,NU,NV. set (w := sqrt 3) in *. generalize (u1_ x) (u2_ x) (v1_ x) (v2_ x). intros a b c d. field [E]. Qed.
Lemma pf_crs x P Q : crs (pf x P Q) = -(sqrt 3/2)*(P^2*NU x-Q^2*NV x).
Proof. pose proof ss3 as E. unfold crs,pf,NU,NV. set (w := sqrt 3) in *. generalize (u1_ x) (u2_ x) (v1_ x) (v2_ x). intros a b c d. field [E]. Qed.
Lemma pf_n e x P Q : (e<3)%nat -> ns e (pf x P Q)^2 = P^2*NU x+Q^2*NV x+P*Q*(ns e x^2-2*K1 x).
Proof. intro He. pose proof ss3 as E. rewrite !nsq,K1_e. unfold NU,NV,pf,u1_,u2_,v1_,v2_. set (w := sqrt 3) in *. destruct e as [|[|[|e]]]; [| | |lia]; cbn [s1 s2]; generalize (x 0%nat) (x 1%nat) (x 2%nat) (x 3%nat); intros a b c d; field [E]. Qed.
Lemma pf_lin x P Q P' Q' i : (i<4)%nat -> pf x P Q i-pf x P' Q' i = pf x (P-P') (Q-Q') i. Proof. intro Hi. unfold pf. do 4 (destruct i as [|i]; [field|]). lia. Qed.
