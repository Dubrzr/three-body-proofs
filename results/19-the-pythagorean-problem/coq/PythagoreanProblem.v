(* THE PYTHAGOREAN THREE-BODY PROBLEM (Carl Burrau, 1913).
   Three bodies of masses 3, 4 and 5 are released from rest at the corners of the right triangle with sides 3, 4 and 5, each mass opposite to the side of the same length.
   Theorem: under Newton's law the motion exists for ever (and it did in the past too), no two bodies ever collide, the body of mass 3 goes away to infinity,
   and the two others stay at a bounded distance from each other. The start determines the motion.
   The definitions are in Statement19.v. The motion is followed by exact integer arithmetic until the time 62.03, in 2016 steps (V_1.v to V_8.v). *)
From Coq Require Import Reals ZArith Lra Lia List. From Bignums Require Import BigZ. From Coquelicot Require Import Coquelicot.
Require Import Num Gen1 Gen2 Gen5 Prog2 Pas2 Base Boule2 Champ2 Flot2 Flot3 Flot4 Mat2 Chaine2 Pasok2 Long2 Cube Cert Num19 Unic19 Total19 Fin19 V_1 V_2 V_3 V_4 V_5 V_6 V_7 V_8.
Import ListNotations. Require Import Statement19. Open Scope R_scope.
Lemma cube_dep : cube c_0 Y_0 dep.
Proof. intros i Hi. assert (Y0: 0<=q Y_0) by (destruct (qz Y_0 0 1 1) as [H _]; [reflexivity|split; vm_compute; discriminate|unfold Rdiv in H; lra]). assert (E: q (nz i c_0) = dep i); [|rewrite E,Rminus_diag_eq,Rabs_R0; auto].
 assert (G: forall z k, (zz z = k*2^200)%Z -> q z = IZR k). { intros z k H. unfold q. rewrite H,mult_IZR,u200. field. apply IZR_neq. discriminate. }
 cas i 8%nat; try lia; cbn [dep]; apply G; vm_compute; reflexivity. Qed.
Lemma trajet : exists p, net p /\ arcB (full dep) (duree tous_les_pas) (full p) /\ cube c_8 Y_8 p.
Proof. destruct (segm_ok _ _ _ _ _ _ ver_1 ltac:(unfold l_1; discriminate) _ cube_dep) as [_ [_ [a1 k1]]]. destruct (segm_ok _ _ _ _ _ _ ver_2 ltac:(unfold l_2; discriminate) _ k1) as [_ [_ [a2 k2]]]. destruct (segm_ok _ _ _ _ _ _ ver_3 ltac:(unfold l_3; discriminate) _ k2) as [_ [_ [a3 k3]]]. destruct (segm_ok _ _ _ _ _ _ ver_4 ltac:(unfold l_4; discriminate) _ k3) as [_ [_ [a4 k4]]].
 destruct (segm_ok _ _ _ _ _ _ ver_5 ltac:(unfold l_5; discriminate) _ k4) as [_ [_ [a5 k5]]]. destruct (segm_ok _ _ _ _ _ _ ver_6 ltac:(unfold l_6; discriminate) _ k5) as [_ [_ [a6 k6]]]. destruct (segm_ok _ _ _ _ _ _ ver_7 ltac:(unfold l_7; discriminate) _ k6) as [_ [_ [a7 k7]]]. destruct (segm_ok _ _ _ _ _ _ ver_8 ltac:(unfold l_8; discriminate) _ k7) as [_ [n8 [a8 k8]]].
 eexists. split; [exact n8|split; [|exact k8]]. unfold tous_les_pas. rewrite !duree_app. unfold arcB in *. pose proof (fun x T1 y T2 w => arc_app 11 p_base (oo o_base) opB ooB x T1 y T2 w) as AP.
 exact (AP _ _ _ _ _ a1 (AP _ _ _ _ _ a2 (AP _ _ _ _ _ a3 (AP _ _ _ _ _ a4 (AP _ _ _ _ _ a5 (AP _ _ _ _ _ a6 (AP _ _ _ _ _ a7 a8))))))). Qed.
Theorem pythagorean_problem : exists m:motion,
 (* Newton's law holds at every time, past and future, and no two bodies ever collide *)
 (forall t, newton m t) /\ burrau m /\
 (* the body of mass 3 goes away for ever: its distance to the centre of mass of the two others tends to infinity *)
 is_lim (apart m) p_infty p_infty /\
 (* the two others stay together *)
 (exists B, forall t, dist m Four Five t<=B) /\
 (* with numbers: after the time 63 *)
 (forall t, 63<=t -> 10+2*(t-63)<=apart m t /\ dist m Four Five t<=3/2) /\
 (* there is no other motion with this start: a solution known for 0 <= t < T is this one *)
 (forall m' T, burrau m' -> (forall t, 0<=t<T -> newton m' t) -> forall t, 0<=t<T -> same_state m' m t).
Proof. destruct trajet as [p [Np [A K]]]. destruct (nombres p Np K) as [h1 [h2 [h3 h4]]]. destruct (total p (duree tous_les_pas) A Np duree_tot h1 h2 h3 h4) as [R [S [R0_ [B [Sy E]]]]]. exists (Newton19.mv R). exact (fini R S R0_ B Sy E). Qed.
