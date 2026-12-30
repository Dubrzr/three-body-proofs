(* Ce que prouve la verification d'un lien, dit en termes de mouvement. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool FunctionalExtensionality. From Bignums Require Import BigZ. From Coquelicot Require Import Coquelicot.
Require Import Num Suite Reste Prog Pentes Calc CalcOk CalcOk2 Cartes Etape Etape2 Etape3 Lien LienOk LienOk2 LienOk3 Controle ControleOk ControleOk2 Phys.
Import ListNotations. Open Scope R_scope.
(* determinant 4x4 *)
Definition d3B (a b c d e f g h i:BigZ.t) := (a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g))%bigZ.
Definition detB (G:list (list BigZ.t)) := let m := fun i r => nth r (nth i G []) 0%bigZ in
 (m 0%nat 0%nat*d3B (m 1%nat 1%nat) (m 1%nat 2%nat) (m 1%nat 3%nat) (m 2%nat 1%nat) (m 2%nat 2%nat) (m 2%nat 3%nat) (m 3%nat 1%nat) (m 3%nat 2%nat) (m 3%nat 3%nat)
 -m 1%nat 0%nat*d3B (m 0%nat 1%nat) (m 0%nat 2%nat) (m 0%nat 3%nat) (m 2%nat 1%nat) (m 2%nat 2%nat) (m 2%nat 3%nat) (m 3%nat 1%nat) (m 3%nat 2%nat) (m 3%nat 3%nat)
 +m 2%nat 0%nat*d3B (m 0%nat 1%nat) (m 0%nat 2%nat) (m 0%nat 3%nat) (m 1%nat 1%nat) (m 1%nat 2%nat) (m 1%nat 3%nat) (m 3%nat 1%nat) (m 3%nat 2%nat) (m 3%nat 3%nat)
 -m 3%nat 0%nat*d3B (m 0%nat 1%nat) (m 0%nat 2%nat) (m 0%nat 3%nat) (m 1%nat 1%nat) (m 1%nat 2%nat) (m 1%nat 3%nat) (m 2%nat 1%nat) (m 2%nat 2%nat) (m 2%nat 3%nat))%bigZ.
Definition detb G := negb (BigZ.eqb (detB G) 0).
Definition d3 (a b c d e f g h i:R) := a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g).
Lemma cramer a0 a1 a2 a3 b0 b1 b2 b3 c0 c1 c2 c3 d0 d1 d2 d3' v0 v1 v2 v3 : a0*v0+a1*v1+a2*v2+a3*v3 = 0 -> b0*v0+b1*v1+b2*v2+b3*v3 = 0 -> c0*v0+c1*v1+c2*v2+c3*v3 = 0 -> d0*v0+d1*v1+d2*v2+d3'*v3 = 0 ->
 let X := a0*(b1*(c2*d3'-c3*d2)-b2*(c1*d3'-c3*d1)+b3*(c1*d2-c2*d1))-b0*(a1*(c2*d3'-c3*d2)-a2*(c1*d3'-c3*d1)+a3*(c1*d2-c2*d1))+c0*(a1*(b2*d3'-b3*d2)-a2*(b1*d3'-b3*d1)+a3*(b1*d2-b2*d1))-d0*(a1*(b2*c3-b3*c2)-a2*(b1*c3-b3*c1)+a3*(b1*c2-b2*c1)) in X <> 0 -> v0 = 0 /\ v1 = 0 /\ v2 = 0 /\ v3 = 0.
Proof. intros A B C D X HX.
 assert (Z0: X*v0 = 0). { replace (X*v0) with (d3 b1 b2 b3 c1 c2 c3 d1 d2 d3'*(a0*v0+a1*v1+a2*v2+a3*v3)-d3 a1 a2 a3 c1 c2 c3 d1 d2 d3'*(b0*v0+b1*v1+b2*v2+b3*v3)+d3 a1 a2 a3 b1 b2 b3 d1 d2 d3'*(c0*v0+c1*v1+c2*v2+c3*v3)-d3 a1 a2 a3 b1 b2 b3 c1 c2 c3*(d0*v0+d1*v1+d2*v2+d3'*v3)) by (unfold X,d3; ring). rewrite A,B,C,D. ring. }
 assert (Z1: X*v1 = 0). { replace (X*v1) with (-(d3 b0 b2 b3 c0 c2 c3 d0 d2 d3'*(a0*v0+a1*v1+a2*v2+a3*v3)-d3 a0 a2 a3 c0 c2 c3 d0 d2 d3'*(b0*v0+b1*v1+b2*v2+b3*v3)+d3 a0 a2 a3 b0 b2 b3 d0 d2 d3'*(c0*v0+c1*v1+c2*v2+c3*v3)-d3 a0 a2 a3 b0 b2 b3 c0 c2 c3*(d0*v0+d1*v1+d2*v2+d3'*v3))) by (unfold X,d3; ring). rewrite A,B,C,D. ring. }
 assert (Z2: X*v2 = 0). { replace (X*v2) with (d3 b0 b1 b3 c0 c1 c3 d0 d1 d3'*(a0*v0+a1*v1+a2*v2+a3*v3)-d3 a0 a1 a3 c0 c1 c3 d0 d1 d3'*(b0*v0+b1*v1+b2*v2+b3*v3)+d3 a0 a1 a3 b0 b1 b3 d0 d1 d3'*(c0*v0+c1*v1+c2*v2+c3*v3)-d3 a0 a1 a3 b0 b1 b3 c0 c1 c3*(d0*v0+d1*v1+d2*v2+d3'*v3)) by (unfold X,d3; ring). rewrite A,B,C,D. ring. }
 assert (Z3: X*v3 = 0). { replace (X*v3) with (-(d3 b0 b1 b2 c0 c1 c2 d0 d1 d2*(a0*v0+a1*v1+a2*v2+a3*v3)-d3 a0 a1 a2 c0 c1 c2 d0 d1 d2*(b0*v0+b1*v1+b2*v2+b3*v3)+d3 a0 a1 a2 b0 b1 b2 d0 d1 d2*(c0*v0+c1*v1+c2*v2+c3*v3)-d3 a0 a1 a2 b0 b1 b2 c0 c1 c2*(d0*v0+d1*v1+d2*v2+d3'*v3))) by (unfold X,d3; ring). rewrite A,B,C,D. ring. }
 apply Rmult_integral in Z0,Z1,Z2,Z3. tauto. Qed.
Lemma detb_ok G v : detb G = true -> (forall i, (i<4)%nat -> spg (nth i G []) v = 0) -> forall r, (r<4)%nat -> v r = 0.
Proof. intros D H. unfold detb in D. apply negb_true_iff in D. rewrite BigZ.spec_eqb in D. apply Z.eqb_neq in D. change (zz 0%bigZ) with 0%Z in D. unfold detB,d3B in D. repeat (rewrite BigZ.spec_sub in D || rewrite BigZ.spec_add in D || rewrite BigZ.spec_mul in D).
 apply not_0_IZR in D. repeat (rewrite minus_IZR in D || rewrite plus_IZR in D || rewrite mult_IZR in D).
 destruct (cramer _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (H 0%nat ltac:(lia)) (H 1%nat ltac:(lia)) (H 2%nat ltac:(lia)) (H 3%nat ltac:(lia)) D) as (Z0&Z1&Z2&Z3). intros r Hr. destruct r as [|[|[|[|r]]]]; auto; lia. Qed.
(* mouvement d'un petit astre a la phase w, les lourdes etant en (a,0) et (-a,0) ; w est tan((E-pi)/2) dans la carte I, tan(E/2) dans la carte II, et dt = 4 a e dw *)
Definition newton (I:bool) (w0:R) (f:R->list R) (t:R) := let w := w0+t in let a := aa I w in let k := a*ee w in let X := nth 3 (f t) 0 in let Y := nth 4 (f t) 0 in let U := nth 5 (f t) 0 in let V := nth 6 (f t) 0 in
 0<(X-a)^2+Y^2 /\ 0<(X+a)^2+Y^2 /\ is_derive (fun s => nth 3 (f s) 0) t (4*k*U) /\ is_derive (fun s => nth 4 (f s) 0) t (4*k*V) /\
 is_derive (fun s => nth 5 (f s) 0) t (-2*k*((X-a)*rr (X-a) Y^3+(X+a)*rr (X+a) Y^3)) /\ is_derive (fun s => nth 6 (f s) 0) t (-2*k*(Y*(rr (X-a) Y^3+rr (X+a) Y^3))).
Lemma newton_ok I w0 f A B X0 Y0 U0 V0 : A<0<B -> (forall t, length (f t) = 9%nat) -> sol (carte I) outs f A B -> f 0 = etatv I w0 X0 Y0 U0 V0 -> 0<(X0-aa I w0)^2+Y0^2 -> 0<(X0+aa I w0)^2+Y0^2 -> forall t, A<t<B -> newton I w0 f t /\ f t = etatv I (w0+t) (nth 3 (f t) 0) (nth 4 (f t) 0) (nth 5 (f t) 0) (nth 6 (f t) 0).
Proof. intros H0 L S F0 P1 P2 t Ht. destruct (etat_vrai I f A B H0 L S w0 X0 Y0 U0 V0 F0 P1 P2 t Ht) as [E [Q1 Q2]]. split; [|exact E]. pose proof (sys_f I f A B L S t Ht) as (_&_&_&Dx&Dy&Du&Dv&_&_). unfold newton. split; [exact Q1|]. split; [exact Q2|].
 assert (N: nth 1 (f t) 0 = ee (w0+t) /\ nth 2 (f t) 0 = aa I (w0+t) /\ nth 7 (f t) 0 = rr (nth 3 (f t) 0-aa I (w0+t)) (nth 4 (f t) 0) /\ nth 8 (f t) 0 = rr (nth 3 (f t) 0+aa I (w0+t)) (nth 4 (f t) 0)) by (rewrite E; repeat split; reflexivity). destruct N as (N1&N2&N7&N8). cbv beta in *. rewrite N1,N2 in Dx,Dy,Du,Dv. rewrite N7,N8 in Du,Dv.
 split; [exact Dx|]. split; [exact Dy|]. split; [exact Du|exact Dv]. Qed.
