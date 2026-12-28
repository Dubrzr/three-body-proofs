(* Deux arrivees qui ont les memes quatre nombres sont semblables : une rotation et un agrandissement amenent l'une sur l'autre. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool FunctionalExtensionality. From Coquelicot Require Import Coquelicot.
Require Import Gen1 Gen2 Gen5 Prog2 Boule2 Champ2 Flot2 Flot3 Mat2 Pasok2 Long2 Orb2 Geo2 Inv2 Arr Arr2 Simi. Import ListNotations. Open Scope R_scope.
Lemma bon_sim mu c s y : 0<mu -> c*c+s*s = 1 -> bonG y -> bonG (simi mu c s y).
Proof. intros M E [[a1 a2] [[b1 b2] [c1' c2']]]. assert (I: 0</(mu*mu)) by (apply Rinv_0_lt_compat; nra). unfold bonG,bonp,r3,r2,r1,X1,Y1 in *. cbn [simi].
 assert (G: forall g u v, 0<g -> g*g*(u*u+v*v) = 1 -> 0</(mu*mu)*g /\ /(mu*mu)*g*(/(mu*mu)*g)*(mu*mu*(c*u-s*v)*(mu*mu*(c*u-s*v))+mu*mu*(s*u+c*v)*(mu*mu*(s*u+c*v))) = 1).
 { intros g u v g0 H. split. now apply Rmult_lt_0_compat. transitivity (g*g*((c*u-s*v)*(c*u-s*v)+(s*u+c*v)*(s*u+c*v))). field. lra. now rewrite rot_d. }
 split; [|split]. apply G; auto. apply G; auto. destruct (G (y 10%nat) (y 0%nat+y 2%nat) (y 1%nat+y 3%nat) c1' c2') as [h1 h2]. split; auto. rewrite <- h2. ring. Qed.
Lemma sg_sim mu c s y : 0<mu -> c*c+s*s = 1 -> sgf (simi mu c s y) = mu*sgf y. Proof. intros M E. exact (proj1 (proj2 (s_sim mu c s y M E))). Qed.
Lemma rot_x c s a b u v : c*c+s*s = 1 -> (c*a-s*b)*(s*u+c*v)-(s*a+c*b)*(c*u-s*v) = a*v-b*u.
Proof. intro E. transitivity ((c*c+s*s)*(a*v-b*u)). ring. rewrite E. ring. Qed.
Lemma L_sim mu c s y : 0<mu -> c*c+s*s = 1 -> Lq (simi mu c s y) = mu*Lq y.
Proof. intros M E. unfold Lq,X1,Y1,U1,V1. cbn [simi].
 transitivity (mu*(10*((c*y 0%nat-s*y 1%nat)*(s*y 4%nat+c*y 5%nat)-(s*y 0%nat+c*y 1%nat)*(c*y 4%nat-s*y 5%nat))+8*((c*y 2%nat-s*y 3%nat)*(s*y 6%nat+c*y 7%nat)-(s*y 2%nat+c*y 3%nat)*(c*y 6%nat-s*y 7%nat))
  +15*((c*(y 0%nat+y 2%nat)-s*(y 1%nat+y 3%nat))*(s*(y 4%nat+y 6%nat)+c*(y 5%nat+y 7%nat))-(s*(y 0%nat+y 2%nat)+c*(y 1%nat+y 3%nat))*(c*(y 4%nat+y 6%nat)-s*(y 5%nat+y 7%nat))))). field. lra. rewrite !rot_x by exact E. ring. Qed.
Lemma sqrt_mu mu a : 0<mu -> 0<=a -> /sqrt (mu*mu*a) = /mu*/sqrt a.
Proof. intros M A. rewrite sqrt_mult by nra. rewrite sqrt_square by lra. destruct (Req_dec (sqrt a) 0) as [Z|N]. rewrite Z,Rmult_0_r,Rinv_0. ring. field. split; lra. Qed.
Lemma out_sim mu c s y j : 0<mu -> c*c+s*s = 1 -> 0<y 9%nat -> out (simi mu c s y) j = out y j.
Proof. intros M E g0. assert (r: 0<=(y 2%nat*y 2%nat+y 3%nat*y 3%nat)*y 9%nat) by (apply Rmult_le_pos; nra).
 assert (S: ((mu*mu*(c*y 2%nat-s*y 3%nat))*(mu*mu*(c*y 2%nat-s*y 3%nat))+(mu*mu*(s*y 2%nat+c*y 3%nat))*(mu*mu*(s*y 2%nat+c*y 3%nat)))*(/(mu*mu)*y 9%nat) = mu*mu*((y 2%nat*y 2%nat+y 3%nat*y 3%nat)*y 9%nat)).
 { transitivity (mu*mu*(((c*y 2%nat-s*y 3%nat)*(c*y 2%nat-s*y 3%nat)+(s*y 2%nat+c*y 3%nat)*(s*y 2%nat+c*y 3%nat))*y 9%nat)). field. lra. now rewrite rot_d. }
 destruct j as [|[|[|j]]]; unfold out; cbn [simi]; rewrite ?S,?sqrt_mu by auto.
 - transitivity (-1*(((c*y 0%nat-s*y 1%nat)*(c*y 2%nat-s*y 3%nat)+(s*y 0%nat+c*y 1%nat)*(s*y 2%nat+c*y 3%nat))*(y 9%nat*y 9%nat))). field. lra. now rewrite rot_d.
 - transitivity (-1*(-((c*y 0%nat-s*y 1%nat)*(s*y 2%nat+c*y 3%nat)-(s*y 0%nat+c*y 1%nat)*(c*y 2%nat-s*y 3%nat))*(y 9%nat*y 9%nat))). field. lra. rewrite rot_x by auto. ring.
 - generalize (/sqrt ((y 2%nat*y 2%nat+y 3%nat*y 3%nat)*y 9%nat)). intro K. transitivity (-1*(((c*y 4%nat-s*y 5%nat)*(c*y 2%nat-s*y 3%nat)+(s*y 4%nat+c*y 5%nat)*(s*y 2%nat+c*y 3%nat))*K)). field. lra. now rewrite rot_d.
 - generalize (/sqrt ((y 2%nat*y 2%nat+y 3%nat*y 3%nat)*y 9%nat)). intro K. transitivity (-1*(-((c*y 4%nat-s*y 5%nat)*(s*y 2%nat+c*y 3%nat)-(s*y 4%nat+c*y 5%nat)*(c*y 2%nat-s*y 3%nat))*K)). field. lra. rewrite rot_x by auto. ring. Qed.
Lemma out_trv y j : (j<4)%nat -> out (trv y) j = (if Nat.ltb j 2 then 1 else -1)*out y j.
Proof. intro Hj. destruct j as [|[|[|[|j]]]]; try lia; unfold out; cbn [trv Nat.ltb Nat.leb]; ring. Qed.
Lemma bonp_eq g g' r : bonp g r -> bonp g' r -> g = g'. Proof. intros A B. apply bonp_u in A as [_ ->]. apply bonp_u in B as [_ ->]. reflexivity. Qed.
Lemma det_etat y z : bonG y -> bonG z -> y 2%nat = z 2%nat -> y 3%nat = z 3%nat -> sgf y = 0 -> sgf z = 0 -> Lq y = 0 -> Lq z = 0 -> (forall j, (j<4)%nat -> out y j = out z j) -> 23-15*out y 0%nat<>0 -> forall i, (i<11)%nat -> y i = z i.
Proof. intros By Bz e2 e3 sy sz ly lz O N. pose proof By as [_ [[g0 g1] _]]. pose proof Bz as [_ [[h0 h1] _]]. unfold r2 in g1,h1.
 assert (e9: y 9%nat = z 9%nat). { apply (bonp_eq _ _ (r2 y)). exact (proj1 (proj2 By)). unfold r2. rewrite e2,e3. exact (proj1 (proj2 Bz)). }
 pose proof (O 0%nat ltac:(lia)) as o0. pose proof (O 1%nat ltac:(lia)) as o1. pose proof (O 2%nat ltac:(lia)) as o2. pose proof (O 3%nat ltac:(lia)) as o3. unfold out in o0,o1,o2,o3,N. rewrite <- e2,<- e3,<- e9 in o0,o1,o2,o3. rewrite <- e2,<- e3,<- e9 in h1.
 assert (P: 0<(y 2%nat*y 2%nat+y 3%nat*y 3%nat)*y 9%nat). { apply Rmult_lt_0_compat; auto. destruct (Req_dec (y 2%nat*y 2%nat+y 3%nat*y 3%nat) 0) as [Z|Z]. rewrite Z in g1. lra. nra. }
 pose proof (Rinv_0_lt_compat _ (sqrt_lt_R0 _ P)) as K0. set (K := /sqrt ((y 2%nat*y 2%nat+y 3%nat*y 3%nat)*y 9%nat)) in *. set (G := y 9%nat*y 9%nat) in *. set (a := y 2%nat) in *. set (b := y 3%nat) in *.
 assert (f: forall p q p' q', (p*a+q*b) = (p'*a+q'*b) -> (q*a-p*b) = (q'*a-p'*b) -> p = p' /\ q = q'). { intros p q p' q' A B. split. transitivity (G*(a*a+b*b)*p). rewrite g1. ring. transitivity (G*((p*a+q*b)*a-(q*a-p*b)*b)). ring. rewrite A,B. transitivity (G*(a*a+b*b)*p'). ring. rewrite g1. ring.
  transitivity (G*(a*a+b*b)*q). rewrite g1. ring. transitivity (G*((p*a+q*b)*b+(q*a-p*b)*a)). ring. rewrite A,B. transitivity (G*(a*a+b*b)*q'). ring. rewrite g1. ring. }
 assert (Gn: G<>0) by (intro Z; rewrite Z in g1; lra).
 destruct (f (y 0%nat) (y 1%nat) (z 0%nat) (z 1%nat)) as [E0 E1]. { apply (Rmult_eq_reg_r G); auto. lra. } { apply (Rmult_eq_reg_r G); auto. lra. }
 destruct (f (y 4%nat) (y 5%nat) (z 4%nat) (z 5%nat)) as [E4 E5]. { apply (Rmult_eq_reg_r K); lra. } { apply (Rmult_eq_reg_r K); lra. }
 unfold sgf in sy,sz. rewrite <- e2,<- e3 in sz. fold a b in sy,sz.
 assert (W: a*y 7%nat-b*y 6%nat = a*z 7%nat-b*z 6%nat). {
  assert (Q: forall u v, a*u+b*v = 0 -> a*v-b*u = 0 \/ True) by auto. clear Q.
  assert (D: forall u v, a*u+b*v = 0 -> u = -(a*v-b*u)*G*b /\ v = (a*v-b*u)*G*a). { intros u v H. split. transitivity (G*(a*a+b*b)*u). rewrite g1. ring. transitivity (G*(a*(a*u+b*v)-(a*v-b*u)*b)). ring. rewrite H. ring. transitivity (G*(a*a+b*b)*v). rewrite g1. ring. transitivity (G*(b*(a*u+b*v)+(a*v-b*u)*a)). ring. rewrite H. ring. }
  destruct (D _ _ sy) as [y6 y7]. destruct (D _ _ sz) as [z6 z7]. set (Wy := a*y 7%nat-b*y 6%nat) in *. set (Wz := a*z 7%nat-b*z 6%nat) in *. unfold Lq,X1,Y1,U1,V1 in ly,lz. rewrite <- E0,<- E1,<- E4,<- E5,<- e2,<- e3 in lz. fold a b in ly,lz.
  set (o := -1*((y 0%nat*a+y 1%nat*b)*G)) in *. set (R0_ := 10*(y 0%nat*y 5%nat-y 1%nat*y 4%nat)+15*((y 0%nat+a)*y 5%nat-(y 1%nat+b)*y 4%nat)).
  assert (LY: R0_+Wy*(23-15*o) = 0). { rewrite <- ly. unfold R0_. rewrite y7 at 1 2. rewrite y6 at 1 2. transitivity (10*(y 0%nat*y 5%nat-y 1%nat*y 4%nat)+15*((y 0%nat+a)*y 5%nat-(y 1%nat+b)*y 4%nat)+Wy*(23*(G*(a*a+b*b))-15*o)). rewrite g1. ring. unfold o. ring. }
  assert (LZ: R0_+Wz*(23-15*o) = 0). { rewrite <- lz. unfold R0_. rewrite z7 at 1 2. rewrite z6 at 1 2. transitivity (10*(y 0%nat*y 5%nat-y 1%nat*y 4%nat)+15*((y 0%nat+a)*y 5%nat-(y 1%nat+b)*y 4%nat)+Wz*(23*(G*(a*a+b*b))-15*o)). rewrite g1. ring. unfold o. ring. }
  apply (Rmult_eq_reg_r (23-15*o)); auto. lra. }
 destruct (f (y 6%nat) (y 7%nat) (z 6%nat) (z 7%nat)) as [E6 E7]. lra. lra.
 intros i Hi. destruct (Nat.lt_ge_cases i 8) as [h|h]. cas i 8%nat; try lia; auto.
 destruct By as [b8 [_ b10]]. destruct Bz as [d8 [_ d10]]. cas i 11%nat; try lia; auto. apply (bonp_eq _ _ (r3 y)); auto. unfold r3. rewrite E0,E1. exact d8. apply (bonp_eq _ _ (r1 y)); auto. unfold r1,X1,Y1. fold a b. rewrite E0,E1,e2,e3. exact d10. Qed.
Theorem semblables y z : bonG y -> bonG z -> sgf y = 0 -> sgf z = 0 -> Lq y = 0 -> Lq z = 0 -> (forall j, (j<4)%nat -> out y j = out z j) -> 23-15*out y 0%nat<>0 -> exists mu c s, 0<mu /\ c*c+s*s = 1 /\ forall i, (i<11)%nat -> z i = simi mu c s y i.
Proof. intros By Bz sy sz ly lz O N. pose proof By as [_ [[g0 g1] _]]. pose proof Bz as [_ [[h0 h1] _]]. unfold r2 in g1,h1. set (g := y 9%nat) in *. set (h := z 9%nat) in *. set (a := y 2%nat) in *. set (b := y 3%nat) in *. set (a' := z 2%nat) in *. set (b' := z 3%nat) in *.
 assert (m0: 0<g/h) by (apply Rdiv_lt_0_compat; auto). set (mu := sqrt (g/h)). assert (M: 0<mu) by now apply sqrt_lt_R0. assert (MM: mu*mu = g/h) by (apply sqrt_sqrt; lra). set (c := (a*a'+b*b')*(g*h)). set (s := (a*b'-b*a')*(g*h)).
 assert (E: c*c+s*s = 1). { unfold c,s. transitivity ((g*g*(a*a+b*b))*(h*h*(a'*a'+b'*b'))). ring. rewrite g1,h1. ring. }
 assert (E2: a' = simi mu c s y 2%nat). { cbn [simi]. fold a b. rewrite MM. unfold c,s. transitivity ((g*g*(a*a+b*b))*a'). rewrite g1. ring. field. lra. }
 assert (E3: b' = simi mu c s y 3%nat). { cbn [simi]. fold a b. rewrite MM. unfold c,s. transitivity ((g*g*(a*a+b*b))*b'). rewrite g1. ring. field. lra. }
 exists mu,c,s. split; auto. split; auto. intros i Hi. symmetry. apply (det_etat (simi mu c s y) z); auto. now apply bon_sim. rewrite sg_sim,sy by auto. ring. rewrite L_sim,ly by auto. ring. intros j Hj. rewrite out_sim by auto. now apply O. now rewrite out_sim by auto. Qed.
