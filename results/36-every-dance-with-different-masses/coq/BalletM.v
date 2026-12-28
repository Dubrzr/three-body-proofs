(* (d'apres Ballet.v du resultat X) De la solution relative au mouvement de trois corps de poids quelconques, au sens de Mouvement2, Perm2, Final2, Suites2. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Sorted FunctionalExtensionality. From Coquelicot Require Import Coquelicot.
Require Import Mouvement2 Perm2 Final2 Suites2.
Require Import SuiteM FlotM ArcM PointM BoutsM SymM Enum.
Import ListNotations. Open Scope R_scope.
(* barycentre immobile a l'origine ; A3 = q1-q3, A2 = q2-q1 *)
Definition mv (mu:ms) (Q:R->etat) : mouvement := Mv
 (fun t => (m3 mu*Q t A3 CX+(-m2 mu)*Q t A2 CX)/tot mu) (fun t => (m3 mu*Q t A3 CY+(-m2 mu)*Q t A2 CY)/tot mu) (fun t => (m3 mu*Q t A3 CX+(m1 mu+m3 mu)*Q t A2 CX)/tot mu) (fun t => (m3 mu*Q t A3 CY+(m1 mu+m3 mu)*Q t A2 CY)/tot mu)
 (fun t => ((-(m1 mu+m2 mu))*Q t A3 CX+(-m2 mu)*Q t A2 CX)/tot mu) (fun t => ((-(m1 mu+m2 mu))*Q t A3 CY+(-m2 mu)*Q t A2 CY)/tot mu)
 (fun t => (m3 mu*Q t A3 CU+(-m2 mu)*Q t A2 CU)/tot mu) (fun t => (m3 mu*Q t A3 CV+(-m2 mu)*Q t A2 CV)/tot mu) (fun t => (m3 mu*Q t A3 CU+(m1 mu+m3 mu)*Q t A2 CU)/tot mu) (fun t => (m3 mu*Q t A3 CV+(m1 mu+m3 mu)*Q t A2 CV)/tot mu)
 (fun t => ((-(m1 mu+m2 mu))*Q t A3 CU+(-m2 mu)*Q t A2 CU)/tot mu) (fun t => ((-(m1 mu+m2 mu))*Q t A3 CV+(-m2 mu)*Q t A2 CV)/tot mu).
Lemma lc (g1 g2:R->R) (a b c t l1 l2 l:R) : is_derive g1 t l1 -> is_derive g2 t l2 -> l = (a*l1+b*l2)/c -> is_derive (fun t:R => (a*g1 t+b*g2 t)/c) t l.
Proof. intros K1 K2 ->. auto_derive. split; [now exists l1|split; [now exists l2|auto]]. rewrite (FlotM.UD g1 t l1 K1),(FlotM.UD g2 t l2 K2). unfold Rdiv. ring. Qed.
Lemma inv_d G X Y : 0<G -> G^2*(X^2+Y^2) = 1 -> sqrt (X^2+Y^2) = /G.
Proof. intros H E. assert (E2: X^2+Y^2 = (/G)^2). { apply Rmult_eq_reg_l with (G^2). rewrite E. field. lra. apply Rgt_not_eq,pow_lt; auto. } rewrite E2. apply sqrt_pow2. apply Rlt_le,Rinv_0_lt_compat; auto. Qed.
Section B.
Variable mu:ms. Hypothesis M0 : pos_ms mu.
Lemma tot0 : 0<tot mu. Proof. destruct M0 as [a [b c]]. unfold tot. lra. Qed.
Section Q.
Variable Q:R->etat.
Notation q := (mv mu Q).
Lemma dis t : bon (Q t) -> D13 q t = /Q t A3 CG /\ D12 q t = /Q t A2 CG /\ D23 q t = /Q t A1 CG.
Proof. pose proof tot0 as T0. unfold tot in T0. intros [B [s1 [s2 _]]]. unfold D13,D12,D23,dist; cbn [mv x1 y1 x2 y2 x3 y3]; unfold tot. repeat split.
 - rewrite <- (inv_d _ _ _ (proj1 (B A3)) (proj2 (B A3))). f_equal. field. lra. - rewrite <- (inv_d _ _ _ (proj1 (B A2)) (proj2 (B A2))). f_equal. field. lra.
 - rewrite <- (inv_d _ _ _ (proj1 (B A1)) (proj2 (B A1))). f_equal. rewrite s1,s2. field. lra. Qed.
Lemma newton_mv t : bon (Q t) -> (forall p c, is_derive (fun t => Q t p c) t (champ mu (Q t) p c)) -> newton (m1 mu) (m2 mu) (m3 mu) q t.
Proof. pose proof tot0 as T0. unfold tot in T0. intros B H. destruct (dis t B) as [d1 [d2 d3]]. destruct B as [B [s1 [s2 _]]]. pose proof (proj1 (B A3)) as g3. pose proof (proj1 (B A2)) as g2. pose proof (proj1 (B A1)) as g1.
 constructor; rewrite ?d1,?d2,?d3; try (apply Rinv_0_lt_compat; assumption); cbn [mv x1 y1 x2 y2 x3 y3 vx1 vy1 vx2 vy2 vx3 vy3]; unfold tot.
 all: eapply lc; [exact (H A3 _)|exact (H A2 _)|]; unfold champ,sg,cr,acc; rewrite ?s1,?s2; try reflexivity; field; repeat split; lra. Qed.
Lemma imp0 t : impx (m1 mu) (m2 mu) (m3 mu) q t = 0 /\ impy (m1 mu) (m2 mu) (m3 mu) q t = 0.
Proof. pose proof tot0 as T0. unfold tot in T0. unfold impx,impy; cbn [mv vx1 vy1 vx2 vy2 vx3 vy3]; unfold tot. split; field; lra. Qed.
(* alignements *)
Lemma colin a b c d : a*d-b*c = 0 -> 0<c^2+d^2 -> a = (a*c+b*d)/(c^2+d^2)*c /\ b = (a*c+b*d)/(c^2+d^2)*d.
Proof. intros H P. split; apply Rmult_eq_reg_r with (c^2+d^2); try lra; unfold Rdiv.
 - transitivity (a*(c^2+d^2)); [ring|]. replace ((a*c+b*d)*/(c^2+d^2)*c*(c^2+d^2)) with ((a*c+b*d)*c) by (field; lra). transitivity ((a*c+b*d)*c+d*(a*d-b*c)). ring. rewrite H. ring.
 - transitivity (b*(c^2+d^2)); [ring|]. replace ((a*c+b*d)*/(c^2+d^2)*d*(c^2+d^2)) with ((a*c+b*d)*d) by (field; lra). transitivity ((a*c+b*d)*d-c*(a*d-b*c)). ring. rewrite H. ring. Qed.
Lemma nz t p : bon (Q t) -> 0<Q t p CX^2+Q t p CY^2.
Proof. intros [B _]. destruct (B p) as [g e]. pose proof (pow2_ge_0 (Q t p CX)). pose proof (pow2_ge_0 (Q t p CY)). destruct (Req_dec (Q t p CX^2+Q t p CY^2) 0) as [z|]. rewrite z in e. lra. lra. Qed.
Lemma entre_rel x y x' y' x'' y'' A B C D : A = x-x'' -> B = y-y'' -> C = x'-x'' -> D = y'-y'' -> 0<C^2+D^2 -> entre x y x' y' x'' y'' <-> (A*D-B*C = 0 /\ 0<A*C+B*D<C^2+D^2).
Proof. intros EA EB EC ED P. split.
 - intros [l [Hl [E1 E2]]]. assert (e1: A = (1-l)*C) by (rewrite EA,EC,E1; ring). assert (e2: B = (1-l)*D) by (rewrite EB,ED,E2; ring). split. rewrite e1,e2; ring. replace (A*C+B*D) with ((1-l)*(C^2+D^2)) by (rewrite e1,e2; ring). split. apply Rmult_lt_0_compat; lra. rewrite <- (Rmult_1_l (C^2+D^2)) at 2. apply Rmult_lt_compat_r; lra.
 - intros [H1 [H2 H3]]. destruct (colin A B C D H1 P) as [e1 e2]. set (r := (A*C+B*D)/(C^2+D^2)) in *. assert (Hr: r*(C^2+D^2) = A*C+B*D) by (unfold r; field; lra). exists (1-r). split. split; apply Rmult_lt_reg_r with (C^2+D^2); auto; lra.
   split. transitivity (A+x''). lra. rewrite e1,EC. ring. transitivity (B+y''). lra. rewrite e2,ED. ring. Qed.
Lemma signes a b c d : a*d-b*c = 0 -> 0<a^2+b^2 -> 0<c^2+d^2 -> 0<(a+c)^2+(b+d)^2 ->
 (0<a*c+b*d <-> 0<a*(a+c)+b*(b+d)<(a+c)^2+(b+d)^2) /\ (c*(a+c)+d*(b+d)<0 <-> 0<(a+c)*a+(b+d)*b<a^2+b^2) /\ (a*(a+c)+b*(b+d)<0 <-> 0<(a+c)*c+(b+d)*d<c^2+d^2).
Proof. intros H n1 n2 n3. set (u := a*c+b*d). set (p := a^2+b^2) in *. set (r := c^2+d^2) in *. assert (L: u*u = p*r). { transitivity (p*r-(a*d-b*c)*(a*d-b*c)). unfold u,p,r; ring. rewrite H. ring. }
 replace (a*(a+c)+b*(b+d)) with (p+u) by (unfold p,u; ring). replace ((a+c)^2+(b+d)^2) with (p+2*u+r) in * by (unfold p,u,r; ring). replace (c*(a+c)+d*(b+d)) with (r+u) by (unfold r,u; ring). replace ((a+c)*a+(b+d)*b) with (p+u) by (unfold p,u; ring). replace ((a+c)*c+(b+d)*d) with (r+u) by (unfold r,u; ring).
 clearbody u p r. repeat split; intros; repeat match goal with K:_ /\ _ |- _ => destruct K end; try lra; nra. Qed.
Lemma type_typ k t : bon (Q t) -> type k q t <-> typ k (Q t).
Proof. pose proof tot0 as T0. unfold tot in T0. intro B. pose proof (nz t A3 B) as n3. pose proof (nz t A2 B) as n2. pose proof (nz t A1 B) as n1. destruct B as [_ [s1 [s2 _]]]. unfold typ,aire,ps. rewrite s1,s2 in *. set (a := Q t A3 CX) in *. set (b := Q t A3 CY) in *. set (c := Q t A2 CX) in *. set (d := Q t A2 CY) in *.
 pose proof (signes a b c d) as SG. destruct k as [|[|[|[|k]]]]; cbn [type]; try tauto; cbn [mv x1 y1 x2 y2 x3 y3]; unfold tot; fold a b c d.
 - rewrite (entre_rel _ _ _ _ _ _ a b (a+c) (b+d)); auto; try (field; lra). replace (a*(b+d)-b*(a+c)) with (a*d-b*c) by ring. split; intros [h1 h2]; split; auto; destruct (SG h1 n3 n2 n1) as [S1 _]; tauto.
 - rewrite (entre_rel _ _ _ _ _ _ (a+c) (b+d) a b); auto; try (field; lra). replace ((a+c)*b-(b+d)*a) with (-(a*d-b*c)) by ring. split; intros [h1 h2].
   assert (h1': a*d-b*c = 0) by lra. destruct (SG h1' n3 n2 n1) as [_ [S1 _]]. split; auto. tauto. destruct (SG h1 n3 n2 n1) as [_ [S1 _]]. split. lra. tauto.
 - assert (n2': 0<(-c)^2+(-d)^2) by (replace ((-c)^2+(-d)^2) with (c^2+d^2) by ring; exact n2). rewrite (entre_rel _ _ _ _ _ _ (-(a+c)) (-(b+d)) (-c) (-d)); auto; try (field; lra). replace (-(a+c)*-d-(-(b+d)*-c)) with (a*d-b*c) by ring. replace (-(a+c)*-c+-(b+d)*-d) with ((a+c)*c+(b+d)*d) by ring. replace ((-c)^2+(-d)^2) with (c^2+d^2) by ring.
   split; intros [h1 h2]; split; auto; destruct (SG h1 n3 n2 n1) as [_ [_ S1]]; tauto. Qed.
End Q.
Lemma typ_unique y k k' : bon y -> typ k y -> typ k' y -> k = k'.
Proof. intros [B [s1 [s2 _]]] [A H] [_ H']. assert (P: forall p, 0<y p CX^2+y p CY^2). { intro p. destruct (B p) as [g e]. pose proof (pow2_ge_0 (y p CX)). pose proof (pow2_ge_0 (y p CY)). destruct (Req_dec (y p CX^2+y p CY^2) 0) as [z|]. rewrite z in e. lra. lra. }
 pose proof (P A3) as n3. pose proof (P A2) as n2. unfold aire in A. unfold ps in H,H'. rewrite s1,s2 in *. set (a := y A3 CX) in *. set (b := y A3 CY) in *. set (c := y A2 CX) in *. set (d := y A2 CY) in *.
 assert (L: (a*c+b*d)*(a*c+b*d) = (a^2+b^2)*(c^2+d^2)). { transitivity ((a^2+b^2)*(c^2+d^2)-(a*d-b*c)*(a*d-b*c)). ring. rewrite A. ring. }
 destruct k as [|[|[|[|k]]]]; destruct k' as [|[|[|[|k']]]]; try tauto; exfalso; nra. Qed.
(* apres le temps P, le triangle entier a seulement tourne de l'angle a *)
Definition tourne (q:mouvement) (P a:R) := forall t, (x1 q (t+P) = cos a*x1 q t-sin a*y1 q t /\ y1 q (t+P) = sin a*x1 q t+cos a*y1 q t) /\
 (x2 q (t+P) = cos a*x2 q t-sin a*y2 q t /\ y2 q (t+P) = sin a*x2 q t+cos a*y2 q t) /\ (x3 q (t+P) = cos a*x3 q t-sin a*y3 q t /\ y3 q (t+P) = sin a*x3 q t+cos a*y3 q t).
End B.
