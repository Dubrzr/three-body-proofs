(* La calibration : pour changer les vitesses a en b en trois echanges (paire j, autre paire, paire j), sans jamais depasser l'energie, des que |D_j|^2 <= |D_t|^2 + |D_k|^2. *)
From Coq Require Import Reals Lra Lia Psatz. Require Import Disque31. Open Scope R_scope.
Definition cr (a b c d:R) := a*d-b*c.
Theorem calib_abs sg j1 j2 t1 t2 e1 e2 u1 u2 : sg*sg = 1 -> 0<e1^2+e2^2 -> e1^2+e2^2<=(u1^2+u2^2)+((e1+u1)^2+(e2+u2)^2) -> 0<=sg*cr e1 e2 u1 u2 ->
 (* a_j = (j1,j2), a_t = (t1,t2), a_k = -a_j-a_t ; D_j = (e1,e2), D_t = (u1,u2) *)
 exists p1 p2, p1^2+p2^2+((j1+p1)^2+(j2+p2)^2)<=t1^2+t2^2+((j1+t1)^2+(j2+t2)^2) /\
  p1^2+p2^2+((j1+e1+p1)^2+(j2+e2+p2)^2)<=(t1+u1)^2+(t2+u2)^2+((j1+e1+t1+u1)^2+(j2+e2+t2+u2)^2) /\
  0<=sg*cr e1 e2 (p1-t1) (p2-t2) /\ 0<=sg*cr e1 e2 (t1+u1-p1) (t2+u2-p2).
Proof. intros s2 q0 Hs Hc. set (q := e1^2+e2^2) in *. set (al1 := 2*t1+j1). set (al2 := 2*t2+j2).
 set (x := (al1*e1+al2*e2)/q). set (l := sg*cr e1 e2 al1 al2/q). set (t := (u1*e1+u2*e2)/q). set (nu := sg*cr e1 e2 u1 u2/q). assert (iq: 0</q) by now apply Rinv_0_lt_compat.
 assert (nu0: 0<=nu) by (unfold nu,Rdiv; apply Rmult_le_pos; lra).
 (* reconstruction *)
 assert (R1: forall v1 v2, v1 = (v1*e1+v2*e2)/q*e1-sg*(sg*cr e1 e2 v1 v2/q)*e2). { intros v1 v2. replace (sg*(sg*cr e1 e2 v1 v2/q)) with ((sg*sg)*cr e1 e2 v1 v2/q) by (field; lra). rewrite s2. unfold cr,q. field. fold q. lra. }
 assert (R2: forall v1 v2, v2 = (v1*e1+v2*e2)/q*e2+sg*(sg*cr e1 e2 v1 v2/q)*e1). { intros v1 v2. replace (sg*(sg*cr e1 e2 v1 v2/q)) with ((sg*sg)*cr e1 e2 v1 v2/q) by (field; lra). rewrite s2. unfold cr,q. field. fold q. lra. }
 pose proof (R1 al1 al2) as A1. pose proof (R2 al1 al2) as A2. pose proof (R1 u1 u2) as U1. pose proof (R2 u1 u2) as U2. fold x l in A1,A2. fold t nu in U1,U2.
 assert (Hn: 1<=(2*t+1)^2+(2*nu)^2). { assert (E: (u1^2+u2^2)+((e1+u1)^2+(e2+u2)^2) = q*(t^2+nu^2+((1+t)^2+nu^2))). { rewrite U1,U2 at 1. rewrite U1,U2 at 1. replace (nu^2) with ((sg*sg)*nu^2) by (rewrite s2; ring). unfold q. ring. } rewrite E in Hs. apply (Rmult_le_reg_l q) in Hs || (assert (Hs': q*1<=q*(t^2+nu^2+((1+t)^2+nu^2))) by lra; apply Rmult_le_reg_l in Hs'; auto; lra). }
 destruct (deux_disques x l t nu nu0 Hn) as [a [m [H1 [H2 [H3 H4]]]]]. set (th1 := a*e1-sg*m*e2). set (th2 := a*e2+sg*m*e1). exists (t1+th1),(t2+th2).
 assert (Ea1: al1 = x*e1-sg*l*e2) by exact A1. assert (Ea2: al2 = x*e2+sg*l*e1) by exact A2.
 assert (G: forall z w z' w', (z*e1-sg*w*e2)*(z'*e1-sg*w'*e2)+(z*e2+sg*w*e1)*(z'*e2+sg*w'*e1) = q*(z*z'+w*w')). { intros. replace (q*(z*z'+w*w')) with (q*(z*z'+(sg*sg)*(w*w'))) by (rewrite s2; ring). unfold q. ring. }
 split; [|split; [|split]].
 - assert (E: (t1+th1)^2+(t2+th2)^2+((j1+(t1+th1))^2+(j2+(t2+th2))^2)-(t1^2+t2^2+((j1+t1)^2+(j2+t2)^2)) = 2*((th1*th1+th2*th2)+(th1*al1+th2*al2))) by (unfold al1,al2; ring). assert (Z: (th1*th1+th2*th2)+(th1*al1+th2*al2) = q*(a^2+m^2+a*x+m*l)). { rewrite Ea1,Ea2. unfold th1,th2. rewrite !G. ring. } rewrite Z in E. assert (q*(a^2+m^2+a*x+m*l)<=0) by (rewrite <- (Rmult_0_r q); apply Rmult_le_compat_l; lra). lra.
 - set (ph1 := (t-a)*e1-sg*(nu-m)*e2). set (ph2 := (t-a)*e2+sg*(nu-m)*e1). assert (P1: t1+th1 = t1+u1-ph1) by (rewrite U1; unfold th1,ph1; ring). assert (P2: t2+th2 = t2+u2-ph2) by (rewrite U2; unfold th2,ph2; ring).
   set (be1 := (x+2*t+1)*e1-sg*(l+2*nu)*e2). set (be2 := (x+2*t+1)*e2+sg*(l+2*nu)*e1). assert (B1: be1 = al1+2*u1+e1) by (rewrite Ea1; unfold be1; rewrite U1 at 1; ring). assert (B2: be2 = al2+2*u2+e2) by (rewrite Ea2; unfold be2; rewrite U2 at 1; ring).
   assert (E: (t1+th1)^2+(t2+th2)^2+((j1+e1+(t1+th1))^2+(j2+e2+(t2+th2))^2)-((t1+u1)^2+(t2+u2)^2+((j1+e1+t1+u1)^2+(j2+e2+t2+u2)^2)) = 2*((ph1*ph1+ph2*ph2)-(ph1*be1+ph2*be2))) by (rewrite P1,P2,B1,B2; unfold al1,al2; ring).
   assert (Z: (ph1*ph1+ph2*ph2)-(ph1*be1+ph2*be2) = q*((t-a)^2+(nu-m)^2-((t-a)*(x+2*t+1)+(nu-m)*(l+2*nu)))) by (unfold ph1,ph2,be1,be2; rewrite !G; ring). rewrite Z in E. assert (q*((t-a)^2+(nu-m)^2-((t-a)*(x+2*t+1)+(nu-m)*(l+2*nu)))<=0) by (rewrite <- (Rmult_0_r q); apply Rmult_le_compat_l; lra). lra.
 - replace (sg*cr e1 e2 (t1+th1-t1) (t2+th2-t2)) with ((sg*sg)*(m*q)) by (unfold cr,th1,th2,q; ring). rewrite s2. assert (0<=m*q) by (apply Rmult_le_pos; lra). lra.
 - assert (E: sg*cr e1 e2 (t1+u1-(t1+th1)) (t2+u2-(t2+th2)) = (nu-m)*q). { replace (t1+u1-(t1+th1)) with ((t-a)*e1-sg*(nu-m)*e2) by (rewrite U1; unfold th1; ring). replace (t2+u2-(t2+th2)) with ((t-a)*e2+sg*(nu-m)*e1) by (rewrite U2; unfold th2; ring). replace ((nu-m)*q) with ((sg*sg)*((nu-m)*q)) by (rewrite s2; ring). unfold cr,q. ring. } rewrite E. apply Rmult_le_pos; lra. Qed.
