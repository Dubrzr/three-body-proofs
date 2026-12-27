(* Trois masses comparables : parmi les six facons de choisir l'astre j qui regarde la premiere rencontre et l'astre i qui regarde la seconde, une au moins convient.
   x_j est le carre de la vitesse de j a l'arrivee, y_i celui de la vitesse de i au depart. Le triangle du milieu, qui a ces deux vitesses-la et la bonne energie, existe
   quand Dd est positif : c'est (a un facteur pres) le carre de son aire. *)
From Coq Require Import Reals Lra Lia Psatz List. From Coquelicot Require Import Coquelicot. Require Import Outil26 Kep. Import ListNotations. Open Scope R_scope.
Definition Dd mi mk mj E x y := 4*mi^2*mj^2*x*y-(mk*(E-mi*y-mj*x)-mi^2*y-mj^2*x)^2.
Definition va mi mk mj E x y := 0<x /\ 0<y /\ 0<=Dd mi mk mj E x y.
(* l'identite qui fait tout : si les ecarts de i et de j ont le meme signe, l'un des deux triangles du milieu possibles existe *)
Lemma identite mi mj mk E xi xj yi yj : 0<mi -> 0<mj -> 0<mk ->
 Dd mi mk mj E xj yi+Dd mj mk mi E xi yj = Dd mi mk mj E xj xi+Dd mi mk mj E yj yi+2*mi*mj*((yi-xi)*(yj-xj))*(mk*(mi+mj+mk)-mi*mj).
Proof. intros. unfold Dd. ring. Qed.
Lemma nulx mi mk mj E y : Dd mi mk mj E 0 y<=0. Proof. unfold Dd. pose proof (pow2_ge_0 (mk*(E-mi*y-mj*0)-mi^2*y-mj^2*0)). lra. Qed.
Lemma nuly mi mk mj E x : Dd mi mk mj E x 0<=0. Proof. unfold Dd. pose proof (pow2_ge_0 (mk*(E-mi*0-mj*x)-mi^2*0-mj^2*x)). lra. Qed.
(* un triangle dont une vitesse est nulle est entierement connu *)
Lemma un_zero mi mk mj E y : 0<mi -> 0<mk -> 0<=Dd mi mk mj E 0 y -> mi*(mi+mk)*y = mk*E.
Proof. intros Mi Mk H. unfold Dd in H. assert (Z: (mk*(E-mi*y-mj*0)-mi^2*y-mj^2*0)^2<=0) by lra. assert (Z1: mk*(E-mi*y-mj*0)-mi^2*y-mj^2*0 = 0) by nra. lra. Qed.
Lemma paire mi mj mk E xi xj yi yj : 0<mi -> 0<mj -> 0<mk -> mi*mj<=mk*(mi+mj+mk) -> 0<=xi -> 0<=xj -> 0<=yi -> 0<=yj -> (0<xi \/ 0<xj) -> (0<yi \/ 0<yj) ->
 0<=Dd mi mk mj E xj xi -> 0<=Dd mi mk mj E yj yi -> 0<=(yi-xi)*(yj-xj) -> va mi mk mj E xj yi \/ va mj mk mi E xi yj \/ (xi = yi /\ xj = yj).
Proof. intros Mi Mj Mk Hm X1 X2 Y1 Y2 Zx Zy HA HB Hs. pose proof (identite mi mj mk E xi xj yi yj Mi Mj Mk) as I.
 assert (P: 0<=2*mi*mj*((yi-xi)*(yj-xj))*(mk*(mi+mj+mk)-mi*mj)). { apply Rmult_le_pos; [|lra]. apply Rmult_le_pos; auto. assert (0<mi*mj) by now apply Rmult_lt_0_compat. lra. }
 assert (Sy: forall x y, Dd mi mk mj E x y = Dd mj mk mi E y x) by (intros; unfold Dd; ring).
 assert (Un: forall u v m m', 0<m -> 0<m' -> m*(m+m')*u = m'*E -> m*(m+m')*v = m'*E -> u = v). { intros u v m m' P1 P2 E1 E2. apply Rmult_eq_reg_l with (m*(m+m')); [lra|]. assert (0<m*(m+m')) by (apply Rmult_lt_0_compat; lra). lra. }
 destruct (Rle_lt_or_eq_dec 0 xj X2) as [P2|P2]; destruct (Rle_lt_or_eq_dec 0 yi Y1) as [Q1|Q1]; destruct (Rle_lt_or_eq_dec 0 xi X1) as [P1|P1]; destruct (Rle_lt_or_eq_dec 0 yj Y2) as [Q2|Q2]; subst; try (exfalso; lra).
 - destruct (Rle_or_lt 0 (Dd mi mk mj E xj yi)). left. now split. right; left. split; [auto|split; [auto|lra]].
 - pose proof (nuly mj mk mi E xi). left. split; [auto|split; [auto|lra]].
 - pose proof (nulx mj mk mi E yj). left. split; [auto|split; [auto|lra]].
 - (* xi = 0, yj = 0 : les deux ecarts ont des signes contraires *) exfalso. nra.
 - pose proof (nuly mi mk mj E xj). right; left. split; [auto|split; [auto|lra]].
 - (* xi = yi = 0 *) right; right. split; auto. rewrite Sy in HA,HB. apply un_zero in HA; auto. apply un_zero in HB; auto. now apply (Un xj yj mj mk).
 - pose proof (nulx mi mk mj E yi). right; left. split; [auto|split; [auto|lra]].
 - (* xj = yj = 0 *) right; right. split; auto. apply un_zero in HA; auto. apply un_zero in HB; auto. now apply (Un xi yi mi mk).
 - exfalso. nra. Qed.
Definition cotes m0 m1 m2 E x0 x1 x2 := (0<=x0 /\ 0<=x1 /\ 0<=x2) /\ (0<x0+x1 /\ 0<x0+x2 /\ 0<x1+x2) /\ m0*x0+m1*x1+m2*x2 = E /\ (0<=Dd m0 m1 m2 E x2 x0 /\ 0<=Dd m0 m2 m1 E x1 x0 /\ 0<=Dd m1 m0 m2 E x2 x1).
Theorem couvre m0 m1 m2 E x0 x1 x2 y0 y1 y2 : 0<m0 -> 0<m1 -> 0<m2 -> m0*m1<=m2*(m0+m1+m2) -> m0*m2<=m1*(m0+m1+m2) -> m1*m2<=m0*(m0+m1+m2) -> cotes m0 m1 m2 E x0 x1 x2 -> cotes m0 m1 m2 E y0 y1 y2 ->
 va m0 m1 m2 E x2 y0 \/ va m2 m1 m0 E x0 y2 \/ va m0 m2 m1 E x1 y0 \/ va m1 m2 m0 E x0 y1 \/ va m1 m0 m2 E x2 y1 \/ va m2 m0 m1 E x1 y2.
Proof. intros M0 M1 M2 K2 K1 K0 [[a0 [a1 a2]] [[z01 [z02 z12]] [aE [A1 [A2 A3]]]]] [[b0 [b1 b2]] [[w01 [w02 w12]] [bE [B1 [B2 B3]]]]].
 assert (Eg: x0 = y0 -> x1 = y1 -> x2 = y2 -> va m0 m1 m2 E x2 y0 \/ va m0 m2 m1 E x1 y0 \/ va m1 m0 m2 E x2 y1). { intros <- <- <-. destruct (Rle_lt_or_eq_dec 0 x0 a0) as [P|P]. destruct (Rle_lt_or_eq_dec 0 x2 a2) as [Q|Q]. left. now split. right; left. split; [lra|now split]. right; right. split; [lra|split; [lra|auto]]. }
 assert (Tr: forall u v u' v' w w' p q r, 0<r -> p*u+q*v+r*w = E -> p*u'+q*v'+r*w' = E -> u = u' -> v = v' -> w = w') by (intros u v u' v' w w' p q r Hr H1 H2 <- <-; apply Rmult_eq_reg_l with r; lra).
 (* deux des trois ecarts ont le meme signe *)
 assert (S: 0<=(y0-x0)*(y2-x2) \/ 0<=(y0-x0)*(y1-x1) \/ 0<=(y1-x1)*(y2-x2)). { destruct (Rle_or_lt 0 (y0-x0)); destruct (Rle_or_lt 0 (y1-x1)); destruct (Rle_or_lt 0 (y2-x2)); first [left; nra|right; left; nra|right; right; nra]. }
 destruct S as [S|[S|S]].
 - destruct (paire m0 m2 m1 E x0 x2 y0 y2) as [V|[V|[V1 V2]]]; auto; try lra. assert (x1 = y1) by (apply (Tr x0 x2 y0 y2 x1 y1 m0 m2 m1); lra). destruct (Eg V1 H V2) as [V|[V|V]]; auto 8.
 - destruct (paire m0 m1 m2 E x0 x1 y0 y1) as [V|[V|[V1 V2]]]; auto 8; try lra. assert (x2 = y2) by (apply (Tr x0 x1 y0 y1 x2 y2 m0 m1 m2); lra). destruct (Eg V1 V2 H) as [V|[V|V]]; auto 8.
 - destruct (paire m1 m2 m0 E x1 x2 y1 y2) as [V|[V|[V1 V2]]]; auto 8; try lra. assert (x0 = y0) by (apply (Tr x1 x2 y1 y2 x0 y0 m1 m2 m0); lra). destruct (Eg H V1 V2) as [V|[V|V]]; auto 8. Qed.
(* eviter un nombre fini de mauvais angles *)
Definition ligne (q:R*R*R) t := fst (fst q)+snd (fst q)*cos t+snd q*sin t.
Lemma ligne_l q a b : Rabs (ligne q a-ligne q b)<=(Rabs (snd (fst q))+Rabs (snd q))*Rabs (a-b).
Proof. destruct q as [[al be] ga]. unfold ligne. cbn [fst snd].
 assert (Hc: Rabs (cos a-cos b)<=Rabs (a-b)). { destruct (MVT_gen cos b a (fun x => -sin x) (fun x _ => is_derive_cos x) (fun x _ => continuity_cos x)) as [x [_ E]]. rewrite E,Rabs_mult,Rabs_Ropp. pose proof (SIN_bound x). assert (Rabs (sin x)<=1) by (apply Rabs_le; lra). pose proof (Rabs_pos (a-b)). nra. }
 assert (Hs: Rabs (sin a-sin b)<=Rabs (a-b)). { destruct (MVT_gen sin b a (fun x => cos x) (fun x _ => is_derive_sin x) (fun x _ => continuity_sin x)) as [x [_ E]]. rewrite E,Rabs_mult. pose proof (COS_bound x). assert (Rabs (cos x)<=1) by (apply Rabs_le; lra). pose proof (Rabs_pos (a-b)). nra. }
 replace (al+be*cos a+ga*sin a-(al+be*cos b+ga*sin b)) with (be*(cos a-cos b)+ga*(sin a-sin b)) by ring. rewrite Rmult_plus_distr_r. apply ab2; apply abm; auto; lra. Qed.
Lemma evite (l:list (R*R*R)) : (forall q, In q l -> snd (fst q)^2+snd q^2<>0) -> forall c d, 0<d -> exists c' d', 0<d' /\ (forall t, Rabs (t-c')<=d' -> Rabs (t-c)<=d) /\ forall t, Rabs (t-c')<=d' -> forall q, In q l -> ligne q t<>0.
Proof. induction l as [|q l IH]; intros H c d Hd. exists c,d. split. exact Hd. split. intros t Ht. exact Ht. intros t _ q Hq. destruct Hq.
 destruct (IH (fun q' Hq => H q' (or_intror Hq)) c d Hd) as [c1 [d1 [D1 [I1 N1]]]].
 (* un point de l'intervalle ou la nouvelle condition est vraie *)
 assert (E: exists c2, Rabs (c2-c1)<=d1/2 /\ ligne q c2<>0).
 { set (s := Rmin (d1/2) 1). pose proof (Rmin_l (d1/2) 1). pose proof (Rmin_r (d1/2) 1). assert (s0: 0<s) by (apply Rmin_glb_lt; lra). fold s in H0,H1. destruct (Req_dec (ligne q c1) 0) as [E0|E0]; [|exists c1; split; auto; rewrite Rminus_diag_eq,Rabs_R0; lra].
   destruct (Req_dec (ligne q (c1+s)) 0) as [E1|E1]; [|exists (c1+s); split; auto; replace (c1+s-c1) with s by ring; rewrite Rabs_right; lra]. destruct (Req_dec (ligne q (c1-s)) 0) as [E2|E2]; [|exists (c1-s); split; auto; replace (c1-s-c1) with (-s) by ring; rewrite Rabs_Ropp,Rabs_right; lra].
   exfalso. apply (H q (or_introl eq_refl)). destruct q as [[al be] ga]. unfold ligne in *. cbn [fst snd] in *. rewrite cos_plus,sin_plus in E1. rewrite cos_minus,sin_minus in E2. assert (P1: s<PI) by (pose proof PI_RGT_0; pose proof PI2_1; lra). pose proof (sin_gt_0 s s0 P1) as S0. assert (C0: cos s<1). { rewrite <- cos_0. apply cos_decreasing_1; lra. }
   assert (U: be*cos c1+ga*sin c1 = 0). { apply Rmult_eq_reg_l with (cos s-1); [|lra]. lra. } assert (V: -be*sin c1+ga*cos c1 = 0). { apply Rmult_eq_reg_l with (sin s); [|lra]. lra. }
   transitivity ((be^2+ga^2)*(Rsqr (sin c1)+Rsqr (cos c1))). rewrite sin2_cos2. ring. transitivity ((be*cos c1+ga*sin c1)^2+(-be*sin c1+ga*cos c1)^2). unfold Rsqr. ring. rewrite U,V. ring. }
 destruct E as [c2 [Hc2 N2]]. set (La := Rabs (snd (fst q))+Rabs (snd q)+1). pose proof (Rabs_pos (snd (fst q))). pose proof (Rabs_pos (snd q)). assert (La1: 1<=La) by (unfold La; lra). apply Rabs_pos_lt in N2. set (nn := Rabs (ligne q c2)) in *.
 set (d2 := Rmin (d1/2) (nn/(2*La))). assert (d20: 0<d2) by (apply Rmin_glb_lt; [lra|apply Rdiv_lt_0_compat; lra]). pose proof (Rmin_l (d1/2) (nn/(2*La))). pose proof (Rmin_r (d1/2) (nn/(2*La))). fold d2 in H2,H3.
 assert (Sub: forall t, Rabs (t-c2)<=d2 -> Rabs (t-c1)<=d1). { intros t Ht. replace (t-c1) with ((t-c2)+(c2-c1)) by ring. eapply Rle_trans. apply Rabs_triang. lra. }
 exists c2,d2. split; auto. split. intros t Ht. apply I1. now apply Sub. intros t Ht q' [<-|Hq]; [|apply N1; auto]. intro Z. pose proof (ligne_l q t c2) as L. rewrite Z in L. replace (0-ligne q c2) with (-ligne q c2) in L by ring. rewrite Rabs_Ropp in L. fold nn in L.
 assert (B: (Rabs (snd (fst q))+Rabs (snd q))*Rabs (t-c2)<=La*d2). { apply Rmult_le_compat; auto using Rabs_pos; unfold La; lra. } assert (La*d2<=nn/2). { apply Rle_trans with (La*(nn/(2*La))). apply Rmult_le_compat_l; lra. right. field. lra. } lra. Qed.
