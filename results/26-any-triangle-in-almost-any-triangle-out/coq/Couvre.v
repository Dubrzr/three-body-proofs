(* Trois astres egaux : parmi les six facons de choisir l'astre qui regarde la premiere rencontre et celui qui regarde la seconde, une au moins convient. *)
From Coq Require Import Reals Lra Lia Psatz List. From Coquelicot Require Import Coquelicot. Require Import Outil26 Kep. Import ListNotations. Open Scope R_scope.
Definition Q x y := 4*(x^2+x*y+y^2)-4*(x+y)+1.
Lemma Q_carre x y : 1/6<=x<=1/2 -> 1/6<=y<=1/2 -> Q x y<=0.
Proof. intros Hx Hy. replace (Q x y) with (4*(x-1/6)*(x-1/2)+4*(y-1/6)*(y-1/2)-2*((x-1/6)*(1/2-y)+(y-1/6)*(1/2-x))) by (unfold Q; field).
 assert (0<=(x-1/6)*(1/2-y)) by (apply Rmult_le_pos; lra). assert (0<=(y-1/6)*(1/2-x)) by (apply Rmult_le_pos; lra). assert (0<=(x-1/6)*(1/2-x)) by (apply Rmult_le_pos; lra). assert (0<=(y-1/6)*(1/2-y)) by (apply Rmult_le_pos; lra). lra. Qed.
Lemma Q_sym x y : Q x y = Q y x. Proof. unfold Q. ring. Qed.
(* Q est convexe en x, negatif en 1/6 et en x' *)
Lemma Q_conv x x' y : 1/6<=x<=x' -> 1/6<=y<=2/3 -> Q x' y<=0 -> Q x y<=0.
Proof. intros Hx Hy H. assert (H6: Q (1/6) y<=0). { replace (Q (1/6) y) with (-(4*((y-1/6)*(2/3-y)))) by (unfold Q; field). assert (0<=(y-1/6)*(2/3-y)) by (apply Rmult_le_pos; lra). lra. }
 destruct (Req_dec x' (1/6)) as [E|E]. replace x with (1/6) by lra. auto. assert (D: 0<x'-1/6) by lra.
 assert (Id: (x'-1/6)*Q x y = (x-1/6)*Q x' y+(x'-x)*Q (1/6) y-4*((x-1/6)*(x'-x))*(x'-1/6)) by (unfold Q; field).
 assert (A1: 0<=(x-1/6)*-Q x' y) by (apply Rmult_le_pos; lra). assert (A2: 0<=(x'-x)*-Q (1/6) y) by (apply Rmult_le_pos; lra). assert (A3: 0<=(x-1/6)*(x'-x)) by (apply Rmult_le_pos; lra). assert (A4: 0<=(x-1/6)*(x'-x)*(x'-1/6)) by (apply Rmult_le_pos; lra).
 destruct (Rle_or_lt (Q x y) 0); auto. assert (0<(x'-1/6)*Q x y) by now apply Rmult_lt_0_compat. lra. Qed.
(* les carres des trois cotes d'un vrai triangle (peut-etre plat), de somme 1 *)
Definition cotes x0 x1 x2 := (0<=x0<=2/3 /\ 0<=x1<=2/3 /\ 0<=x2<=2/3) /\ x0+x1+x2 = 1 /\ (Q x0 x1<=0 /\ Q x0 x2<=0 /\ Q x1 x2<=0).
Definition va x y := 1/6<=x /\ 1/6<=y /\ Q x y<=0.
(* va x_j y_i : j regarde la premiere rencontre, i la seconde *)
Theorem couvre x0 x1 x2 y0 y1 y2 : cotes x0 x1 x2 -> cotes y0 y1 y2 -> va x1 y0 \/ va x2 y0 \/ va x0 y1 \/ va x2 y1 \/ va x0 y2 \/ va x1 y2.
Proof. intros [[a0 [a1 a2]] [aS [a3 [a4 a5]]]] [[b0 [b1 b2]] [bS [b3 [b4 b5]]]].
 assert (C1: forall x y, 1/6<=x<=1/2 -> 1/6<=y<=1/2 -> va x y) by (intros; split; [lra|split; [lra|now apply Q_carre]]).
 assert (C2: forall x x' y, 1/6<=x<=x' -> 1/6<=y<=2/3 -> Q x' y<=0 -> va x y) by (intros x x' y H1 H2 H3; split; [lra|split; [lra|now apply (Q_conv x x')]]).
 assert (C3: forall x y y', 1/6<=y<=y' -> 1/6<=x<=2/3 -> Q x y'<=0 -> va x y) by (intros x y y' H1 H2 H3; split; [lra|split; [lra|rewrite Q_sym; apply (Q_conv y y'); auto; now rewrite Q_sym]]).
 (* le cas ou un seul numero convient, le meme pour les deux triangles *)
 assert (K: forall xk xa xb yk ya yb, xk+xa+xb = 1 -> yk+ya+yb = 1 -> 1/6<=xk<=1/2 -> 1/6<=yk<=1/2 -> 0<=xa<=2/3 -> 0<=xb<=2/3 -> 0<=ya<=2/3 -> 0<=yb<=2/3 -> Q xk xa<=0 -> Q xk xb<=0 -> Q yk ya<=0 -> Q yk yb<=0 -> va xk ya \/ va xk yb \/ va xa yk \/ va xb yk).
 { intros xk xa xb yk ya yb S1 S2 Hx Hy A1 A2 A3 A4 Q1 Q2 Q3 Q4. destruct (Rle_or_lt xk yk) as [L|L].
   - destruct (Rle_or_lt ya yb). right; left. apply (C2 xk yk yb); auto; lra. left. apply (C2 xk yk ya); auto; lra.
   - destruct (Rle_or_lt xa xb). right; right; right. apply (C3 xb yk xk); try lra. now rewrite Q_sym. right; right; left. apply (C3 xa yk xk); try lra. now rewrite Q_sym. }
 assert (Dx: 1/6<=x0<=1/2 \/ 1/6<=x1<=1/2 \/ 1/6<=x2<=1/2). { destruct (Rle_dec (1/6) x0),(Rle_dec x0 (1/2)),(Rle_dec (1/6) x1),(Rle_dec x1 (1/2)),(Rle_dec (1/6) x2),(Rle_dec x2 (1/2)); first [left; lra|right; left; lra|right; right; lra|exfalso; lra]. }
 assert (Dy: 1/6<=y0<=1/2 \/ 1/6<=y1<=1/2 \/ 1/6<=y2<=1/2). { destruct (Rle_dec (1/6) y0),(Rle_dec y0 (1/2)),(Rle_dec (1/6) y1),(Rle_dec y1 (1/2)),(Rle_dec (1/6) y2),(Rle_dec y2 (1/2)); first [left; lra|right; left; lra|right; right; lra|exfalso; lra]. }
 pose proof (Q_sym x0 x1). pose proof (Q_sym x0 x2). pose proof (Q_sym x1 x2). pose proof (Q_sym y0 y1). pose proof (Q_sym y0 y2). pose proof (Q_sym y1 y2).
 destruct Dx as [Dx|[Dx|Dx]]; destruct Dy as [Dy|[Dy|Dy]].
 - destruct (K x0 x1 x2 y0 y1 y2) as [T|[T|[T|T]]]; auto; try lra; tauto.
 - right; right; left. now apply C1. - right; right; right; right; left. now apply C1. - left. now apply C1.
 - destruct (K x1 x0 x2 y1 y0 y2) as [T|[T|[T|T]]]; auto; try lra; tauto.
 - do 5 right. now apply C1. - right; left. now apply C1. - right; right; right; left. now apply C1.
 - destruct (K x2 x0 x1 y2 y0 y1) as [T|[T|[T|T]]]; auto; try lra; tauto. Qed.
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
