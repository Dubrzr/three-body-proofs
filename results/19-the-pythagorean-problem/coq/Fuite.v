(* L'evasion : si a un instant le corps de masse 3 est assez loin du couple et s'en va assez vite, il s'en va pour toujours, et les deux autres tournent l'un autour de l'autre sans jamais se toucher. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool FunctionalExtensionality. From Coquelicot Require Import Coquelicot.
Require Import Num Gen1 Gen2 Gen5 Prog2 Pas2 Boule2 Champ2 Flot2 Local. Import ListNotations. Open Scope R_scope.
(* direction de fuite : (12,35)/37. Sx : distance dans cette direction entre le corps 3 et le centre du couple ; Wx sa vitesse ; -Fr son acceleration *)
Definition Sx (x:vec) := (12*(5*x 0%nat-4*x 2%nat)+35*(5*x 1%nat-4*x 3%nat))/333.
Definition Wx (x:vec) := (12*(5*x 4%nat-4*x 6%nat)+35*(5*x 5%nat-4*x 7%nat))/333.
Definition pa (x:vec) := (12*x 0%nat+35*x 1%nat)/37.
Definition pb (x:vec) := -((12*x 2%nat+35*x 3%nat)/37).
Definition Fr (x:vec) := 20/3*(pa x*G3 x)+16/3*(pb x*G2 x).
(* energie totale, moment cinetique du couple, aire du triangle *)
Definition En (x:vec) := 9/8*(((5*x 4%nat-4*x 6%nat)/9)^2+((5*x 5%nat-4*x 7%nat)/9)^2)+10/9*(U1 x^2+V1 x^2)-20*x 10%nat-12*x 9%nat-15*x 8%nat.
Definition Lb (x:vec) := X1 x*V1 x-Y1 x*U1 x.
Definition ar (x:vec) := x 2%nat*x 1%nat-x 3%nat*x 0%nat.
Definition tq (x:vec) := -(3*ar x*(G3 x-G2 x)).
Ltac dd := match goal with
 | |- is_derive (fun t => @?f t+@?g t) _ _ => eapply (dadd f g); dd
 | |- is_derive (fun t => @?f t-@?g t) _ _ => eapply (dsub f g); dd
 | |- is_derive (fun t => ?c*@?g t) _ _ => eapply (dsca g c); dd
 | |- is_derive (fun t => @?f t*@?g t) _ _ => eapply (dmul f g); dd
 | H : forall i, (i<11)%nat -> is_derive (fun t => ?f t i) ?t _ |- is_derive (fun t => ?f t ?k) ?t _ => apply (H k); lia
 end.
Section Der.
Variables (f:R->vec)(A B:R). Hypothesis S : solB f A B.
Lemma d_Sx t : A<t<B -> is_derive (fun t => Sx (f t)) t (Wx (f t)).
Proof. intro Ht. pose proof (S t Ht) as H. apply (is_derive_ext (fun t => 60/333*f t 0%nat-48/333*f t 2%nat+(175/333*f t 1%nat-140/333*f t 3%nat))). intro u. match goal with |- @eq _ ?a ?b => change (@eq R a b) end. unfold Sx. field. eapply dval; [dd|]. unfold Wx. cbn [F]. field. Qed.
Lemma d_Wx t : A<t<B -> is_derive (fun t => Wx (f t)) t (-Fr (f t)).
Proof. intro Ht. pose proof (S t Ht) as H. apply (is_derive_ext (fun t => 60/333*f t 4%nat-48/333*f t 6%nat+(175/333*f t 5%nat-140/333*f t 7%nat))). intro u. match goal with |- @eq _ ?a ?b => change (@eq R a b) end. unfold Wx. field. eapply dval; [dd|]. unfold Fr,pa,pb. cbn [F]. unfold Fa_,Fb_,facR,X1,Y1. field. Qed.
Lemma d_Lb t : A<t<B -> is_derive (fun t => Lb (f t)) t (tq (f t)).
Proof. intro Ht. pose proof (S t Ht) as H. unfold Lb,X1,Y1,U1,V1. eapply dval; [dd|]. unfold tq,ar. cbn [F]. unfold Fa_,Fb_,facR,X1,Y1. ring. Qed.
Lemma d_En t : A<t<B -> is_derive (fun t => En (f t)) t 0.
Proof. intro Ht. pose proof (S t Ht) as H. set (vx := fun t => 5*f t 4%nat-4*f t 6%nat). set (vy := fun t => 5*f t 5%nat-4*f t 7%nat). set (ex := fun t => f t 4%nat+f t 6%nat). set (ey := fun t => f t 5%nat+f t 7%nat).
 apply (is_derive_ext (fun t => 1/72*(vx t*vx t+vy t*vy t)+10/9*(ex t*ex t+ey t*ey t)-20*f t 10%nat-12*f t 9%nat-15*f t 8%nat)). intro u. match goal with |- @eq _ ?a ?b => change (@eq R a b) end. unfold En,U1,V1,vx,vy,ex,ey. field.
 unfold vx,vy,ex,ey. eapply dval; [dd|]. cbn [F]. unfold Fa_,Fb_,facR,s3,s2,s1,X1,Y1,U1,V1. field. Qed.
End Der.
(* ---- geometrie ---- *)
Lemma un_loin g a x y s : 0<g -> g*g*(x*x+y*y) = 1 -> a = (12*x+35*y)/37 -> 0<s -> s<=a -> g<=/s /\ 0<=a*(g*(g*g))<=/(s*s).
Proof. intros g0 E Ea S0 L. assert (a2: a*a<=x*x+y*y). { rewrite Ea. pose proof (pow2_ge_0 ((35*x-12*y)/37)) as Q. replace (x*x+y*y) with ((12*x+35*y)/37*((12*x+35*y)/37)+((35*x-12*y)/37)^2) by field. lra. }
 assert (a0: 0<a) by lra. assert (k: g*a<=1). { assert (0<g*a) by (apply Rmult_lt_0_compat; lra). assert ((g*a)*(g*a)<=1). { replace (g*a*(g*a)) with (g*g*(a*a)) by ring. rewrite <- E. apply Rmult_le_compat_l; nra. } nra. }
 assert (b: g*s<=1) by (assert (g*s<=g*a) by (apply Rmult_le_compat_l; lra); lra). assert (c: g<=/s) by (apply Rmult_le_reg_r with s; auto; rewrite Rinv_l by lra; lra). split; auto. assert (iS: 0</s) by now apply Rinv_0_lt_compat. split.
 - apply Rmult_le_pos. lra. apply Rmult_le_pos; nra. - replace (a*(g*(g*g))) with ((g*a)*(g*g)) by ring. rewrite Rinv_mult. replace (/s*/s) with (1*(/s*/s)) by ring. apply Rmult_le_compat; try nra. Qed.
Lemma rr g r : bonp g r -> 0</g /\ r = /g*/g. Proof. intros [g0 E]. split. now apply Rinv_0_lt_compat. apply Rmult_eq_reg_l with (g*g). rewrite E. field. lra. nra. Qed.
Lemma cote r : 0<r -> 2/3<=/r -> r<=3/2. Proof. intros r0 H. apply Rmult_le_reg_l with (/r). now apply Rinv_0_lt_compat. rewrite Rinv_l by lra. nra. Qed.
Lemma ecart1 x : bonG x -> 2/3<=x 10%nat -> /x 10%nat<=3/2 /\ -3/2<=pa x-pb x<=3/2.
Proof. intros [_ [_ B1]] H. destruct (rr _ _ B1) as [r0 E]. assert (r1_: /x 10%nat<=3/2) by (apply cote; auto; rewrite Rinv_inv; auto). split; auto. set (r := /x 10%nat) in *. unfold r1 in E.
 assert (Q: (pa x-pb x)^2<=r*r). { rewrite <- E. unfold pa,pb,X1,Y1. pose proof (pow2_ge_0 ((35*(x 0%nat+x 2%nat)-12*(x 1%nat+x 3%nat))/37)) as K. set (a := x 0%nat) in *. set (b := x 1%nat) in *. set (c := x 2%nat) in *. set (d := x 3%nat) in *.
   replace ((a+c)*(a+c)+(b+d)*(b+d)) with (((12*a+35*b)/37-(-((12*c+35*d)/37)))^2+((35*(a+c)-12*(b+d))/37)^2) by field. lra. }
 assert (r*r<=9/4) by nra. split; nra. Qed.
Lemma loin3 x s : bonG x -> 2/3<=x 10%nat -> s = Sx x-5/6 -> 0<s -> s<=pa x /\ s<=pb x /\ x 8%nat<=/s /\ x 9%nat<=/s /\ 0<=Fr x<=12*/(s*s).
Proof. intros B H Es S0. destruct (ecart1 x B H) as [_ D]. assert (ES: Sx x = (5*pa x+4*pb x)/9) by (unfold Sx,pa,pb; field). assert (La: s<=pa x) by lra. assert (Lc: s<=pb x) by lra. destruct B as [[g3 e3] [[g2 e2] _]].
 destruct (un_loin (x 8%nat) (pa x) (x 0%nat) (x 1%nat) s g3 e3 eq_refl S0 La) as [b1 c1]. destruct (un_loin (x 9%nat) (pb x) (-x 2%nat) (-x 3%nat) s g2 ltac:(unfold r2 in e2; rewrite <- e2; ring) ltac:(unfold pb; field) S0 Lc) as [b2 c2]. repeat split; auto; unfold Fr,G3,G2,q3,q2; lra. Qed.
Definition E0 := -(769/60).
Lemma ener x : En x = E0 -> 769/60+9/8*Wx x^2<=20*x 10%nat+12*x 9%nat+15*x 8%nat.
Proof. unfold En,E0. intro E. set (vx := (5*x 4%nat-4*x 6%nat)/9) in *. set (vy := (5*x 5%nat-4*x 7%nat)/9) in *. assert (EW: Wx x = (12*vx+35*vy)/37) by (unfold Wx,vx,vy; field). pose proof (pow2_ge_0 ((35*vx-12*vy)/37)) as K. assert (Q: vx^2+vy^2 = Wx x^2+((35*vx-12*vy)/37)^2) by (rewrite EW; field). pose proof (pow2_ge_0 (U1 x)). pose proof (pow2_ge_0 (V1 x)). lra. Qed.
Lemma serre_ x : bonG x -> En x = E0 -> 2/3<=x 10%nat -> 7+5/6<=Sx x -> 2<=Wx x -> 2/3<x 10%nat.
Proof. intros B E G S V. destruct (loin3 x (Sx x-5/6) B G eq_refl ltac:(lra)) as [_ [_ [a [b _]]]]. pose proof (ener x E). assert (/(Sx x-5/6)<=/7) by (apply Rinv_le_contravar; lra). assert (4<=Wx x^2) by nra. lra. Qed.
