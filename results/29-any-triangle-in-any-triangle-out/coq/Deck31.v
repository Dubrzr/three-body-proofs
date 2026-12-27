(* Les transformations qui changent la racine d'un seul cote (gm e s), et le lemme de traversee. *)
From Coq Require Import Reals Lra Lia Psatz Classical. From Coquelicot Require Import Coquelicot. Require Import Outil26 Gen5 Base30 Chaine30 Exis30 Euler30 Etat30 Spin31 Coupe31. Open Scope R_scope.
Definition gm (e:nat) (s:R) (z:vec) : vec := fun i =>
 let a := z 21%nat in let b := z 22%nat in let c := z 23%nat in let d := z 24%nat in
 if Nat.eqb i 21 then s*(match e with 0%nat => -d | 1%nat => c | _ => a end)
 else if Nat.eqb i 22 then s*(match e with 0%nat => c | 1%nat => d | _ => b end)
 else if Nat.eqb i 23 then s*(match e with 0%nat => b | 1%nat => a | _ => -c end)
 else if Nat.eqb i 24 then s*(match e with 0%nat => -a | 1%nat => b | _ => -d end)
 else if Nat.eqb i (4+2*e) then -z i else if Nat.eqb i (5+2*e) then -z i else z i.
Lemma gm_4 e s z : ext4 (gm e s z) z. Proof. intros i Hi. unfold gm. assert (H: forall k, (4<=k)%nat -> Nat.eqb i k = false) by (intros; apply Nat.eqb_neq; lia). rewrite !H by lia. reflexivity. Qed.
Lemma gm_l e s z f : (e<3)%nat -> (f<3)%nat -> l1 f (gm e s z) = (if Nat.eqb e f then -l1 f z else l1 f z) /\ l2 f (gm e s z) = (if Nat.eqb e f then -l2 f z else l2 f z).
Proof. intros He Hf. revert e He. apply t3; revert f Hf; apply t3; split; reflexivity. Qed.
Lemma gm_w e s z : (e<3)%nat -> (wa (gm e s z) = s*(match e with 0%nat => -wd z | 1%nat => wc z | _ => wa z end)) /\ wb (gm e s z) = s*(match e with 0%nat => wc z | 1%nat => wd z | _ => wb z end) /\ wc (gm e s z) = s*(match e with 0%nat => wb z | 1%nat => wa z | _ => -wc z end) /\ wd (gm e s z) = s*(match e with 0%nat => -wa z | 1%nat => wb z | _ => -wd z end).
Proof. intros _. repeat split; reflexivity. Qed.
Lemma gm_rel e s z : (e<3)%nat -> rel z -> rel (gm e s z).
Proof. intros He Rz f Hf. destruct (gm_l e s z f He Hf) as [-> ->]. destruct (s_ext f _ _ (gm_4 e s z)) as [-> [-> ->]]. destruct (Rz f Hf) as [a [b c]]. destruct (Nat.eqb e f); split; [lra|split; lra|lra|split; lra]. Qed.
Lemma gm_spr e s z : (e<3)%nat -> s*s = 1 -> spr z -> spr (gm e s z).
Proof. intros He s2 [a [b [c [d [f g]]]]]. unfold spr. destruct (gm_l e s z 0 He ltac:(lia)) as [-> ->]. destruct (gm_l e s z 1 He ltac:(lia)) as [-> ->]. destruct (gm_l e s z 2 He ltac:(lia)) as [-> ->]. destruct (gm_w e s z He) as [-> [-> [-> ->]]].
 assert (Q: forall u v, (s*u)*(s*v) = u*v) by (intros; replace (s*u*(s*v)) with (s*s*(u*v)) by ring; rewrite s2; ring). assert (Q2: forall u, (s*u)^2 = u^2) by (intros; replace ((s*u)^2) with (s*s*u^2) by ring; rewrite s2; ring). rewrite !Q,!Q2. revert e He. apply t3; cbn [Nat.eqb]; repeat split; lra. Qed.
Lemma gm_relS e s z : (e<3)%nat -> s*s = 1 -> relS z -> relS (gm e s z). Proof. intros He s2 [A B]. split. now apply gm_rel. now apply gm_spr. Qed.
Lemma gm_dt e s x y f : (e<3)%nat -> (f<3)%nat -> dt f x (gm e s y) = if Nat.eqb e f then -dt f x y else dt f x y. Proof. intros He Hf. unfold dt. destruct (gm_l e s y f He Hf) as [-> ->]. destruct (Nat.eqb e f); ring. Qed.
Lemma gm_xi e s x y : (e<3)%nat -> xi (gm e s x) y = xi x (gm e s y). Proof. intro He. unfold xi. destruct (gm_w e s x He) as [-> [-> [-> ->]]]. destruct (gm_w e s y He) as [-> [-> [-> ->]]]. revert e He. apply t3; ring. Qed.
Lemma gm_inv e s z : (e<3)%nat -> s*s = 1 -> exS (gm e s (gm e s z)) z.
Proof. intros He s2. split. - intros i Hi. unfold gm. do 10 (destruct i as [|i]; [revert e He; apply t3; cbn; ring|]). lia.
 - unfold exw. destruct (gm_w e s (gm e s z) He) as [-> [-> [-> ->]]]. destruct (gm_w e s z He) as [-> [-> [-> ->]]]. assert (Q: forall u, s*(s*u) = u) by (intro; replace (s*(s*u)) with (s*s*u) by ring; rewrite s2; ring). revert e He. apply t3; repeat split; rewrite ?Ropp_mult_distr_r_reverse,?Q; try ring; replace (s*-(s*-wa z)) with (s*s*wa z) by ring || idtac; try (rewrite s2; ring); nra. Qed.
(* cone : deux nombres complexes dont les carres sont dans un meme demi-plan ne sont jamais perpendiculaires *)
Lemma cone4 g1 g2 x1 x2 y1 y2 z1 z2 t1 t2 : let P := fun u v => 0<(g1^2-g2^2)*(u^2-v^2)+(2*g1*g2)*(2*u*v) in P x1 x2 -> P y1 y2 -> P z1 z2 -> P t1 t2 -> 0<x1*z1+x2*z2 -> 0<y1*t1+y2*t2 -> 0<(x1*y1+x2*y2)*(z1*t1+z2*t2).
Proof. cbv zeta beta. intros X Y Z T H K. assert (E: forall u v, (g1^2-g2^2)*(u^2-v^2)+(2*g1*g2)*(2*u*v) = (g1*u+g2*v)^2-(g1*v-g2*u)^2) by (intros; ring). rewrite E in X,Y,Z,T.
 set (n := g1^2+g2^2). assert (N: 0<n). { unfold n. apply Rnot_le_lt. intro L. pose proof (pow2_ge_0 g1). pose proof (pow2_ge_0 g2). assert (g1 = 0) by nra. assert (g2 = 0) by nra. subst. nra. }
 assert (D: forall a b c d, n*(a*c+b*d) = (g1*a+g2*b)*(g1*c+g2*d)+(g1*b-g2*a)*(g1*d-g2*c)) by (intros; unfold n; ring).
 (* meme signe que le produit des composantes principales *)
 assert (S: forall a b c d, (g1*b-g2*a)^2<(g1*a+g2*b)^2 -> (g1*d-g2*c)^2<(g1*c+g2*d)^2 -> 0<(a*c+b*d)*((g1*a+g2*b)*(g1*c+g2*d))).
 { intros a b c d A B. apply (Rmult_lt_reg_l n); auto. rewrite Rmult_0_r,<- Rmult_assoc,D. set (p := g1*a+g2*b) in *. set (q := g1*c+g2*d) in *. set (r := g1*b-g2*a) in *. set (s := g1*d-g2*c) in *. assert (P2: 0<p^2) by (pose proof (pow2_ge_0 r); lra). assert (Q2: 0<q^2) by (pose proof (pow2_ge_0 s); lra). assert ((r*s)^2<(p*q)^2). { replace ((r*s)^2) with (r^2*s^2) by ring. replace ((p*q)^2) with (p^2*q^2) by ring. pose proof (pow2_ge_0 r). pose proof (pow2_ge_0 s). apply Rle_lt_trans with (p^2*s^2). apply Rmult_le_compat_r; lra. apply Rmult_lt_compat_l; lra. }
   assert (0<(p*q)^2) by (replace ((p*q)^2) with (p^2*q^2) by ring; now apply Rmult_lt_0_compat). set (u := p*q) in *. set (v := r*s) in *. assert (0<=(u+v)^2) by apply pow2_ge_0. nra. }
 pose proof (S x1 x2 y1 y2 ltac:(lra) ltac:(lra)) as A1. pose proof (S z1 z2 t1 t2 ltac:(lra) ltac:(lra)) as A2. pose proof (S x1 x2 z1 z2 ltac:(lra) ltac:(lra)) as A3. pose proof (S y1 y2 t1 t2 ltac:(lra) ltac:(lra)) as A4.
 set (xg := g1*x1+g2*x2) in *. set (yg := g1*y1+g2*y2) in *. set (zg := g1*z1+g2*z2) in *. set (tg := g1*t1+g2*t2) in *. assert (B3: 0<xg*zg) by (apply (Rmult_lt_reg_l (x1*z1+x2*z2)); lra). assert (B4: 0<yg*tg) by (apply (Rmult_lt_reg_l (y1*t1+y2*t2)); lra).
 pose proof (Rmult_lt_0_compat _ _ A1 A2) as A5. pose proof (Rmult_lt_0_compat _ _ B3 B4) as B5. apply (Rmult_lt_reg_r ((xg*zg)*(yg*tg))); auto. rewrite Rmult_0_l. replace ((x1*y1+x2*y2)*(z1*t1+z2*t2)*((xg*zg)*(yg*tg))) with ((x1*y1+x2*y2)*(xg*yg)*((z1*t1+z2*t2)*(zg*tg))) by ring. exact A5. Qed.
(* le calcul de la traversee, en coordonnees propres p (fixe) et m (change de signe) *)
Lemma traverse_abs s r1 i1 r2 i2 : s*s = 1 -> r1*r2-i1*i2 = 0 -> 0<r1^2-i1^2+(r2^2-i2^2) -> 0<s*((r1^2+i1^2)-(r2^2+i2^2)) -> 0<s*(r1^2-r2^2).
Proof. intros s2 H K L. assert (Main: forall a b c d, 0<=a -> 0<=b -> 0<=c -> 0<=d -> a*b = c*d -> c+d<a+b -> b+d<a+c -> b<a). { intros a b c d a0 b0 c0 d0 E1 E2 E3. apply Rnot_le_lt. intro N. assert (F: (c-d)*(c-d)<(b-a)*(b-a)) by (assert ((c+d)*(c+d)<(a+b)*(a+b)) by (apply Rmult_le_0_lt_compat; lra); nra). assert (0<c-d) by lra. assert ((b-a)*(b-a)<=(c-d)*(c-d)) by (apply Rmult_le_compat; lra). lra. }
 pose proof (pow2_ge_0 r1). pose proof (pow2_ge_0 r2). pose proof (pow2_ge_0 i1). pose proof (pow2_ge_0 i2). assert (E: r1^2*r2^2 = i1^2*i2^2) by (replace (r1^2*r2^2) with ((r1*r2)^2) by ring; replace (r1*r2) with (i1*i2) by lra; ring).
 assert (S: s = 1 \/ s = -1) by (assert ((s-1)*(s+1) = 0) by lra; apply Rmult_integral in H4; destruct H4; [left|right]; lra). destruct S as [-> | ->].
 pose proof (Main (r1^2) (r2^2) (i1^2) (i2^2)) as M. lra. pose proof (Main (r2^2) (r1^2) (i2^2) (i1^2)) as M. lra. Qed.
