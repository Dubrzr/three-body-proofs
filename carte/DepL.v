(* Depart : etoiles 1 et 2 en (-1,0) et (1,0), etoile 3 dans un carre, toutes au repos. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool. From Bignums Require Import BigN BigZ. From Coquelicot Require Import Coquelicot.
Require Import Num Gen1 Gen2 Gen3 Gen4 Gen5 Prog Champ Poly Poly2 Pas Flot Ech Red Zeros Compte Val Point2 Repere Pasok Pasok2 Pasok3 Coupe Depart CritL CritL2. Import ListNotations.
Section Nv. Context {n:nat}. Local Open Scope bigZ_scope.
Fixpoint nwr (k:nat) (x z:tm n) : tm n := match k with O => z | S k => nwr k x (fin (co (tdv 1 (tdot 10 [z] [tsu (cst (3*Un)) (tdot 10 [tdot 10 [x] [z]] [z])]))) 0) end.
Definition invr (x:tm n) : option (tm n) := let z := nwr 5 x (cst (BigZ.sqrt (BigZ.shiftl 1 (3*P)/c0 x))) in let r := ma (tsu (cst Un) (tdot 10 [tdot 10 [x] [z]] [z])) in if BigZ.leb (2*r) Un && posi z then Some (elar z (2*mulu (ma z) r+1)) else None.
End Nv.
Definition mu1 (a b:tm 2) := tdot 10 [a] [b].
Definition depxy (xc hx yc hy:BigZ.t) : option (etat 2) := let x := ll 0 xc hx in let y := ll 1 yc hy in let un := cst Un in let y2 := mu1 y y in let xm := tsu x un in let xp := tad x un in
 let q1 := tad (mu1 xm xm) y2 in let q2 := tad (mu1 xp xp) y2 in
 match invr q1, invr q2 with Some i1, Some i2 => let r1 := mu1 q1 i1 in let r2 := mu1 q2 i2 in let de := cst (2*Un)%bigZ in
  let B1 := tsu (tad r2 de) r1 in let B2 := tsu (tad r1 de) r2 in let B3 := tsu (tad r1 r2) de in
  match invt B1, invt B2 with Some j1, Some j2 => Some (Et [un;cst 0%bigZ;un;cst 0%bigZ;un;cst 0%bigZ] [mu1 B2 j1;mu1 B3 j2;tdv 1%bigZ (mu1 B2 (tad (tad i1 i2) (cst (BigZ.shiftr Un 1))))] [] idm [0;0;0;0;0;0]%bigZ ns0) | _,_ => None end
 | _,_ => None end.
Open Scope R_scope.
Section Uv.
Context {n:nat}. Variable X:nat->R. Hypothesis HX : forall i, Rabs (X i)<=1.
Notation dans := (Poly2.dans (n:=n) X). Notation val := (Poly.val X n).
Lemma nwr_ok (a:tm n) : forall k (b:tm n), coh b -> er b = 0%bigZ -> coh (nwr k a b) /\ er (nwr k a b) = 0%bigZ.
Proof. induction k as [|k IH]; intros b C E; cbn [nwr]; auto. apply IH; [apply fin_coh|reflexivity]. Qed.
Lemma rac_pres t z : 0<z -> Rabs (1-t*z*z)<=1/2 -> 0<t /\ Rabs (/sqrt t-z)<=z*Rabs (1-t*z*z).
Proof. intros z0 H. apply Rabs_le_between in H. assert (P: 1/2<=t*(z*z)<=3/2) by lra. assert (z2: 0<z*z) by nra. assert (t0: 0<t). { apply Rmult_lt_reg_r with (z*z); auto. lra. } split; auto.
 set (s := sqrt t). assert (s0: 0<s) by now apply sqrt_lt_R0. assert (s2: s*s = t) by (apply sqrt_sqrt; lra). set (u := s*z). assert (u0: 0<u) by (unfold u; now apply Rmult_lt_0_compat). assert (u2: u*u = t*(z*z)) by (unfold u; rewrite <- s2; ring). assert (u1: 7/10<=u) by nra.
 replace (/s-z) with (z*((1-u)/u)) by (unfold u; field; lra). replace (1-t*z*z) with ((1-u)*(1+u)) by lra. rewrite !Rabs_mult,(Rabs_right z),(Rabs_right (1+u)) by lra. apply Rmult_le_compat_l. lra. unfold Rdiv. rewrite Rabs_mult,(Rabs_right (/u)) by (apply Rle_ge,Rlt_le,Rinv_0_lt_compat; lra). apply Rmult_le_compat_l. apply Rabs_pos.
 apply Rmult_le_reg_r with u; auto. rewrite Rinv_l by lra. nra. Qed.
Lemma invr_ok x a Z : dans x a -> invr a = Some Z -> 0<x /\ dans (/sqrt x) Z.
Proof. intros Ha E. unfold invr in E. cbv zeta in E. set (Y0 := nwr 5 a (cst (BigZ.sqrt (BigZ.shiftl 1 (3*P)/c0 a)%bigZ))) in *. destruct (nwr_ok a 5 (cst (BigZ.sqrt (BigZ.shiftl 1 (3*P)/c0 a)%bigZ)) (fin_coh _ _) eq_refl) as [C0 E0]. fold Y0 in C0,E0. clearbody Y0.
 pose proof (d_exact X Y0 C0 E0) as HY. set (y := val (co Y0)/u1) in *. set (r := ma (tsu (cst Un) (tdot 10 [tdot 10 [a] [Y0]] [Y0]))) in *. destruct (BigZ.leb (2*r) Un) eqn:R1; [|discriminate]. destruct (posi Y0) eqn:R2; [|discriminate]. cbn [andb] in E. apply some_inj in E. subst Z. apply zle in R1. rewrite zmul,Un_ok in R1. change (iz 2%bigZ) with 2 in R1. pose proof u1p as U.
 pose proof (posi_ok X HX _ _ HY R2) as y0. pose proof (ma_ok X HX _ _ (d_su X _ _ _ _ (d_un X) (d_1 X HX _ _ 10 _ _ (d_1 X HX _ _ 10 _ _ Ha HY) HY))) as K. fold r in K. assert (K2: Rabs (1-x*y*y)<=1/2). { apply Rmult_le_reg_r with u1; auto. lra. }
 destruct (rac_pres x y y0 K2) as [x0 K5]. split; auto. apply (d_elar X y); auto. pose proof (ma_ok X HX _ _ HY) as K3. pose proof (mulu_ok (ma Y0) r) as K4. rewrite zadd,zmul. change (iz 2%bigZ) with 2. change (iz 1%bigZ) with 1. rewrite (Rabs_right y) in K3 by lra.
 pose proof (Rabs_pos (1-x*y*y)) as p2. set (b := Rabs (1-x*y*y)) in *. set (A := iz (ma Y0)) in *. set (B := iz r) in *. set (M := iz (mulu (ma Y0) r)) in *.
 assert (K6: (y*u1)*(b*u1)<=A*B) by (apply Rmult_le_compat; auto; nra). assert (K7: y*b*u1<=M). { apply Rmult_le_reg_r with u1; auto. nra. } assert (0<=y*b*u1) by (apply Rmult_le_pos; [apply Rmult_le_pos|]; lra). apply Rle_trans with (y*b*u1). apply Rmult_le_compat_r; lra. lra. Qed.
End Uv.
Definition r23 (x y:R) := sqrt ((x-1)*(x-1)+y*y). Definition r13 (x y:R) := sqrt ((x+1)*(x+1)+y*y).
Definition bb1 x y := r13 x y+2-r23 x y. Definition bb2 x y := r23 x y+2-r13 x y. Definition bb3 x y := r23 x y+r13 x y-2.
Definition xd (x y:R) : vec := fun i => match i with 0 | 2 | 4 => 1%R | 1 | 3 | 5 => 0%R | 6 => (bb2 x y*/bb1 x y)%R | 7 => (bb3 x y*/bb2 x y)%R | 8 => (bb2 x y*(/r23 x y+/r13 x y+/2)/2)%R | _ => 0%R end%nat.
Section Dep.
Variable X:nat->R. Hypothesis HX : forall i, Rabs (X i)<=1.
Notation dans := (Poly2.dans (n:=2) X).
Local Opaque invt invr tdot tad tsu.
Lemma mu1_ok x y a b : dans x a -> dans y b -> dans (x*y) (mu1 a b). Proof. intros; unfold mu1. now apply (d_1 X HX). Qed.
Lemma hv t : 0<t -> t*/sqrt t = sqrt t. Proof. intro H. assert (0<sqrt t) by now apply sqrt_lt_R0. rewrite <- (sqrt_sqrt t) at 1 by lra. field. lra. Qed.
Theorem depxy_ok xc hx yc hy s : depxy xc hx yc hy = Some s -> let x := (iz xc+iz hx*X 0%nat)/u1 in let y := (iz yc+iz hy*X 1%nat)/u1 in formeE s /\ point X s (xd x y).
Proof. intro E. cbv zeta. set (x := (iz xc+iz hx*X 0%nat)/u1). set (y := (iz yc+iz hy*X 1%nat)/u1). unfold depxy in E. cbv zeta in E.
 assert (Dx: dans x (ll 0 xc hx)) by (apply (d_ll X); lia). assert (Dy: dans y (ll 1 yc hy)) by (apply (d_ll X); lia). set (tx := ll 0 xc hx) in *. set (ty := ll 1 yc hy) in *. pose proof (d_un (n:=2) X) as D1.
 pose proof (mu1_ok _ _ _ _ Dy Dy) as Dy2. pose proof (d_su X _ _ _ _ Dx D1) as Dm. pose proof (d_ad X _ _ _ _ Dx D1) as Dp. pose proof (d_ad X _ _ _ _ (mu1_ok _ _ _ _ Dm Dm) Dy2) as Dq1. pose proof (d_ad X _ _ _ _ (mu1_ok _ _ _ _ Dp Dp) Dy2) as Dq2.
 set (q1 := tad (mu1 (tsu tx (cst Un)) (tsu tx (cst Un))) (mu1 ty ty)) in *. set (q2 := tad (mu1 (tad tx (cst Un)) (tad tx (cst Un))) (mu1 ty ty)) in *.
 destruct (invr q1) as [i1|] eqn:E1; [|discriminate]. destruct (invr q2) as [i2|] eqn:E2; [|discriminate]. destruct (invr_ok X HX _ _ _ Dq1 E1) as [p1 Di1]. destruct (invr_ok X HX _ _ _ Dq2 E2) as [p2 Di2]. fold (r23 x y) in Di1. fold (r13 x y) in Di2.
 assert (Dr1: dans (r23 x y) (mu1 q1 i1)). { eapply (d_eq X). apply (mu1_ok _ _ _ _ Dq1 Di1). now apply hv. } assert (Dr2: dans (r13 x y) (mu1 q2 i2)). { eapply (d_eq X). apply (mu1_ok _ _ _ _ Dq2 Di2). now apply hv. }
 assert (D2: dans 2 (cst (2*Un)%bigZ)). { eapply (d_eq X). apply (d_cst X). rewrite zmul,Un_ok. change (iz 2%bigZ) with 2. field. pose proof u1p. lra. } assert (Dh: dans (/2) (cst (BigZ.shiftr Un 1))). { eapply (d_eq X). apply (d_cst X). assert (H1: iz (BigZ.shiftr Un 1)*2 = u1) by (unfold u1; rewrite <- mult_IZR; f_equal; vm_compute; reflexivity). pose proof u1p. apply Rmult_eq_reg_r with (2*u1); [|lra]. replace (iz (BigZ.shiftr Un 1)/u1*(2*u1)) with (iz (BigZ.shiftr Un 1)*2) by (field; lra). rewrite H1. field. }
 pose proof (d_su X _ _ _ _ (d_ad X _ _ _ _ Dr2 D2) Dr1) as DB1. pose proof (d_su X _ _ _ _ (d_ad X _ _ _ _ Dr1 D2) Dr2) as DB2. pose proof (d_su X _ _ _ _ (d_ad X _ _ _ _ Dr1 Dr2) D2) as DB3. fold (bb1 x y) in DB1. fold (bb2 x y) in DB2. fold (bb3 x y) in DB3.
 destruct (invt (tsu (tad (mu1 q2 i2) (cst (2*Un)%bigZ)) (mu1 q1 i1))) as [j1|] eqn:E3; [|discriminate]. destruct (invt (tsu (tad (mu1 q1 i1) (cst (2*Un)%bigZ)) (mu1 q2 i2))) as [j2|] eqn:E4; [|discriminate]. apply some_inj in E. subst s.
 apply (invt_ok X HX) with (x := bb1 x y) in E3 as [_ Dj1]; auto. apply (invt_ok X HX) with (x := bb2 x y) in E4 as [_ Dj2]; auto.
 split; [repeat split; reflexivity|]. exists (xd x y),(fun _ => 0). cbn [cP pa rh]. split; [|split; [|split]].
 - intros i Hi. cas i 6%nat; try lia; cbn [nth xd]; try exact D1; (eapply (d_eq X); [apply (d_cst X)|rewrite z0; unfold Rdiv; ring]).
 - intros j Hj. rewrite Rabs_R0,Rmult_0_l. cas j 6%nat; try lia; cbn [nz nth]; rewrite z0; lra.
 - intros i Hi. cbn [som]. ring.
 - intros i Hi. cas i 3%nat; try lia; cbn [nth xd Nat.add]. apply mu1_ok; auto. apply mu1_ok; auto.
   eapply (d_eq X). apply (d_tdv X HX 1%bigZ). vm_compute; discriminate. apply mu1_ok. exact DB2. apply (d_ad X). apply (d_ad X). exact Di1. exact Di2. exact Dh. change (IZR (2^zz 1%bigZ)) with 2. reflexivity. Qed.
End Dep.
