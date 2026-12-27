(* Bouger un peu les deux triangles pour eviter tous les cas particuliers. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool Classical. From Coquelicot Require Import Coquelicot.
Require Import Outil26 Gen5 Base30 Chaine30 Conc30 Lisse30 Exis30 Euler30 Flot30 Conv30 Etat30 Rot30 Donnee30 Taille30 Triple30 Spin31 Coupe31 Signe31. Import ListNotations. Open Scope R_scope.
Definition tg (p:R*R*R) (t:R) := fst (fst p)+snd (fst p)*cos t+snd p*sin t.
Definition nz3 (p:R*R*R) := ~(fst (fst p) = 0 /\ snd (fst p) = 0 /\ snd p = 0).
Lemma tg_c p t : continuous (tg p) t. Proof. unfold tg. apply ctp; [apply ctp; [apply continuous_const|]|]; apply ctm; try apply continuous_const; eapply cont_d; auto_derive; auto. Qed.
Lemma sin_p d : 0<d<1 -> 0<sin d. Proof. intro H. pose proof PI2_1. apply sin_gt_0; lra. Qed.
Lemma cos_p d : 0<d<1 -> cos d<1. Proof. intro H. pose proof (sin_p d H) as s. pose proof (sin2_cos2 d) as c. unfold Rsqr in c. pose proof (COS_bound d). destruct (Req_dec (cos d) 1) as [E|E]; [|lra]. rewrite E in c. assert (0<sin d*sin d) by now apply Rmult_lt_0_compat. lra. Qed.
(* une telle fonction n'est pas nulle sur tout un intervalle *)
Lemma tg1 p u v : nz3 p -> u<v -> exists t, u<t<v /\ tg p t<>0.
Proof. intros N Huv. apply NNPP. intro K. assert (Z: forall t, u<t<v -> tg p t = 0). { intros t Ht. apply NNPP. intro N2. apply K. now exists t. } apply N. destruct p as [[a b] c]. unfold tg in Z. cbn [fst snd] in *.
 set (m := (u+v)/2). set (d := Rmin (1/2) ((v-u)/4)). pose proof (Rmin_l (1/2) ((v-u)/4)) as d1. pose proof (Rmin_r (1/2) ((v-u)/4)) as d2. fold d in d1,d2. assert (d0: 0<d) by (apply Rmin_glb_lt; lra). pose proof (sin_p d ltac:(lra)) as sp. pose proof (cos_p d ltac:(lra)) as cp.
 pose proof (Z m ltac:(unfold m; lra)) as z0. pose proof (Z (m+d) ltac:(unfold m; lra)) as z1. pose proof (Z (m-d) ltac:(unfold m; lra)) as z2. rewrite cos_plus,sin_plus in z1. rewrite cos_minus,sin_minus in z2.
 assert (Q1: (1-cos d)*(b*cos m+c*sin m) = 0) by lra. assert (Q2: sin d*(c*cos m-b*sin m) = 0) by lra. apply Rmult_integral in Q1. apply Rmult_integral in Q2. destruct Q1 as [Q1|Q1]; [lra|]. destruct Q2 as [Q2|Q2]; [lra|]. pose proof (sin2_cos2 m) as sc. unfold Rsqr in sc.
 assert (b0: b = 0). { replace b with (b*(sin m*sin m+cos m*cos m)) by (rewrite sc; ring). replace (b*(sin m*sin m+cos m*cos m)) with (cos m*(b*cos m+c*sin m)-sin m*(c*cos m-b*sin m)) by ring. rewrite Q1,Q2. ring. }
 assert (c0: c = 0). { replace c with (c*(sin m*sin m+cos m*cos m)) by (rewrite sc; ring). replace (c*(sin m*sin m+cos m*cos m)) with (sin m*(b*cos m+c*sin m)+cos m*(c*cos m-b*sin m)) by ring. rewrite Q1,Q2. ring. }
 repeat split; auto. rewrite b0,c0 in z0. lra. Qed.
Theorem tgL (L:list (R*R*R)) : (forall p, In p L -> nz3 p) -> forall u v, u<v -> exists t, u<t<v /\ forall p, In p L -> tg p t<>0.
Proof. induction L as [|p L IH]; intros N u v Huv. exists ((u+v)/2). split. lra. intros p [].
 destruct (tg1 p u v (N p (or_introl eq_refl)) Huv) as [t [Ht Nt]]. destruct (tg_c p t (fun y => Rabs (y-tg p t)<Rabs (tg p t))) as [e He]. { assert (0<Rabs (tg p t)) by now apply Rabs_pos_lt. exists (mkposreal _ H). intros y Hy. exact Hy. }
 set (u' := Rmax u (t-e/2)). set (v' := Rmin v (t+e/2)). pose proof (cond_pos e) as ep. assert (Hu: u<=u' /\ t-e/2<=u' /\ u'<t) by (unfold u'; split; [apply Rmax_l|split; [apply Rmax_r|apply Rmax_lub_lt; lra]]). assert (Hv: v'<=v /\ v'<=t+e/2 /\ t<v') by (unfold v'; split; [apply Rmin_l|split; [apply Rmin_r|apply Rmin_glb_lt; lra]]).
 destruct (IH (fun q Hq => N q (or_intror Hq)) u' v' ltac:(lra)) as [s [Hs Ns]]. exists s. split. lra. intros q [<-|Hq]; [|auto]. intro E. pose proof (He s) as h. cbv beta in h. rewrite E in h. assert (B: ball t e s). { change (Rabs (s-t)<e). apply Rabs_lt_between. lra. } apply h in B. replace (0-tg p t) with (-tg p t) in B by ring. rewrite Rabs_Ropp in B. lra. Qed.
(* les cas particuliers a eviter, quand on tourne le triangle d'arrivee y *)
Definition rt (t:R) (y:vec) : vec := fun i => match i with 0%nat => cos t*y 0%nat-sin t*y 1%nat | 1%nat => sin t*y 0%nat+cos t*y 1%nat | 2%nat => cos t*y 2%nat-sin t*y 3%nat | _ => sin t*y 2%nat+cos t*y 3%nat end.
Definition G0 (x y:vec) := x 0%nat*(y 0%nat-2*y 2%nat)+x 1%nat*(y 1%nat-2*y 3%nat).
Definition G1 (x y:vec) := x 2%nat*(2*y 0%nat-y 2%nat)+x 3%nat*(2*y 1%nat-y 3%nat).
Definition G2 (x y:vec) := (x 0%nat-x 2%nat)*(y 0%nat+y 2%nat)+(x 1%nat-x 3%nat)*(y 1%nat+y 3%nat).
Definition gene (x y:vec) := aire x y<>0 /\ 0<K1 (dfr x y) /\ (G0 x (Dd x y)<>0 /\ G1 x (Dd x y)<>0 /\ G2 x (Dd x y)<>0) /\ (G0 y (Dd x y)<>0 /\ G1 y (Dd x y)<>0 /\ G2 y (Dd x y)<>0).
Definition H0 (x y:vec) := x 0%nat*(y 1%nat-2*y 3%nat)-x 1%nat*(y 0%nat-2*y 2%nat).
Definition H1 (x y:vec) := x 2%nat*(2*y 1%nat-y 3%nat)-x 3%nat*(2*y 0%nat-y 2%nat).
Definition H2 (x y:vec) := (x 0%nat-x 2%nat)*(y 1%nat+y 3%nat)-(x 1%nat-x 3%nat)*(y 0%nat+y 2%nat).
Lemma sq2 a b : a = 0 /\ b = 0 \/ 0<a^2+b^2.
Proof. pose proof (pow2_ge_0 a). pose proof (pow2_ge_0 b). destruct (Req_dec (a^2+b^2) 0) as [E|E]; [left|right; lra]. split; apply Rsqr_0_uniq; unfold Rsqr; lra. Qed.
Lemma prod0 a b c d : a*c+b*d = 0 -> a*d-b*c = 0 -> (a = 0 /\ b = 0) \/ (c = 0 /\ d = 0).
Proof. intros P Q. destruct (sq2 a b) as [H|H]; [now left|]. destruct (sq2 c d) as [H'|H']; [now right|]. exfalso. assert (E: (a^2+b^2)*(c^2+d^2) = 0) by (replace ((a^2+b^2)*(c^2+d^2)) with ((a*c+b*d)^2+(a*d-b*c)^2) by ring; rewrite P,Q; ring). assert (0<(a^2+b^2)*(c^2+d^2)) by now apply Rmult_lt_0_compat. lra. Qed.
Theorem tourne x y d : 0<d -> 0<crs x*crs y -> 0<K1 x+K1 y -> exists t, 0<t<d /\ gene x (rt t y).
Proof. intros d0 Hc Hk. assert (cx: crs x<>0) by (intro E; rewrite E in Hc; lra). assert (cy: crs y<>0) by (intro E; rewrite E in Hc; lra). unfold crs in cx,cy.
 set (L := [(crs x+crs y,x 0%nat*y 3%nat-x 1%nat*y 2%nat+x 3%nat*y 0%nat-x 2%nat*y 1%nat,x 0%nat*y 2%nat+x 1%nat*y 3%nat-x 3%nat*y 1%nat-x 2%nat*y 0%nat);
  (K1 x+K1 y,-Q1 x y,-Q1 x (fun i => match i with 0%nat => -y 1%nat | 1%nat => y 0%nat | 2%nat => -y 3%nat | _ => y 2%nat end));
  (G0 x x,G0 x y,-H0 x y); (G1 x x,G1 x y,-H1 x y); (G2 x x,G2 x y,-H2 x y); (G0 y y,G0 y x,H0 y x); (G1 y y,G1 y x,H1 y x); (G2 y y,G2 y x,H2 y x)]).
 assert (N: forall p, In p L -> nz3 p).
 { unfold L. intros p Hp. repeat destruct Hp as [<-|Hp]; try (now destruct Hp); unfold nz3; cbn [fst snd]; intros [e1 [e2 e3]].
   - assert (E: (x 0%nat^2+x 1%nat^2)*crs y = -(y 0%nat^2+y 1%nat^2)*crs x+(x 0%nat*y 0%nat+x 1%nat*y 1%nat)*(x 0%nat*y 3%nat-x 1%nat*y 2%nat+x 3%nat*y 0%nat-x 2%nat*y 1%nat)+(y 0%nat*x 1%nat-y 1%nat*x 0%nat)*(x 0%nat*y 2%nat+x 1%nat*y 3%nat-x 3%nat*y 1%nat-x 2%nat*y 0%nat)) by (unfold crs; ring). rewrite e2,e3 in E.
     assert (E2: crs y = -crs x) by lra. rewrite E2 in Hc. pose proof (pow2_ge_0 (crs x)). lra.
   - lra.
   - unfold G0,H0 in *. destruct (prod0 (x 0%nat) (x 1%nat) (y 0%nat-2*y 2%nat) (y 1%nat-2*y 3%nat) ltac:(lra) ltac:(lra)) as [[a b]|[a b]]. apply cx. rewrite a,b. ring. apply cy. replace (y 0%nat) with (2*y 2%nat) by lra. replace (y 1%nat) with (2*y 3%nat) by lra. ring.
   - unfold G1,H1 in *. destruct (prod0 (x 2%nat) (x 3%nat) (2*y 0%nat-y 2%nat) (2*y 1%nat-y 3%nat) ltac:(lra) ltac:(lra)) as [[a b]|[a b]]. apply cx. rewrite a,b. ring. apply cy. replace (y 2%nat) with (2*y 0%nat) by lra. replace (y 3%nat) with (2*y 1%nat) by lra. ring.
   - unfold G2,H2 in *. destruct (prod0 (x 0%nat-x 2%nat) (x 1%nat-x 3%nat) (y 0%nat+y 2%nat) (y 1%nat+y 3%nat) ltac:(lra) ltac:(lra)) as [[a b]|[a b]]. apply cx. replace (x 0%nat) with (x 2%nat) by lra. replace (x 1%nat) with (x 3%nat) by lra. ring. apply cy. replace (y 2%nat) with (-y 0%nat) by lra. replace (y 3%nat) with (-y 1%nat) by lra. ring.
   - unfold G0,H0 in *. destruct (prod0 (y 0%nat) (y 1%nat) (x 0%nat-2*x 2%nat) (x 1%nat-2*x 3%nat) ltac:(lra) ltac:(lra)) as [[a b]|[a b]]. apply cy. rewrite a,b. ring. apply cx. replace (x 0%nat) with (2*x 2%nat) by lra. replace (x 1%nat) with (2*x 3%nat) by lra. ring.
   - unfold G1,H1 in *. destruct (prod0 (y 2%nat) (y 3%nat) (2*x 0%nat-x 2%nat) (2*x 1%nat-x 3%nat) ltac:(lra) ltac:(lra)) as [[a b]|[a b]]. apply cy. rewrite a,b. ring. apply cx. replace (x 2%nat) with (2*x 0%nat) by lra. replace (x 3%nat) with (2*x 1%nat) by lra. ring.
   - unfold G2,H2 in *. destruct (prod0 (y 0%nat-y 2%nat) (y 1%nat-y 3%nat) (x 0%nat+x 2%nat) (x 1%nat+x 3%nat) ltac:(lra) ltac:(lra)) as [[a b]|[a b]]. apply cy. replace (y 0%nat) with (y 2%nat) by lra. replace (y 1%nat) with (y 3%nat) by lra. ring. apply cx. replace (x 2%nat) with (-x 0%nat) by lra. replace (x 3%nat) with (-x 1%nat) by lra. ring. }
 destruct (tgL L N 0 d d0) as [t [Ht P]]. exists t. split; auto. pose proof (sin2_cos2 t) as sc. unfold Rsqr in sc. set (s := sin t) in *. set (c := cos t) in *. assert (s2: s*s = 1-c*c) by lra.
 pose proof (P _ ltac:(left; reflexivity)) as p1. pose proof (P _ ltac:(right; left; reflexivity)) as p2. pose proof (P _ ltac:(do 2 right; left; reflexivity)) as p3. pose proof (P _ ltac:(do 3 right; left; reflexivity)) as p4. pose proof (P _ ltac:(do 4 right; left; reflexivity)) as p5. pose proof (P _ ltac:(do 5 right; left; reflexivity)) as p6. pose proof (P _ ltac:(do 6 right; left; reflexivity)) as p7. pose proof (P _ ltac:(do 7 right; left; reflexivity)) as p8.
 unfold tg in *. cbn [fst snd] in *. fold s c in p1,p2,p3,p4,p5,p6,p7,p8.
 assert (Rq: forall a b a' b', (c*a-s*b)*(c*a'-s*b')+(s*a+c*b)*(s*a'+c*b') = a*a'+b*b') by (intros; replace ((c*a-s*b)*(c*a'-s*b')+(s*a+c*b)*(s*a'+c*b')) with ((c*c+s*s)*(a*a'+b*b')) by ring; rewrite s2; ring).
 assert (Rc: forall a b a' b', (c*a-s*b)*(s*a'+c*b')-(s*a+c*b)*(c*a'-s*b') = a*b'-b*a') by (intros; replace ((c*a-s*b)*(s*a'+c*b')-(s*a+c*b)*(c*a'-s*b')) with ((c*c+s*s)*(a*b'-b*a')) by ring; rewrite s2; ring).
 split; [|split; [|split; [split; [|split]|split; [|split]]]].
 - intro E. apply p1. rewrite <- E. unfold aire,Dd,rt,crs. fold s c. pose proof (Rc (y 0%nat) (y 1%nat) (y 2%nat) (y 3%nat)) as r. lra.
 - destruct (Kq0 1 1 1 Rlt_0_1 Rlt_0_1 Rlt_0_1 (dfr x (rt t y))) as [q|q]; auto. exfalso. apply p2. rewrite q. rewrite !K1_e,!Q1_e. unfold dfr,rt. fold s c. pose proof (Rq (y 0%nat) (y 1%nat) (y 0%nat) (y 1%nat)) as r1. pose proof (Rq (y 2%nat) (y 3%nat) (y 2%nat) (y 3%nat)) as r2. pose proof (Rq (y 0%nat) (y 1%nat) (y 2%nat) (y 3%nat)) as r3. lra.
 - intro E. apply p3. rewrite <- E. unfold G0,H0,Dd,rt. fold s c. ring.
 - intro E. apply p4. rewrite <- E. unfold G1,H1,Dd,rt. fold s c. ring.
 - intro E. apply p5. rewrite <- E. unfold G2,H2,Dd,rt. fold s c. ring.
 - intro E. apply p6. rewrite <- E. unfold G0,H0,Dd,rt. fold s c. pose proof (Rq (y 0%nat) (y 1%nat) (y 0%nat) (y 1%nat)) as r1. pose proof (Rq (y 0%nat) (y 1%nat) (y 2%nat) (y 3%nat)) as r3. lra.
 - intro E. apply p7. rewrite <- E. unfold G1,H1,Dd,rt. fold s c. pose proof (Rq (y 2%nat) (y 3%nat) (y 2%nat) (y 3%nat)) as r2. pose proof (Rq (y 0%nat) (y 1%nat) (y 2%nat) (y 3%nat)) as r3. lra.
 - intro E. apply p8. rewrite <- E. unfold G2,H2,Dd,rt. fold s c. pose proof (Rq (y 0%nat) (y 1%nat) (y 0%nat) (y 1%nat)) as r1. pose proof (Rq (y 2%nat) (y 3%nat) (y 2%nat) (y 3%nat)) as r2. lra. Qed.
