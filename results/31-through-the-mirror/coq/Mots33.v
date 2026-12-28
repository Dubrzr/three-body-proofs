(* Les mots de trois lettres : franchir la coupe e, puis la coupe f, puis la coupe g (avec g = e ou non).  Une calibration a deux vitesses intermediaires. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool Classical. From Coquelicot Require Import Coquelicot.
Require Import Outil26 Gen5 Base30 Chaine30 Conc30 Lisse30 Exis30 Euler30 Flot30 Conv30 Etat30 Rot30 Donnee30 Taille30 Triple30 Choix30 Coer30 Spin31 Exis31 Conc31 Rel31 Coupe31 Deck31 Traverse31 Topo31 Lisse31 Relie31 Tour31 Cert31 Iso31 Hopf31 Forme31 Desc31 Pli31 Choc31 Comp31 Mini31 Evene31 Classe31 Echange33. Open Scope R_scope.
(* le triangle de vitesses ou l'etoile e a la vitesse p et l'etoile f la vitesse r (tout est multiplie par 3) *)
Definition vef (e f:nat) (p1 p2 r1 r2:R) : nat->R := match e,f with
 | 0%nat,1%nat => v4 ((2*r1+p1)/3) ((2*r2+p2)/3) ((2*p1+r1)/3) ((2*p2+r2)/3) | 0%nat,_ => v4 ((-p1-2*r1)/3) ((-p2-2*r2)/3) ((p1-r1)/3) ((p2-r2)/3)
 | 1%nat,0%nat => v4 ((2*p1+r1)/3) ((2*p2+r2)/3) ((2*r1+p1)/3) ((2*r2+p2)/3) | 1%nat,_ => v4 ((p1-r1)/3) ((p2-r2)/3) ((-p1-2*r1)/3) ((-p2-2*r2)/3)
 | _,0%nat => v4 ((-2*p1-r1)/3) ((-2*p2-r2)/3) ((r1-p1)/3) ((r2-p2)/3) | _,_ => v4 ((r1-p1)/3) ((r2-p2)/3) ((-2*p1-r1)/3) ((-2*p2-r2)/3) end.
Ltac six e f := assert (Cas6: ((e = 0 /\ f = 1) \/ (e = 0 /\ f = 2) \/ (e = 1 /\ f = 0) \/ (e = 1 /\ f = 2) \/ (e = 2 /\ f = 0) \/ (e = 2 /\ f = 1))%nat) by lia; destruct Cas6 as [ [-> ->] | [ [-> ->] | [ [-> ->] | [ [-> ->] | [ [-> ->] | [-> ->] ] ] ] ] ].
Lemma vef_K e f p1 p2 r1 r2 : (e<3)%nat -> (f<3)%nat -> e<>f -> 18*K1 (vef e f p1 p2 r1 r2) = nrj p1 p2 r1 r2. Proof. intros He Hf N. unfold nrj. rewrite K1_e. six e f; cbn [vef v4]; field. Qed.
Lemma vef_e e f p1 p2 r1 r2 : (e<3)%nat -> (f<3)%nat -> e<>f -> T1_ e (vef e f p1 p2 r1 r2) = p1 /\ T2_ e (vef e f p1 p2 r1 r2) = p2. Proof. intros He Hf N. six e f; cbn [vef v4 T1_ T2_]; split; field. Qed.
Lemma vef_f e f p1 p2 r1 r2 : (e<3)%nat -> (f<3)%nat -> e<>f -> T1_ f (vef e f p1 p2 r1 r2) = r1 /\ T2_ f (vef e f p1 p2 r1 r2) = r2. Proof. intros He Hf N. six e f; cbn [vef v4 T1_ T2_]; split; field. Qed.
Lemma T_moins e x y : T1_ e (fun i => x i-y i) = T1_ e x-T1_ e y /\ T2_ e (fun i => x i-y i) = T2_ e x-T2_ e y. Proof. destruct e as [|[|e]]; cbn [T1_ T2_]; split; ring. Qed.
Lemma T_op e x : T1_ e (fun i => -x i) = -T1_ e x /\ T2_ e (fun i => -x i) = -T2_ e x. Proof. destruct e as [|[|e]]; cbn [T1_ T2_]; split; ring. Qed.
Definition sge (e:nat) := match e with 0%nat => 1 | _ => -1 end.
Section Z.
Variables zA zB : nat->R. Variable ep : R. Hypotheses (ep2 : ep*ep = 1).
Notation coupe := (coupe zA zB ep). Notation Dd := (Dd zA zB).
(* un changement de vitesse qui ne concerne que le cote e *)
Lemma cote_pos e q W : (e<3)%nat -> coupe e q -> T1_ e W = 0 -> T2_ e W = 0 -> 0<=ep*(sge e*(T1_ e Dd*s2 e W-T2_ e Dd*s1 e W)) -> 0<=Q1 q W.
Proof. intros He Hc E1 E2 P. pose proof (coupe_dot zA zB ep e q (-s1 e W/2) (-s2 e W/2) Hc) as G.
 destruct e as [|[|[|e]]]; try lia; cbn [T1_ T2_ s1 s2 sge] in *; unfold r0,v4 in G; rewrite Q1_e.
 - specialize (G ltac:(lra)). replace (W 2%nat) with (W 0%nat/2) by lra. replace (W 3%nat) with (W 1%nat/2) by lra. lra.
 - specialize (G ltac:(lra)). replace (W 0%nat) with (W 2%nat/2) by lra. replace (W 1%nat) with (W 3%nat/2) by lra. lra.
 - specialize (G ltac:(lra)). replace (W 2%nat) with (-W 0%nat) in * by lra. replace (W 3%nat) with (-W 1%nat) in * by lra. lra. Qed.
(* la condition : w est la vitesse commune de l'etoile f *)
Definition chg (e f:nat) (c1 c2:R) := sge e*(T1_ e Dd*s2 e (vef e f 0 0 c1 c2)-T2_ e Dd*s1 e (vef e f 0 0 c1 c2)).
Definition mot3 e f g w1 w2 := nrj (-T1_ e zA) (-T2_ e zA) w1 w2<=18*K1 zA /\ nrj (T1_ g zB) (T2_ g zB) w1 w2<=18*K1 zA /\
 0<=ep*chg e f (-T1_ f zA-w1) (-T2_ f zA-w2) /\ 0<=ep*chg g f (w1-T1_ f zB) (w2-T2_ f zB) /\ (e = g \/ 0<=ep*chg f g (T1_ e zA-w1-T1_ g zB) (T2_ e zA-w2-T2_ g zB)).
Lemma s_vef e f p1 p2 r1 r2 p1' p2' r1' r2' : (e<3)%nat -> (f<3)%nat -> e<>f -> forall i, (i<4)%nat -> vef e f p1 p2 r1 r2 i-vef e f p1' p2' r1' r2' i = vef e f (p1-p1') (p2-p2') (r1-r1') (r2-r2') i.
Proof. intros He Hf N. apply q4; six e f; cbn [vef v4]; field. Qed.
Lemma vef_T e f z : (e<3)%nat -> (f<3)%nat -> e<>f -> forall i, (i<4)%nat -> vef e f (T1_ e z) (T2_ e z) (T1_ f z) (T2_ f z) i = z i.
Proof. intros He Hf N. apply q4; six e f; cbn [vef v4 T1_ T2_]; field. Qed.
(* les deux vitesses sont determinees par deux etoiles *)
Lemma vef_un e f z z' : (e<3)%nat -> (f<3)%nat -> e<>f -> T1_ e z = T1_ e z' -> T2_ e z = T2_ e z' -> T1_ f z = T1_ f z' -> T2_ f z = T2_ f z' -> forall i, (i<4)%nat -> z i = z' i.
Proof. intros He Hf N A B C D i Hi. rewrite <- (vef_T e f z He Hf N i Hi),<- (vef_T e f z' He Hf N i Hi). now rewrite A,B,C,D. Qed.
Lemma chg_aire e f : (e<3)%nat -> (f<3)%nat -> e<>f -> chg f e (-T1_ e Dd) (-T2_ e Dd) = 2*aire zA zB.
Proof. intros He Hf N. unfold chg,aire. six e f; cbn [vef v4 T1_ T2_ s1 s2 sge]; field. Qed.
Lemma T_som e f g x : (e<3)%nat -> (f<3)%nat -> (g<3)%nat -> e<>f -> f<>g -> e<>g -> T1_ g x = -T1_ e x-T1_ f x /\ T2_ g x = -T2_ e x-T2_ f x.
Proof. intros He Hf Hg A B C. destruct e as [|[|[|e]]]; destruct f as [|[|[|f]]]; destruct g as [|[|[|g]]]; try lia; cbn [T1_ T2_]; split; ring. Qed.
Theorem cal3G e f g w1 w2 : 0<=ep*aire zA zB -> (e<3)%nat -> (f<3)%nat -> (g<3)%nat -> e<>f -> f<>g -> mot3 e f g w1 w2 ->
 exists V1 V2:nat->R, K1 V1<=K1 zA /\ K1 V2<=K1 zA /\ (forall q, coupe e q -> 0<=Q1 q (fun i => -zA i-V1 i)) /\ (forall q, coupe f q -> 0<=Q1 q (fun i => V1 i-V2 i)) /\ (forall q, coupe g q -> 0<=Q1 q (fun i => V2 i-zB i)).
Proof. intros epa He Hf Hg Nef Nfg [N1 [N2 [S1 [S3 S2]]]]. assert (Ngf: g<>f) by auto. set (V1 := vef e f (-T1_ e zA) (-T2_ e zA) w1 w2). set (V2 := vef g f (T1_ g zB) (T2_ g zB) w1 w2). exists V1,V2.
 pose proof (vef_K e f (-T1_ e zA) (-T2_ e zA) w1 w2 He Hf Nef) as k1. pose proof (vef_K g f (T1_ g zB) (T2_ g zB) w1 w2 Hg Hf Ngf) as k2. fold V1 in k1. fold V2 in k2.
 destruct (vef_e e f (-T1_ e zA) (-T2_ e zA) w1 w2 He Hf Nef) as [a1 a2]. destruct (vef_f e f (-T1_ e zA) (-T2_ e zA) w1 w2 He Hf Nef) as [a3 a4]. fold V1 in a1,a2,a3,a4. destruct (vef_e g f (T1_ g zB) (T2_ g zB) w1 w2 Hg Hf Ngf) as [b1 b2]. destruct (vef_f g f (T1_ g zB) (T2_ g zB) w1 w2 Hg Hf Ngf) as [b3 b4]. fold V2 in b1,b2,b3,b4.
 split; [lra|]. split; [lra|].
 (* un changement W qui ne touche pas l'etoile k : W = vef k l 0 0 c *)
 assert (U: forall k l W c1 c2 q, (k<3)%nat -> (l<3)%nat -> k<>l -> T1_ k W = 0 -> T2_ k W = 0 -> T1_ l W = c1 -> T2_ l W = c2 -> 0<=ep*chg k l c1 c2 -> coupe k q -> 0<=Q1 q W).
 { intros k l W c1 c2 q Hk Hl N E1 E2 E3 E4 P Hq. destruct (vef_e k l 0 0 c1 c2 Hk Hl N) as [u1 u2]. destruct (vef_f k l 0 0 c1 c2 Hk Hl N) as [u3 u4]. assert (X: ext4 W (vef k l 0 0 c1 c2)) by (intros i Hi; apply (vef_un k l); auto; congruence).
   apply (cote_pos k q W Hk Hq E1 E2). destruct (s_ext k _ _ X) as [x1 [x2 _]]. rewrite x1,x2. exact P. }
 split; [|split].
 - intros q Hq. destruct (T_moins e (fun i => -zA i) V1) as [t1 t2]. destruct (T_moins f (fun i => -zA i) V1) as [t3 t4]. destruct (T_op e zA) as [o1 o2]. destruct (T_op f zA) as [o3 o4]. rewrite o1,a1 in t1. rewrite o2,a2 in t2. rewrite o3,a3 in t3. rewrite o4,a4 in t4. apply (U e f _ _ _ q He Hf Nef) with (5 := S1); auto; lra.
 - intros q Hq. destruct (T_moins f V1 V2) as [t1 t2]. rewrite a3,b3 in t1. rewrite a4,b4 in t2. destruct (Nat.eq_dec e g) as [<-|N].
   + destruct (T_moins e V1 V2) as [t3 t4]. rewrite a1,b1 in t3. rewrite a2,b2 in t4. pose proof (chg_aire e f He Hf Nef) as ca. apply (U f e _ _ _ q Hf He (not_eq_sym Nef)) with (3 := t3) (4 := t4); auto; try lra.
     replace (-T1_ e zA-T1_ e zB) with (-T1_ e Dd) by (destruct e as [|[|e]]; cbn [T1_]; unfold Coupe31.Dd; ring). replace (-T2_ e zA-T2_ e zB) with (-T2_ e Dd) by (destruct e as [|[|e]]; cbn [T2_]; unfold Coupe31.Dd; ring). rewrite ca. lra.
   + destruct S2 as [E|S2]; [now destruct N|]. destruct (T_moins g V1 V2) as [t3 t4]. destruct (T_som e f g V1 He Hf Hg Nef Nfg N) as [s1_ s2_]. rewrite s1_,a1,a3,b1 in t3. rewrite s2_,a2,a4,b2 in t4. apply (U f g _ _ _ q Hf Hg Nfg) with (5 := S2); auto; lra.
 - intros q Hq. destruct (T_moins g V2 zB) as [t1 t2]. destruct (T_moins f V2 zB) as [t3 t4]. rewrite b1 in t1. rewrite b2 in t2. rewrite b3 in t3. rewrite b4 in t4. apply (U g f _ _ _ q Hg Hf Ngf) with (5 := S3); auto; lra. Qed.
End Z.
