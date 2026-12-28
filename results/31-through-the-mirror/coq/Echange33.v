(* Les deux etoiles e et f : un chemin qui franchit la coupe e et la coupe f, dans un ordre ou dans l'autre, ne gagne rien, des que les deux triangles croises n'ont pas trop d'energie. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool Classical. From Coquelicot Require Import Coquelicot.
Require Import Outil26 Gen5 Base30 Chaine30 Conc30 Lisse30 Exis30 Euler30 Flot30 Conv30 Etat30 Rot30 Donnee30 Taille30 Triple30 Choix30 Coer30 Spin31 Exis31 Conc31 Rel31 Coupe31 Deck31 Traverse31 Topo31 Lisse31 Relie31 Tour31 Cert31 Iso31 Hopf31 Forme31 Desc31 Pli31 Choc31 Comp31 Mini31 Evene31 Classe31. Open Scope R_scope.
(* trois fois la vitesse de l'etoile qui n'est pas sur le cote e *)
Definition T1_ (e:nat) (z:nat->R) := match e with 0%nat => 2*z 2%nat-z 0%nat | 1%nat => 2*z 0%nat-z 2%nat | _ => -(z 0%nat+z 2%nat) end.
Definition T2_ (e:nat) (z:nat->R) := match e with 0%nat => 2*z 3%nat-z 1%nat | 1%nat => 2*z 1%nat-z 3%nat | _ => -(z 1%nat+z 3%nat) end.
(* l'energie (fois 18) du triangle qui a la vitesse p pour l'etoile e et r pour l'etoile f *)
Definition nrj (p1 p2 r1 r2:R) := p1^2+p2^2+(r1^2+r2^2)+((p1+r1)^2+(p2+r2)^2).
Definition cro (e f:nat) (x y:nat->R) := nrj (-T1_ e x) (-T2_ e x) (T1_ f y) (T2_ f y).
Section Z.
Variables zA zB : nat->R. Variable ep : R. Hypotheses (ep2 : ep*ep = 1) (epa : 0<=ep*aire zA zB).
Notation coupe := (coupe zA zB ep).
Lemma cal2 e f : (e<3)%nat -> (f<3)%nat -> e<>f -> cro e f zA zB<=18*K1 zA -> exists V:nat->R, K1 V<=K1 zA /\ (forall q, coupe e q -> 0<=Q1 q (fun i => -zA i-V i)) /\ (forall q, coupe f q -> 0<=Q1 q (fun i => V i-zB i)).
Proof. intros He Hf N P. unfold cro,nrj in P. rewrite K1_e in P. pose proof epa as Ha. unfold aire in Ha.
 set (d0 := Dd zA zB 0%nat) in *. set (d1 := Dd zA zB 1%nat) in *. set (d2 := Dd zA zB 2%nat) in *. set (d3 := Dd zA zB 3%nat) in *. assert (B0: zB 0%nat = d0-zA 0%nat) by (unfold d0,Dd; ring). assert (B1: zB 1%nat = d1-zA 1%nat) by (unfold d1,Dd; ring). assert (B2: zB 2%nat = d2-zA 2%nat) by (unfold d2,Dd; ring). assert (B3: zB 3%nat = d3-zA 3%nat) by (unfold d3,Dd; ring).
 assert (C: ((e = 0 /\ f = 1) \/ (e = 0 /\ f = 2) \/ (e = 1 /\ f = 0) \/ (e = 1 /\ f = 2) \/ (e = 2 /\ f = 0) \/ (e = 2 /\ f = 1))%nat) by lia.
 set (x0 := zA 0%nat) in *. set (x1 := zA 1%nat) in *. set (x2 := zA 2%nat) in *. set (x3 := zA 3%nat) in *.
 destruct C as [ [-> ->] | [ [-> ->] | [ [-> ->] | [ [-> ->] | [ [-> ->] | [-> ->] ] ] ] ] ]; cbn [T1_ T2_] in P; fold x0 x1 x2 x3 in P; rewrite B0,B1,B2,B3 in P.
 - set (p1 := -(2*x2-x0)) in *. set (p2 := -(2*x3-x1)) in *. set (r1 := 2*(d0-x0)-(d2-x2)) in *. set (r2 := 2*(d1-x1)-(d3-x3)) in *.
   exists (v4 ((2*r1+p1)/3) ((2*r2+p2)/3) ((2*p1+r1)/3) ((2*p2+r2)/3)). split; [|split].
   + rewrite !K1_e. cbn [v4]. fold x0 x1 x2 x3. unfold p1,p2,r1,r2 in *. lra.
   + intros q Hc. pose proof (coupe_dot zA zB ep 0 q (-(-x0-((2*r1+p1)/3))/2) (-(-x1-((2*r2+p2)/3))/2) Hc) as G. rewrite Q1_e. cbn [v4]. cbn [s1 s2] in G. unfold r0,v4 in G. fold d0 d1 d2 d3 x0 x1 x2 x3 in G |- *. unfold p1,p2,r1,r2 in *. specialize (G ltac:(lra)). lra.
   + intros q Hc. pose proof (coupe_dot zA zB ep 1 q (-(((2*p1+r1)/3)-(d2-x2))/2) (-(((2*p2+r2)/3)-(d3-x3))/2) Hc) as G. rewrite Q1_e. cbn [v4]. rewrite B0,B1,B2,B3. cbn [s1 s2] in G. unfold r0,v4 in G. fold d0 d1 d2 d3 x0 x1 x2 x3 in G |- *. unfold p1,p2,r1,r2 in *. specialize (G ltac:(lra)). lra.
 - set (p1 := -(2*x2-x0)) in *. set (p2 := -(2*x3-x1)) in *. set (r1 := -((d0-x0)+(d2-x2))) in *. set (r2 := -((d1-x1)+(d3-x3))) in *.
   exists (v4 ((-p1-2*r1)/3) ((-p2-2*r2)/3) ((p1-r1)/3) ((p2-r2)/3)). split; [|split].
   + rewrite !K1_e. cbn [v4]. fold x0 x1 x2 x3. unfold p1,p2,r1,r2 in *. lra.
   + intros q Hc. pose proof (coupe_dot zA zB ep 0 q (-(-x0-((-p1-2*r1)/3))/2) (-(-x1-((-p2-2*r2)/3))/2) Hc) as G. rewrite Q1_e. cbn [v4]. cbn [s1 s2] in G. unfold r0,v4 in G. fold d0 d1 d2 d3 x0 x1 x2 x3 in G |- *. unfold p1,p2,r1,r2 in *. specialize (G ltac:(lra)). lra.
   + intros q Hc. pose proof (coupe_dot zA zB ep 2 q (-((((-p1-2*r1)/3)-(d0-x0))-(((p1-r1)/3)-(d2-x2)))/2) (-((((-p2-2*r2)/3)-(d1-x1))-(((p2-r2)/3)-(d3-x3)))/2) Hc) as G. rewrite Q1_e. cbn [v4]. rewrite B0,B1,B2,B3. cbn [s1 s2] in G. unfold r0,v4 in G. fold d0 d1 d2 d3 x0 x1 x2 x3 in G |- *. unfold p1,p2,r1,r2 in *. specialize (G ltac:(lra)). lra.
 - set (p1 := -(2*x0-x2)) in *. set (p2 := -(2*x1-x3)) in *. set (r1 := 2*(d2-x2)-(d0-x0)) in *. set (r2 := 2*(d3-x3)-(d1-x1)) in *.
   exists (v4 ((2*p1+r1)/3) ((2*p2+r2)/3) ((2*r1+p1)/3) ((2*r2+p2)/3)). split; [|split].
   + rewrite !K1_e. cbn [v4]. fold x0 x1 x2 x3. unfold p1,p2,r1,r2 in *. lra.
   + intros q Hc. pose proof (coupe_dot zA zB ep 1 q (-(-x2-((2*r1+p1)/3))/2) (-(-x3-((2*r2+p2)/3))/2) Hc) as G. rewrite Q1_e. cbn [v4]. cbn [s1 s2] in G. unfold r0,v4 in G. fold d0 d1 d2 d3 x0 x1 x2 x3 in G |- *. unfold p1,p2,r1,r2 in *. specialize (G ltac:(lra)). lra.
   + intros q Hc. pose proof (coupe_dot zA zB ep 0 q (-(((2*p1+r1)/3)-(d0-x0))/2) (-(((2*p2+r2)/3)-(d1-x1))/2) Hc) as G. rewrite Q1_e. cbn [v4]. rewrite B0,B1,B2,B3. cbn [s1 s2] in G. unfold r0,v4 in G. fold d0 d1 d2 d3 x0 x1 x2 x3 in G |- *. unfold p1,p2,r1,r2 in *. specialize (G ltac:(lra)). lra.
 - set (p1 := -(2*x0-x2)) in *. set (p2 := -(2*x1-x3)) in *. set (r1 := -((d0-x0)+(d2-x2))) in *. set (r2 := -((d1-x1)+(d3-x3))) in *.
   exists (v4 ((p1-r1)/3) ((p2-r2)/3) ((-p1-2*r1)/3) ((-p2-2*r2)/3)). split; [|split].
   + rewrite !K1_e. cbn [v4]. fold x0 x1 x2 x3. unfold p1,p2,r1,r2 in *. lra.
   + intros q Hc. pose proof (coupe_dot zA zB ep 1 q (-(-x2-((-p1-2*r1)/3))/2) (-(-x3-((-p2-2*r2)/3))/2) Hc) as G. rewrite Q1_e. cbn [v4]. cbn [s1 s2] in G. unfold r0,v4 in G. fold d0 d1 d2 d3 x0 x1 x2 x3 in G |- *. unfold p1,p2,r1,r2 in *. specialize (G ltac:(lra)). lra.
   + intros q Hc. pose proof (coupe_dot zA zB ep 2 q (-((((p1-r1)/3)-(d0-x0))-(((-p1-2*r1)/3)-(d2-x2)))/2) (-((((p2-r2)/3)-(d1-x1))-(((-p2-2*r2)/3)-(d3-x3)))/2) Hc) as G. rewrite Q1_e. cbn [v4]. rewrite B0,B1,B2,B3. cbn [s1 s2] in G. unfold r0,v4 in G. fold d0 d1 d2 d3 x0 x1 x2 x3 in G |- *. unfold p1,p2,r1,r2 in *. specialize (G ltac:(lra)). lra.
 - set (p1 := x0+x2) in *. set (p2 := x1+x3) in *. set (r1 := 2*(d2-x2)-(d0-x0)) in *. set (r2 := 2*(d3-x3)-(d1-x1)) in *.
   exists (v4 ((-2*p1-r1)/3) ((-2*p2-r2)/3) ((r1-p1)/3) ((r2-p2)/3)). split; [|split].
   + rewrite !K1_e. cbn [v4]. fold x0 x1 x2 x3. unfold p1,p2,r1,r2 in *. lra.
   + intros q Hc. pose proof (coupe_dot zA zB ep 2 q (-((-x0-((-2*p1-r1)/3))-(-x2-((r1-p1)/3)))/2) (-((-x1-((-2*p2-r2)/3))-(-x3-((r2-p2)/3)))/2) Hc) as G. rewrite Q1_e. cbn [v4]. cbn [s1 s2] in G. unfold r0,v4 in G. fold d0 d1 d2 d3 x0 x1 x2 x3 in G |- *. unfold p1,p2,r1,r2 in *. specialize (G ltac:(lra)). lra.
   + intros q Hc. pose proof (coupe_dot zA zB ep 0 q (-(((-2*p1-r1)/3)-(d0-x0))/2) (-(((-2*p2-r2)/3)-(d1-x1))/2) Hc) as G. rewrite Q1_e. cbn [v4]. rewrite B0,B1,B2,B3. cbn [s1 s2] in G. unfold r0,v4 in G. fold d0 d1 d2 d3 x0 x1 x2 x3 in G |- *. unfold p1,p2,r1,r2 in *. specialize (G ltac:(lra)). lra.
 - set (p1 := x0+x2) in *. set (p2 := x1+x3) in *. set (r1 := 2*(d0-x0)-(d2-x2)) in *. set (r2 := 2*(d1-x1)-(d3-x3)) in *.
   exists (v4 ((r1-p1)/3) ((r2-p2)/3) ((-2*p1-r1)/3) ((-2*p2-r2)/3)). split; [|split].
   + rewrite !K1_e. cbn [v4]. fold x0 x1 x2 x3. unfold p1,p2,r1,r2 in *. lra.
   + intros q Hc. pose proof (coupe_dot zA zB ep 2 q (-((-x0-((r1-p1)/3))-(-x2-((-2*p1-r1)/3)))/2) (-((-x1-((r2-p2)/3))-(-x3-((-2*p2-r2)/3)))/2) Hc) as G. rewrite Q1_e. cbn [v4]. cbn [s1 s2] in G. unfold r0,v4 in G. fold d0 d1 d2 d3 x0 x1 x2 x3 in G |- *. unfold p1,p2,r1,r2 in *. specialize (G ltac:(lra)). lra.
   + intros q Hc. pose proof (coupe_dot zA zB ep 1 q (-(((-2*p1-r1)/3)-(d2-x2))/2) (-(((-2*p2-r2)/3)-(d3-x3))/2) Hc) as G. rewrite Q1_e. cbn [v4]. rewrite B0,B1,B2,B3. cbn [s1 s2] in G. unfold r0,v4 in G. fold d0 d1 d2 d3 x0 x1 x2 x3 in G |- *. unfold p1,p2,r1,r2 in *. specialize (G ltac:(lra)). lra. Qed.
End Z.
Lemma dt_echS e c x y : (e<3)%nat -> dt e x (echS c y) = sqrt c*dt e x y.
Proof. intro He. unfold dt,l1,l2. destruct e as [|[|[|e]]]; try lia; cbn [echS Nat.add Nat.mul]; ring. Qed.
Lemma dt_ex e x y y' : (e<3)%nat -> exS y y' -> dt e x y = dt e x y'.
Proof. intros He [E _]. unfold dt. destruct (l_ext e y y' He E) as [-> ->]. reflexivity. Qed.
Lemma c14 h X Y dl g A B T S : MiS h X Y dl g A B T S -> forall t i, 0<=t<=T -> I14 i -> continuous (fun t => g t i) t.
Proof. intros H t i Ht Hi. destruct (miR _ _ _ _ _ _ _ _ _ H t Ht) as [_ [a [b [c d]]]]. destruct Hi as [Hi|Hi]. apply (mv_c 1 1 1 dl g A B (miM _ _ _ _ _ _ _ _ _ H)). now apply (mr h _ _ dl g A B T S H). lia. assert (K: i = 21%nat \/ i = 22%nat \/ i = 23%nat \/ i = 24%nat) by lia. destruct K as [->|[->|[->| ->]]]; assumption. Qed.
Section V.
Variables XA XB : vec. Variable ep : R. Hypotheses (RA : relS XA) (ep2 : ep*ep = 1) (epa : 0<ep*aire XA XB) (EK : K1 XB = K1 XA).
Variable ref : vec. Hypotheses (Rf : relS ref) (Ef : ext4 ref (r0 XA XB ep)) (CA : forall e, (e<3)%nat -> 0<dt e ref XA).
Variable Y : vec. Hypotheses (EY : ext4 Y XB).
Variables e f : nat. Hypotheses (He : (e<3)%nat) (Hf : (f<3)%nat) (N : e<>f) (Ye : dt e ref Y<0) (Yf : dt f ref Y<0) (P1 : cro e f XA XB<=18*K1 XA) (P2 : cro f e XA XB<=18*K1 XA).
Theorem evt2 n dl g A B T S : 0<n -> 0<dl -> MiS (K1 XA) (echS n XA) (echS n Y) dl g A B T S -> exists t1 t3, 0<=t1<=t3 /\ t3<=T /\ Ev XA XB ep (g t1) /\ Ev XA XB ep (g t3) /\ 4*n*K1 XA+((S t1+Q1 (g t1) XA)-(S 0+Q1 (g 0) XA))+((S T-Q1 (g T) XB)-(S t3-Q1 (g t3) XB))<=S T-S 0.
Proof. intros n0 d0 H. pose proof (miT _ _ _ _ _ _ _ _ _ H) as T0. pose proof (proj2 (Us0 XA RA)) as [h0 _]. assert (sn: 0<sqrt n) by now apply sqrt_lt_R0.
 (* chacune des deux coupes est franchie *)
 assert (Fr: forall k, (k<3)%nat -> dt k ref Y<0 -> exists t, 0<=t<=T /\ coupe XA XB ep k (g t)).
 { intros k Hk Yk. assert (C: forall t, 0<=t<=T -> continuous (fun t => -dt k ref (g t)) t). { intros t Ht. apply (continuous_opp (V:=R_NormedModule)). unfold dt,l1,l2. apply ctp; apply ctm; try apply continuous_const; apply (c14 _ _ _ dl g A B T S H t _ Ht); left; lia. }
   assert (T0': 0<=T) by lra. destruct (tvi (fun t => -dt k ref (g t)) 0 T 0 T0' C) as [t [Ht Et]].
   - rewrite (dt_ex k ref _ _ Hk (miX _ _ _ _ _ _ _ _ _ H)),(dt_ex k ref _ _ Hk (miY _ _ _ _ _ _ _ _ _ H)),!dt_echS by auto. assert (0<sqrt n*dt k ref XA) by (apply Rmult_lt_0_compat; auto). assert (0<sqrt n*(-dt k ref Y)) by (apply Rmult_lt_0_compat; lra). lra.
   - exists t. split; auto. apply (dt_coupe XA XB ep ref Rf Ef); auto. exact (proj1 (proj1 (miR _ _ _ _ _ _ _ _ _ H t Ht))). lra. }
 destruct (Fr e He Ye) as [te [Hte Ce]]. destruct (Fr f Hf Yf) as [tf [Htf Cf]].
 assert (E0: Q1 (g 0) XA = 2*n*K1 XA). { rewrite (Q1_x4 (g 0) (echS n XA) XA (ext10_4 _ _ (proj1 (miX _ _ _ _ _ _ _ _ _ H)))). rewrite K1_e,Q1_e. cbn [echS]. field. }
 assert (E1: Q1 (g T) XB = 2*n*K1 XA). { rewrite (Q1_x4 (g T) (echS n Y) XB (ext10_4 _ _ (proj1 (miY _ _ _ _ _ _ _ _ _ H)))). rewrite <- EK,K1_e,Q1_e. cbn [echS]. rewrite !EY by lia. field. }
 assert (Dv: forall q V, Q1 q (fun i => -XA i-V i) = -Q1 q XA-Q1 q V) by (intros; rewrite !Q1_e; field). assert (Dw: forall q V V', Q1 q (fun i => V i-V' i) = Q1 q V-Q1 q V') by (intros; rewrite !Q1_e; field).
 assert (Fin: forall a b ta tb, (a<3)%nat -> (b<3)%nat -> a<>b -> cro a b XA XB<=18*K1 XA -> 0<=ta<=tb -> tb<=T -> coupe XA XB ep a (g ta) -> coupe XA XB ep b (g tb) ->
  exists t1 t3, 0<=t1<=t3 /\ t3<=T /\ Ev XA XB ep (g t1) /\ Ev XA XB ep (g t3) /\ 4*n*K1 XA+((S t1+Q1 (g t1) XA)-(S 0+Q1 (g 0) XA))+((S T-Q1 (g T) XB)-(S t3-Q1 (g t3) XB))<=S T-S 0).
 { intros a b ta tb Ha Hb Nab P Hta Htb Ca Cb. destruct (cal2 XA XB ep ltac:(lra) a b Ha Hb Nab P) as [V [k1 [j1 j2]]]. exists ta,tb. split; auto. split; auto. split. right; exists a; auto. split. right; exists b; auto.
   pose proof (j1 _ Ca) as q1. pose proof (j2 _ Cb) as q2. rewrite Dv in q1. rewrite Dw in q2. pose proof (calV (K1 XA) _ _ dl g A B T S d0 H V ta tb k1 Hta Htb) as w. lra. }
 destruct (Rle_dec te tf) as [L|L]. apply (Fin e f te tf); auto; lra. apply (Fin f e tf te); auto; lra. Qed.
End V.
