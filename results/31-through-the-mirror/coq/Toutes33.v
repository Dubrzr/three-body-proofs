(* La plupart des paires : traduction de la condition « good_pair » de Mirror.v, et theoreme. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool Classical Ranalysis5. From Coquelicot Require Import Coquelicot.
Require Import Gen1 Gen2 Gen5 Local Flot FlotH Topo1 Vis Prog26 Outil26 Flot26 Fam26 Base30 Chaine30 Euler30 Flot30 Conv30 Etat30 Limite30 Rot30 Donnee30 Taille30 Triple30 Voisin30 Vol30 Bornes30 Exact Triangles Absolu Angle Final30 Spin31 Coupe31 Signe31 Choc31 Generic31 Strict31 Final31 AnyPair Echange33 Paires33 Strict33 Mots33 Trois33 Classes33 Ouvert33 Mirror Miroir33. Open Scope R_scope.
Definition dt2 (a b c d:R) := a*d-b*c.
Notation T1D e x y := (T1_ e x+T1_ e y). Notation T2D e x y := (T2_ e x+T2_ e y).
Definition m3w (e f g:nat) (w1 w2:R) (x y:nat->R) := nrj (-T1_ e x) (-T2_ e x) w1 w2<18*K1 x /\ nrj (T1_ g y) (T2_ g y) w1 w2<18*K1 x /\
 0<dt2 (T1D e x y) (T2D e x y) (-T1_ f x-w1) (-T2_ f x-w2)*dt2 (T1D e x y) (T2D e x y) (-T1D f x y) (-T2D f x y) /\
 0<dt2 (T1D g x y) (T2D g x y) (w1-T1_ f y) (w2-T2_ f y)*dt2 (T1D g x y) (T2D g x y) (-T1D f x y) (-T2D f x y) /\
 (e = g \/ 0<dt2 (T1D f x y) (T2D f x y) (T1_ e x-w1-T1_ g y) (T2_ e x-w2-T2_ g y)*dt2 (T1D f x y) (T2D f x y) (-T1D g x y) (-T2D g x y)).
Definition m3s e f g x y := exists w1 w2, m3w e f g w1 w2 x y.
(* ces conditions sont ouvertes *)
Lemma cn_nrjx e w1 w2 x y : cn (fun x _ => nrj (-T1_ e x) (-T2_ e x) w1 w2) x y.
Proof. unfold nrj. pose proof (cn_o _ _ _ (cn_T1x e x y)) as a. pose proof (cn_o _ _ _ (cn_T2x e x y)) as b. pose proof (cn_c w1 x y) as c. pose proof (cn_c w2 x y) as d.
 apply (cn_p (fun x _ => (-T1_ e x)^2+(-T2_ e x)^2+(w1^2+w2^2)) (fun x _ => (-T1_ e x+w1)^2+(-T2_ e x+w2)^2)).
 - apply (cn_p (fun x _ => (-T1_ e x)^2+(-T2_ e x)^2) (fun _ _ => w1^2+w2^2)); [|apply cn_c]. apply (cn_p (fun x _ => (-T1_ e x)^2) (fun x _ => (-T2_ e x)^2)); [exact (cn_2 _ _ _ a)|exact (cn_2 _ _ _ b)].
 - apply (cn_p (fun x _ => (-T1_ e x+w1)^2) (fun x _ => (-T2_ e x+w2)^2)); [exact (cn_2 _ _ _ (cn_p _ _ _ _ a c))|exact (cn_2 _ _ _ (cn_p _ _ _ _ b d))]. Qed.
Lemma cn_nrjy e w1 w2 x y : cn (fun _ y => nrj (T1_ e y) (T2_ e y) w1 w2) x y.
Proof. unfold nrj. pose proof (cn_T1y e x y) as a. pose proof (cn_T2y e x y) as b. pose proof (cn_c w1 x y) as c. pose proof (cn_c w2 x y) as d.
 apply (cn_p (fun _ y => (T1_ e y)^2+(T2_ e y)^2+(w1^2+w2^2)) (fun _ y => (T1_ e y+w1)^2+(T2_ e y+w2)^2)).
 - apply (cn_p (fun _ y => (T1_ e y)^2+(T2_ e y)^2) (fun _ _ => w1^2+w2^2)); [|apply cn_c]. apply (cn_p (fun _ y => (T1_ e y)^2) (fun _ y => (T2_ e y)^2)); [exact (cn_2 _ _ _ a)|exact (cn_2 _ _ _ b)].
 - apply (cn_p (fun _ y => (T1_ e y+w1)^2) (fun _ y => (T2_ e y+w2)^2)); [exact (cn_2 _ _ _ (cn_p _ _ _ _ a c))|exact (cn_2 _ _ _ (cn_p _ _ _ _ b d))]. Qed.
Lemma cn_dt2 F1 F2 F3 F4 x y : cn F1 x y -> cn F2 x y -> cn F3 x y -> cn F4 x y -> cn (fun x y => dt2 (F1 x y) (F2 x y) (F3 x y) (F4 x y)) x y.
Proof. intros a b c d. unfold dt2. exact (cn_s _ _ _ _ (cn_m _ _ _ _ a d) (cn_m _ _ _ _ b c)). Qed.
Lemma cn_D1 e x y : cn (fun x y => T1D e x y) x y. Proof. exact (cn_p _ _ _ _ (cn_T1x e x y) (cn_T1y e x y)). Qed.
Lemma cn_D2 e x y : cn (fun x y => T2D e x y) x y. Proof. exact (cn_p _ _ _ _ (cn_T2x e x y) (cn_T2y e x y)). Qed.
Lemma cn_18K x y : cn (fun x _ => 18*K1 x) x y. Proof. exact (cn_m _ _ _ _ (cn_c 18 x y) (cn_K x y)). Qed.
Lemma ouv_m3w e f g w1 w2 x y : m3w e f g w1 w2 x y -> ouv (m3w e f g w1 w2) x y.
Proof. intros [A [B [C [D E]]]]. unfold m3w. apply ouv_et. exact (ouv_lt _ _ _ _ (cn_nrjx e w1 w2 x y) (cn_18K x y) A). apply ouv_et. exact (ouv_lt _ _ _ _ (cn_nrjy g w1 w2 x y) (cn_18K x y) B).
 pose proof (cn_D1 e x y) as e1. pose proof (cn_D2 e x y) as e2. pose proof (cn_D1 f x y) as f1. pose proof (cn_D2 f x y) as f2. pose proof (cn_D1 g x y) as g1. pose proof (cn_D2 g x y) as g2.
 apply ouv_et. { apply (ouv_lt (fun _ _ => 0) (fun x y => dt2 (T1D e x y) (T2D e x y) (-T1_ f x-w1) (-T2_ f x-w2)*dt2 (T1D e x y) (T2D e x y) (-T1D f x y) (-T2D f x y))); [apply cn_c| |exact C]. apply cn_m.
   - apply (cn_dt2 (fun x y => T1D e x y) (fun x y => T2D e x y) (fun x _ => -T1_ f x-w1) (fun x _ => -T2_ f x-w2)); auto. exact (cn_s _ _ _ _ (cn_o _ _ _ (cn_T1x f x y)) (cn_c w1 x y)). exact (cn_s _ _ _ _ (cn_o _ _ _ (cn_T2x f x y)) (cn_c w2 x y)).
   - apply (cn_dt2 (fun x y => T1D e x y) (fun x y => T2D e x y) (fun x y => -T1D f x y) (fun x y => -T2D f x y)); auto. exact (cn_o _ _ _ f1). exact (cn_o _ _ _ f2). }
 apply ouv_et. { apply (ouv_lt (fun _ _ => 0) (fun x y => dt2 (T1D g x y) (T2D g x y) (w1-T1_ f y) (w2-T2_ f y)*dt2 (T1D g x y) (T2D g x y) (-T1D f x y) (-T2D f x y))); [apply cn_c| |exact D]. apply cn_m.
   - apply (cn_dt2 (fun x y => T1D g x y) (fun x y => T2D g x y) (fun _ y => w1-T1_ f y) (fun _ y => w2-T2_ f y)); auto. exact (cn_s _ _ _ _ (cn_c w1 x y) (cn_T1y f x y)). exact (cn_s _ _ _ _ (cn_c w2 x y) (cn_T2y f x y)).
   - apply (cn_dt2 (fun x y => T1D g x y) (fun x y => T2D g x y) (fun x y => -T1D f x y) (fun x y => -T2D f x y)); auto. exact (cn_o _ _ _ f1). exact (cn_o _ _ _ f2). }
 destruct E as [E|E]. exists 1. split; [lra|]. intros; now left.
 apply (ouv_imp (fun x y => 0<dt2 (T1D f x y) (T2D f x y) (T1_ e x-w1-T1_ g y) (T2_ e x-w2-T2_ g y)*dt2 (T1D f x y) (T2D f x y) (-T1D g x y) (-T2D g x y))). intros; now right.
 apply (ouv_lt (fun _ _ => 0) (fun x y => dt2 (T1D f x y) (T2D f x y) (T1_ e x-w1-T1_ g y) (T2_ e x-w2-T2_ g y)*dt2 (T1D f x y) (T2D f x y) (-T1D g x y) (-T2D g x y))); [apply cn_c| |exact E]. apply cn_m.
 - apply (cn_dt2 (fun x y => T1D f x y) (fun x y => T2D f x y) (fun x y => T1_ e x-w1-T1_ g y) (fun x y => T2_ e x-w2-T2_ g y)); auto. exact (cn_s _ _ _ _ (cn_s _ _ _ _ (cn_T1x e x y) (cn_c w1 x y)) (cn_T1y g x y)). exact (cn_s _ _ _ _ (cn_s _ _ _ _ (cn_T2x e x y) (cn_c w2 x y)) (cn_T2y g x y)).
 - apply (cn_dt2 (fun x y => T1D f x y) (fun x y => T2D f x y) (fun x y => -T1D g x y) (fun x y => -T2D g x y)); auto. exact (cn_o _ _ _ g1). exact (cn_o _ _ _ g2). Qed.
Lemma ouv_m3s e f g x y : m3s e f g x y -> ouv (m3s e f g) x y.
Proof. intros [w1 [w2 P]]. apply (ouv_imp (m3w e f g w1 w2)). intros a b H. exists w1,w2. exact H. now apply ouv_m3w. Qed.
Lemma ouv_cro e f x y : cro e f x y<18*K1 x -> ouv (fun x y => cro e f x y<18*K1 x) x y.
Proof. intro H. apply (ouv_lt (fun x y => cro e f x y) (fun x _ => 18*K1 x)); auto; [|apply cn_18K]. intros eps e0. destruct (cro_cont e f x y (cro e f x y+eps) ltac:(lra)) as [d1 [d10 D1]].
 (* on borne aussi par en dessous, avec le meme argument de continuite *)
 unfold cro,nrj. pose proof (cn_o _ _ _ (cn_T1x e x y)) as a. pose proof (cn_o _ _ _ (cn_T2x e x y)) as b. pose proof (cn_T1y f x y) as c. pose proof (cn_T2y f x y) as d.
 assert (Q: cn (fun x y => (-T1_ e x)^2+(-T2_ e x)^2+((T1_ f y)^2+(T2_ f y)^2)+((-T1_ e x+T1_ f y)^2+(-T2_ e x+T2_ f y)^2)) x y).
 { apply (cn_p (fun x y => (-T1_ e x)^2+(-T2_ e x)^2+((T1_ f y)^2+(T2_ f y)^2)) (fun x y => (-T1_ e x+T1_ f y)^2+(-T2_ e x+T2_ f y)^2)).
   - apply (cn_p (fun x _ => (-T1_ e x)^2+(-T2_ e x)^2) (fun _ y => (T1_ f y)^2+(T2_ f y)^2)); [exact (cn_p _ _ _ _ (cn_2 _ _ _ a) (cn_2 _ _ _ b))|exact (cn_p _ _ _ _ (cn_2 _ _ _ c) (cn_2 _ _ _ d))].
   - exact (cn_p _ _ _ _ (cn_2 _ _ _ (cn_p _ _ _ _ a c)) (cn_2 _ _ _ (cn_p _ _ _ _ b d))). }
 exact (Q eps e0). Qed.
