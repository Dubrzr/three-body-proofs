(* Les nombres dont dependent l'existence et la stabilite : formules, boules, controles. *)
From Coq Require Import Reals ZArith Lra Lia List Bool. From Bignums Require Import BigZ. From Coquelicot Require Import Coquelicot.
Require Import Num Gen1 Gen2 Gen3 Gen4 Pas2 Boule2 Etats2 Dep2 Inv2. Import ListNotations. Open Scope R_scope.
Inductive fo_ := Va (n:nat) | Pl (a b:fo_) | Mo (a b:fo_) | Fo (a b:fo_) | Fc (c:Z) (a:fo_).
Definition fcR (c:Z) (x:R) := IZR c*x.
Fixpoint eR (e:nat->R) x := match x with Va n => e n | Pl a b => eR e a+eR e b | Mo a b => eR e a-eR e b | Fo a b => eR e a*eR e b | Fc c a => fcR c (eR e a) end.
Fixpoint eB (e:nat->bo) x := match x with Va n => e n | Pl a b => plus Sc (eB e a) (eB e b) | Mo a b => moins Sc (eB e a) (eB e b) | Fo a b => mul P Sc (eB e a) (eB e b) | Fc c a => fab Sc c (eB e a) end.
Lemma b_fab c x b : inb x b -> inb (IZR c*x) (fab Sc c b). Proof. apply i_fa; [exact HS|exact HP]. Qed.
Fixpoint borne (n:nat) x := match x with Va k => Nat.ltb k n | Pl a b => borne n a && borne n b | Mo a b => borne n a && borne n b | Fo a b => borne n a && borne n b | Fc _ a => borne n a end.
Lemma eB_ok e E n x : (forall k, (k<n)%nat -> inb (e k) (E k)) -> borne n x = true -> inb (eR e x) (eB E x).
Proof. intro H. induction x; cbn [borne eR eB]; rewrite ?andb_true_iff; intro K. - apply H. now apply Nat.ltb_lt. - apply b_plus; tauto. - apply b_moins; tauto. - apply b_mul; tauto. - apply b_fab; tauto. Qed.
Section Formules.
Variables (A:Type)(pl mo fo:A->A->A)(fa:Z->A->A)(e:nat->A).
(* variables : 0..10 etat au depart, 11..21 etat a l'autre arret, 22.. la matrice D du passage, ligne par ligne *)
Definition cu g := fo g (fo g g).
Definition fX o := pl (e (0+o)%nat) (e (2+o)%nat). Definition fY o := pl (e (1+o)%nat) (e (3+o)%nat).
(* gradient du potentiel au depart : energie *)
Definition vv0 := pl (fa 10%Z (fo (cu (e 8%nat)) (e 0%nat))) (fa 15%Z (fo (cu (e 10%nat)) (fX 0))). Definition vv1 := pl (fa 10%Z (fo (cu (e 8%nat)) (e 1%nat))) (fa 15%Z (fo (cu (e 10%nat)) (fY 0))).
Definition vv2 := pl (fa 8%Z (fo (cu (e 9%nat)) (e 2%nat))) (fa 15%Z (fo (cu (e 10%nat)) (fX 0))). Definition vv3 := pl (fa 8%Z (fo (cu (e 9%nat)) (e 3%nat))) (fa 15%Z (fo (cu (e 10%nat)) (fY 0))).
(* moment cinetique *)
Definition l0 o := fa (-1)%Z (pl (fa 10%Z (e (1+o)%nat)) (fa 15%Z (fY o))). Definition l1 o := pl (fa 10%Z (e (0+o)%nat)) (fa 15%Z (fX o)).
Definition l2 o := fa (-1)%Z (pl (fa 8%Z (e (3+o)%nat)) (fa 15%Z (fY o))). Definition l3 o := pl (fa 8%Z (e (2+o)%nat)) (fa 15%Z (fX o)).
(* acceleration *)
Definition fA a3 a2 a1 := mo (fa 12%Z (mo a2 a1)) (fa 23%Z a3). Definition fB a3 a2 a1 := mo (fa 15%Z (mo a3 a1)) (fa 20%Z a2).
Definition ga3 o k := fo (e (k+o)%nat) (cu (e (8+o)%nat)). Definition ga2 o k := fo (e (k+o)%nat) (cu (e (9+o)%nat)).
Definition ac0 o := fA (ga3 o 0) (ga2 o 2) (fo (fX o) (cu (e (10+o)%nat))). Definition ac1 o := fA (ga3 o 1) (ga2 o 3) (fo (fY o) (cu (e (10+o)%nat))).
Definition ac2 o := fB (ga3 o 0) (ga2 o 2) (fo (fX o) (cu (e (10+o)%nat))). Definition ac3 o := fB (ga3 o 1) (ga2 o 3) (fo (fY o) (cu (e (10+o)%nat))).
Definition De i j := e (22+8*i+j)%nat.
Definition col0 i (c:nat) := match c with O => mo (fo (De i 0) vv2) (fo (De i 2) vv0) | _ => mo (fo (De i 1) vv2) (fo (De i 2) vv1) end.
Definition col1 i (c:nat) := match c with O => mo (fo (De i 6) (l0 0)) (fo (De i 4) (l2 0)) | _ => mo (fo (De i 7) (l0 0)) (fo (De i 4) (l3 0)) end.
Definition jt0 := fa (-1)%Z (e 12%nat).
Definition pj (r:nat) (h:nat->A) := match r with O => mo (fo (h 0%nat) (e 11%nat)) (fo (h 1%nat) jt0) | _ => mo (fo (h 0%nat) (e 13%nat)) (fo (h 3%nat) jt0) end.
Definition pa (r:nat) (h:nat->A) := match r with O => mo (fo (h 4%nat) (ac2 11)) (fo (h 6%nat) (ac0 11)) | _ => mo (fo (h 5%nat) (ac3 11)) (fo (h 7%nat) (ac1 11)) end.
Definition nA r c := pj r (fun i => col0 i c). Definition nB r c := pj r (fun i => col1 i c). Definition nC r c := pa r (fun i => col0 i c). Definition nD r c := pa r (fun i => col1 i c).
Definition pd (M:nat->nat->A) := mo (fo (M 0 0)%nat (M 1 1)%nat) (fo (M 0 1)%nat (M 1 0)%nat).
Definition ps r c := pl (fo (mo (fo (nB r 0%nat) (nD 1 1)%nat) (fo (nB r 1%nat) (nD 1 0)%nat)) (nC 0%nat c)) (fo (mo (fo (nB r 1%nat) (nD 0 0)%nat) (fo (nB r 0%nat) (nD 0 1)%nat)) (nC 1%nat c)).
Definition kk0 := fo (pd nD) (pd nA). Definition kk2 := fo (pd nB) (pd nC).
Definition kk1 := mo (mo (pl (fo (nA 0 0)%nat (ps 1 1)) (fo (nA 1 1)%nat (ps 0 0))) (fo (nA 0 1)%nat (ps 1 0))) (fo (nA 1 0)%nat (ps 0 1)).
Definition pol (n d:Z) := fo kk2 (pl (pl (fa (n*n)%Z kk2) (fa (n*d)%Z kk1)) (fa (d*d)%Z kk0)).
End Formules.
(* les signes a controler *)
Definition neg_ (x:fo_) := Fc (-1)%Z x.
Definition sgnes : list fo_ :=
 [ neg_ (l3 fo_ Pl Fc Va 11); neg_ (Va 2); neg_ (Va 1); neg_ (vv2 fo_ Pl Fo Fc Va); ac1 fo_ Pl Mo Fo Fc Va 0; l0 fo_ Pl Fc Va 0; ac0 fo_ Pl Mo Fo Fc Va 11; neg_ (Va 13);
   Fo (pd fo_ Mo Fo (nD fo_ Pl Mo Fo Fc Va)) (pd fo_ Mo Fo (nD fo_ Pl Mo Fo Fc Va)); Fo (kk0 fo_ Pl Mo Fo Fc Va) (kk2 fo_ Pl Mo Fo Fc Va); neg_ (Fo (kk1 fo_ Pl Mo Fo Fc Va) (kk2 fo_ Pl Mo Fo Fc Va));
   pol fo_ Pl Mo Fo Fc Va 2673 17327; neg_ (pol fo_ Pl Mo Fo Fc Va 2674 17326); neg_ (pol fo_ Pl Mo Fo Fc Va 14010 5990); pol fo_ Pl Mo Fo Fc Va 14011 5989 ].
Definition rD (s:etat2) := (4*mulu (ce s) (cn s)+mulu (cn s) (cz s))%bigZ.
Definition envB (X0 XT:list bo) (s:etat2) (n:nat) : bo := if Nat.ltb n 11 then nb n X0 else if Nat.ltb n 22 then nb (n-11) XT else mk Sc (nz ((n-22) mod 8) (nl ((n-22)/8) (cB s))) (rD s).
Definition posB (b:bo) := BigZ.ltb 0 (bm b-be b)%bigZ.
Definition stable (s0 sF:etat2) := match complet (boite s0), complet (boite sF) with Some X0, Some XT => BigZ.leb (cz sF) Un && Nat.eqb (length (boite s0)) 8 && Nat.eqb (length (boite sF)) 8 && forallb (borne 86) sgnes && forallb (fun x => posB (eB (envB X0 XT sF) x)) sgnes | _,_ => false end.
Definition E8 (s:etat2) := map (fun i => nl i I8) [3;4;5;6;7]%nat++map (fun i => nl i (cB s)) [4;5;6]%nat.
Definition maxabs l := fold_left (fun m x => BigZ.max m (BigZ.abs x)) l 0%bigZ.
Definition existe_ (s0 sF:etat2) (J:list (list BigZ.t)) := let E := E8 sF in let nJ := norme (exm J) in
 forme J && forme E && eqm (cC s0) I8 && BigZ.leb (cz sF) Un && BigZ.eqb (cX s0) 0 &&
 BigZ.leb (8*norme (moinsI (mm (exm J) (tr b0 8 (exm E))))) Un && BigZ.leb (8*norme (moinsI (mm (exm E) (tr b0 8 (exm J))))) Un && BigZ.leb (8*mulu nJ (rD sF)) Un &&
 BigZ.leb (2*mulu nJ (maxabs (map (fun i => nz i (cc sF)) [4;5;6]%nat)+2*mulu (cn sF) (cX sF))) (cY s0).
