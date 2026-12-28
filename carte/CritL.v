(* Le critere d'evasion de l'etoile k, calcule sur toute une case, et ce qu'il veut dire dans les variables symetriques. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool. From Bignums Require Import BigN BigZ. From Coquelicot Require Import Coquelicot.
Require Import Num Gen1 Gen2 Gen3 Gen4 Gen5 Prog Champ Poly Poly2 Pas Flot Ech Red Zeros Compte Val Point2 Repere Pasok Pasok2 Pasok3 Coupe Depart Lien1. Require Ham. Import ListNotations. Open Scope R_scope.
(* petit programme sans boucle : chaque ligne ajoute une valeur a la liste *)
Inductive opc := OA (i j:nat) | OS (i j:nat) | OM (i j:nat) | OK (z:BigZ.t).
Definition opR (st:list R) (o:opc) : R := match o with OA i j => nth i st 0+nth j st 0 | OS i j => nth i st 0-nth j st 0 | OM i j => nth i st 0*nth j st 0 | OK z => iz z/u1 end.
Fixpoint evR (l:list opc) (st:list R) := match l with [] => st | o::l => evR l (st++[opR st o]) end.
Definition opT {n} (D:nat) (st:list (tm n)) (o:opc) : tm n := match o with OA i j => tad (nth i st Poly.t0) (nth j st Poly.t0) | OS i j => tsu (nth i st Poly.t0) (nth j st Poly.t0) | OM i j => tdot D [nth i st Poly.t0] [nth j st Poly.t0] | OK z => cst z end.
Fixpoint evT {n} (D:nat) (l:list opc) (st:list (tm n)) := match l with [] => st | o::l => evT D l (st++[opT D st o]) end.
Section Uv.
Context {n:nat}. Variable X:nat->R. Hypothesis HX : forall i, Rabs (X i)<=1.
Notation dans := (Poly2.dans (n:=n) X).
Lemma opT_ok D sr st o : (forall i, dans (nth i sr 0) (nth i st Poly.t0)) -> dans (opR sr o) (opT D st o).
Proof. intro H. destruct o; cbn [opR opT]. apply (d_ad X); auto. apply (d_su X); auto. apply (d_1 X HX); auto. apply (d_cst X). Qed.
Lemma evT_ok D l : forall sr st, length sr = length st -> (forall i, dans (nth i sr 0) (nth i st Poly.t0)) -> length (evR l sr) = length (evT D l st) /\ forall i, dans (nth i (evR l sr) 0) (nth i (evT D l st) Poly.t0).
Proof. induction l as [|o l IH]; intros sr st L H; cbn [evR evT]. auto. apply IH. rewrite !app_length,L. reflexivity. intro i. destruct (Nat.lt_trichotomy i (length sr)) as [Hi|[Hi|Hi]].
 - rewrite !app_nth1 by lia. apply H. - rewrite !app_nth2 by lia. replace (i-length sr)%nat with 0%nat by lia. replace (i-length st)%nat with 0%nat by lia. cbn [nth]. now apply opT_ok. - rewrite !nth_overflow by (rewrite app_length; cbn [length]; lia). apply (d_00 X). Qed.
End Uv.
Definition cs96 : BigZ.t := BigZ.shiftl 96 P.
Definition prog0 : list opc := [OM 0 0;OM 2 2;OM 6 10;OM 6 7;OM 4 4;OM 12 13;OA 11 14;OA 9 14;OA 9 11;OA 9 15;OM 4 3;OM 2 5;OS 19 20;OM 0 5;OM 4 1;OM 6 23;OS 22 24;OM 2 1;OM 6 26;OM 0 3;OS 27 28;OM 15 21;OM 16 25;OM 17 29;OM 18 15;OM 33 1;OM 2 32;OA 34 35;OM 7 4;OM 37 31;OS 36 38;OM 0 39;OM 18 16;OM 41 3;OM 12 4;OM 43 30;OA 42 44;OM 0 32;OS 45 46;OM 2 47;OM 18 17;OM 49 5;OM 0 31;OA 50 51;OM 6 2;OM 53 30;OS 52 54;OM 37 55]%nat.
Definition prog1_1 : list opc := [OA 56 40;OM 16 57;OA 40 48;OM 17 59;OA 58 60;OA 61 61;OA 48 56;OM 15 63;OS 62 64;OM 16 16;OM 17 17;OA 66 67;OA 68 68;OM 15 15;OS 69 70;OM 15 8;OS 6 72]%nat.
Definition prog2_1 (z0:BigZ.t) : list opc := [OK z0;OK (cs96);OM 8 8;OM 76 71;OM 6 6;OS 77 78;OM 65 65;OM 6 80;OM 81 79;OM 74 82;OM 74 74;OA 71 84;OM 71 85;OM 15 16;OM 87 17;OM 88 88;OM 86 89;OM 76 90;OM 75 91;OS 83 92]%nat.
Definition prog1_2 : list opc := [OA 40 48;OM 17 57;OA 48 56;OM 15 59;OA 58 60;OA 61 61;OA 56 40;OM 16 63;OS 62 64;OM 17 17;OM 15 15;OA 66 67;OA 68 68;OM 16 16;OS 69 70;OM 16 8;OS 6 72]%nat.
Definition prog2_2 (z0:BigZ.t) : list opc := [OK z0;OK (cs96);OM 8 8;OM 76 71;OM 6 6;OS 77 78;OM 65 65;OM 6 80;OM 81 79;OM 74 82;OM 74 74;OA 71 84;OM 71 85;OM 15 16;OM 87 17;OM 88 88;OM 86 89;OM 76 90;OM 75 91;OS 83 92]%nat.
Definition prog1_3 : list opc := [OA 48 56;OM 15 57;OA 56 40;OM 16 59;OA 58 60;OA 61 61;OA 40 48;OM 17 63;OS 62 64;OM 15 15;OM 16 16;OA 66 67;OA 68 68;OM 17 17;OS 69 70;OM 17 8;OS 6 72]%nat.
Definition prog2_3 (z0:BigZ.t) : list opc := [OK z0;OK (cs96);OM 8 8;OM 76 71;OM 6 6;OS 77 78;OM 65 65;OM 6 80;OM 81 79;OM 74 82;OM 74 74;OA 71 84;OM 71 85;OM 15 16;OM 87 17;OM 88 88;OM 86 89;OM 76 90;OM 75 91;OS 83 92]%nat.
Definition prog1 (k:nat) := match k with 1%nat => prog1_1 | 2%nat => prog1_2 | _ => prog1_3 end.
Definition prog2 (k:nat) := match k with 1%nat => prog2_1 | 2%nat => prog2_2 | _ => prog2_3 end.
Section Nv. Context {n:nat}. Local Open Scope bigZ_scope.
Definition posi (t:tm n) : bool := match signe (bol t) with Some true => true | _ => false end.
Definition evade (k D:nat) (s:etat n) : bool :=
 let st := evT D (prog0++prog1 k)%list (boite 20 s++pa s)%list in
 let z0 := BigZ.sqrt (BigZ.shiftl (c0 (nth 71 st Poly.t0)) P) in
 let st := evT D (prog2 k z0) st in
 BigZ.ltb 0 z0 && posi (nth 65 st Poly.t0) && posi (nth 73 st Poly.t0) && posi (nth 93 st Poly.t0).
End Nv.
(* ce que calculent ces programmes, en clair *)
Section Clair.
Variables a1 b1 a2 b2 a3 b3 E w Pi : R.
Definition fA1 := a1*a1. Definition fA2 := E*(a2*a2). Definition fEw := E*w. Definition fA3 := fEw*(a3*a3).
Definition fr1 := fA2+fA3. Definition fr2 := fA1+fA3. Definition fr3 := fA1+fA2. Definition fs := fA1+fr1.
Definition fm1 := a3*b2-a2*b3. Definition fm2 := a1*b3-E*(a3*b1). Definition fm3 := E*(a2*b1)-a1*b2.
Definition fh1 := fr1*fm1. Definition fh2 := fr2*fm2. Definition fh3 := fr3*fm3.
Definition fq1 := a1*(((fs*fr1)*b1+a2*fh3)-(w*a3)*fh2).
Definition fq2 := a2*(((fs*fr2)*b2+(fEw*a3)*fh1)-a1*fh3).
Definition fq3 := (w*a3)*(((fs*fr3)*b3+a1*fh2)-(E*a2)*fh1).
End Clair.
Definition fp (ri rl rk qi ql qk:R) := ((ri*(ql+qk)+rl*(qk+qi))+(ri*(ql+qk)+rl*(qk+qi)))-rk*(qi+ql).
Definition fx4 (ri rl rk:R) := ((ri*ri+rl*rl)+(ri*ri+rl*rl))-rk*rk.
Definition fW (r1 r2 r3 E Pi p x4 z c:R) := z*((E*(p*p))*((Pi*Pi)*x4-E*E))-c*((Pi*Pi)*((x4*(x4+z*z))*(((r1*r2)*r3)*((r1*r2)*r3)))).
Definition f9 (f:R->R->R->R->R->R->R->R->R) (y:vec) := f (y 0%nat) (y 1%nat) (y 2%nat) (y 3%nat) (y 4%nat) (y 5%nat) (y 6%nat) (y 7%nat).
Definition gr1 (y:vec) := fr1 (y 2%nat) (y 4%nat) (y 6%nat) (y 7%nat). Definition gr2 (y:vec) := fr2 (y 0%nat) (y 4%nat) (y 6%nat) (y 7%nat). Definition gr3 (y:vec) := fr3 (y 0%nat) (y 2%nat) (y 6%nat).
Definition gq1 := f9 fq1. Definition gq2 := f9 fq2. Definition gq3 := f9 fq3.
Definition gp (k:nat) (y:vec) := match k with 1%nat => fp (gr2 y) (gr3 y) (gr1 y) (gq2 y) (gq3 y) (gq1 y) | 2%nat => fp (gr3 y) (gr1 y) (gr2 y) (gq3 y) (gq1 y) (gq2 y) | _ => fp (gr1 y) (gr2 y) (gr3 y) (gq1 y) (gq2 y) (gq3 y) end.
Definition gx4 (k:nat) (y:vec) := match k with 1%nat => fx4 (gr2 y) (gr3 y) (gr1 y) | 2%nat => fx4 (gr3 y) (gr1 y) (gr2 y) | _ => fx4 (gr1 y) (gr2 y) (gr3 y) end.
Definition grk (k:nat) (y:vec) := match k with 1%nat => gr1 y | 2%nat => gr2 y | _ => gr3 y end.
Definition l9 (y:vec) := [y 0%nat;y 1%nat;y 2%nat;y 3%nat;y 4%nat;y 5%nat;y 6%nat;y 7%nat;y 8%nat].
Lemma evR_app l1 : forall l2 st, evR (l1++l2) st = evR l2 (evR l1 st). Proof. induction l1; intros; cbn [app evR]; auto. Qed.
Lemma sem k y z : (k = 1 \/ k = 2 \/ k = 3)%nat -> let st := evR (prog2 k z) (evR (prog0++prog1 k) (l9 y)) in
 nth 65 st 0 = gp k y /\ nth 73 st 0 = y 6%nat-grk k y*y 8%nat /\ nth 93 st 0 = fW (gr1 y) (gr2 y) (gr3 y) (y 6%nat) (y 8%nat) (gp k y) (gx4 k y) (iz z/u1) (iz cs96/u1).
Proof. intros [->|[->| ->]]; cbv zeta; repeat split; reflexivity. Qed.
