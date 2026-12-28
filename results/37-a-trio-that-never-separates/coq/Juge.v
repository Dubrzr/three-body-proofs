(* Le meme calcul avec des tables, pour qu'il soit rapide, et le test qui donne toutes les hypotheses. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool. From Bignums Require Import BigN BigZ. From Coquelicot Require Import Coquelicot.
Require Import Num Gen1 Gen2 Gen3 Gen4 Pas2 Boule2 Mat2 Chaine2 Nomb2 Norm NormB NormP Forme. Import ListNotations. Open Scope R_scope.
Definition co_ := (ob*ob)%type. Definition nn : co_ := (None,None).
Definition tab2 (f:nat->nat->co_) : nat->nat->co_ := let l := map (fun i => map (f i) [0;1;2;3]%nat) [0;1;2;3]%nat in fun i j => nth j (nth i l []) nn.
Definition tab1 (f:nat->co_) : nat->co_ := let l := map f [0;1;2;3]%nat in fun i => nth i l nn.
Definition tabw (f:list nat->co_) : list nat->co_ := let l := map (fun a => map (fun b => f [a;b]) [0;1;2;3]%nat) [0;1;2;3]%nat in fun w => match w with [a;b] => nth b (nth a l []) nn | _ => nn end.
Definition tabf (f:nat->list nat->co_) : nat->list nat->co_ := let a := tabw (f 0%nat) in let b := tabw (f 1%nat) in let c := tabw (f 2%nat) in let d := tabw (f 3%nat) in fun i => match i with 0 => a | 1 => b | 2 => c | 3 => d | _ => fun _ => nn end%nat.
Lemma rnn z : rc z nn. Proof. split; exact I. Qed.
Lemma r_tab2 f g : (forall i j, rc (f i j) (g i j)) -> forall i j, rc (f i j) (tab2 g i j).
Proof. intros H i j. unfold tab2. cbv zeta. destruct i as [|[|[|[|i]]]]; destruct j as [|[|[|[|j]]]]; cbn [map nth]; try apply H; try (destruct i); try (destruct j); apply rnn. Qed.
Lemma r_tab1 f g : (forall i, rc (f i) (g i)) -> forall i, rc (f i) (tab1 g i). Proof. intros H i. unfold tab1. cbv zeta. destruct i as [|[|[|[|i]]]]; cbn [map nth]; try apply H; try (destruct i); apply rnn. Qed.
Lemma r_tabw f g : (forall w, rc (f w) (g w)) -> forall w, rc (f w) (tabw g w).
Proof. intros H w. unfold tabw. cbv zeta. destruct w as [|a [|b [|c w]]]; try apply rnn. destruct a as [|[|[|[|a]]]]; destruct b as [|[|[|[|b]]]]; cbn [map nth]; try apply H; try (destruct a); try (destruct b); apply rnn. Qed.
Lemma r_tabf f g : (forall i w, rc (f i w) (g i w)) -> forall i w, rc (f i w) (tabf g i w).
Proof. intros H i w. unfold tabf. cbv zeta. destruct i as [|[|[|[|i]]]]; try (apply r_tabw; apply H). apply rnn. Qed.
Section J.
Variable V : nat->nat->nat->ob.
Notation cmO := (cm adO suO muO). Notation cjO := (cj suO fzO). Notation S4O := (S4 adO).
Definition Mt := tab2 (Oo M_ V). Definition Ot := tab2 (Oo O_ V). Definition ut := tab1 (Oo u_ V).
Section T.
Variables (M O:nat->nat->co_)(u:nat->co_).
Definition h0t (j:nat) (w:list nat) := S4O (fun i => cmO (O j i) (gsub adO suO muO M (fun w => cr fzO (q2 suO fzO V i w)) w)).
Definition d0t (j:nat) (w:list nat) := S4O (fun i => cmO (O j i) (gsub adO suO muO M (fun w => cr fzO (q3 adO suO muO ivO fzO V i w)) w)).
Definition vvt (j:nat) (w:list nat) := cmO (cjO (u j)) (uw adO suO muO fzO u w).
Definition ggt (c:co_) (j:nat) (w:list nat) : ob := muO (snd (cmO (cjO (u j)) c)) (ivO (snd (vvt j w))).
Definition fft (c:co_) (j:nat) (w:list nat) : ob := suO (muO (fst (vvt j w)) (ggt c j w)) (fst (cmO (cjO (u j)) c)).
Variable h : nat->list nat->co_.  (* table de h0, pour i<2 *)
Definition hh_ (i:nat) (w:list nat) : co_ := match i with 0 | 1 => h i w | S (S i) => cjO (h i (map sw w)) end%nat.
Definition Ft (i:nat) (w:list nat) : co_ := match i with 0 | 1 => cr fzO (fft (h i w) i w) | S (S i) => cr fzO (fft (h i (map sw w)) i (map sw w)) end%nat.
Definition Gt (j:nat) (w:list nat) : co_ := cr fzO (ggt (h j w) j w).
Variables (F K G:nat->list nat->co_).
Definition Kt (i:nat) (w:list nat) : co_ := ca adO (cmO (u i) (F i w)) (hh_ i w).
Definition d1t (j:nat) (w:list nat) := cu suO (ca adO (d0t j w) (x2 adO suO muO fzO (h j) (h j) F w)) (x2 adO suO muO fzO (fun w => cmO (G j w) (u (nth 0 w 0%nat))) (fun w => cmO (G j w) (u (nth 1 w 0%nat))) K w).
Definition imt (j:nat) (w:list nat) : ob := snd (cmO (cjO (u j)) (d1t j w)).
Definition bt (j k:nat) : ob := (if Nat.eqb j k then adO (adO (imt j [j;j;2+j]) (imt j [j;2+j;j])) (imt j [2+j;j;j])
 else adO (adO (adO (imt j [j;k;2+k]) (imt j [j;2+k;k])) (adO (imt j [k;j;2+k]) (imt j [2+k;j;k]))) (adO (imt j [k;2+k;j]) (imt j [2+k;k;j])))%nat.
End T.
Definition isS (o:ob) : bool := match o with Some _ => true | None => false end. Definition nzO (o:ob) : bool := isS (ivO o). Definition poO (o:ob) : bool := match o with Some b => posb b | None => false end.
Fixpoint mots (k:nat) : list (list nat) := match k with O => [[]] | S k => flat_map (fun i => map (cons i) (mots k)) [0;1;2;3]%nat end.
Definition nrt (u:nat->co_) (k:nat) : bool := forallb (fun j => forallb (fun w => reso j w || nzO (snd (vvt u j w))) (mots k)) [0;1]%nat.
Definition Gm := Oo UU_ V.
Definition juge : bool := let M := Mt in let O := Ot in let u := ut in let h := tabf (h0t M O) in let F := tabf (Ft u h) in let G := tabf (Gt u h) in let K := tabf (Kt u h F) in
 let b := bt M O u h F K G in let U := Gm in
 nzO (det suO muO (bA (V 1%nat))) && nzO (det suO muO (bD (V 1%nat))) && nzO (det suO muO (mm adO muO (bA (V 1%nat)) U)) && nzO (det suO muO (mm adO muO (bC (V 1%nat)) U)) &&
 poO (Oo l1 V) && poO (Oo l2 V) && poO (dsc adO suO muO fzO (g_ ob adO suO muO ivO fzO V)) && nrt u 2 && nrt u 3 && nrt u 4 && nzO (suO (muO (b 0 0) (b 1 1)) (muO (b 0 1) (b 1 0)))%nat.
Definition montre := let M := Mt in let O := Ot in let u := ut in let h := tabf (h0t M O) in let F := tabf (Ft u h) in let G := tabf (Gt u h) in let K := tabf (Kt u h F) in
 let b := bt M O u h F K G in ([Oo l1 V;Oo l2 V;fst (u 0);snd (u 0);fst (u 1);snd (u 1)],[b 0 0;b 0 1;b 1 0;b 1 1])%nat.
End J.
