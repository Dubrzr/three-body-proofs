(* Les variables de Levi-Civita : pres d'un choc de la paire (1,2), le mouvement devient regulier. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool Classical. From Coquelicot Require Import Coquelicot.
Require Import Gen1 Gen2 Gen5 Local Flot FlotH Topo1 Vis Prog26 Outil26 Flot26 Base30 Chaine30 Euler30 Flot30 Conv30 Etat30 Taille30 Limite30 Triple30 Voisin30 Vol30 Clock30 ProgLc. Import ListNotations. Open Scope R_scope.
Definition oL i := nth i oLc 0%nat.
Lemma okL : okpb 16 pLc = true /\ length oLc = 16%nat /\ forallb (fun o => Nat.ltb o (length pLc+16)) oLc = true /\ forallb puro pLc = true. Proof. repeat split; vm_compute; reflexivity. Qed.
Lemma OpL : okp 16 pLc. Proof. apply okpb_ok,okL. Qed.
Lemma OoL i : (i<16)%nat -> (oL i<length pLc+16)%nat. Proof. intro Hi. destruct okL as [_ [Lo [Oo _]]]. rewrite forallb_forall in Oo. apply Nat.ltb_lt,Oo,nth_In. lia. Qed.
Lemma PuL : forallb puro pLc = true. Proof. apply okL. Qed.
Notation chL := (ch pLc oL). Notation svL := (sv 16 pLc oL).
(* p = x0,x1 ; w = x2,x3 ; E = x4 ; Z = x5,x6 ; V = x7,x8 ; ka = x9 ; kb = x10 ; b1 = x11 ; b2 = x12 ; mu = x13 ; m3 = x14 ; M = x15 *)
Definition n2 (x:vec) := x 0%nat*x 0%nat+x 1%nat*x 1%nat.
Definition a1_ (x:vec) := x 0%nat*x 0%nat-x 1%nat*x 1%nat. Definition a2_ (x:vec) := 2*(x 0%nat*x 1%nat).
Definition bb1 (x:vec) := x 5%nat+x 11%nat*a1_ x. Definition bb2 (x:vec) := x 6%nat+x 11%nat*a2_ x.
Definition cc1 (x:vec) := x 12%nat*a1_ x-x 5%nat. Definition cc2 (x:vec) := x 12%nat*a2_ x-x 6%nat.
Definition ka3 (x:vec) := x 9%nat*x 9%nat*x 9%nat. Definition kb3 (x:vec) := x 10%nat*x 10%nat*x 10%nat.
Definition FF1 (x:vec) := -(x 14%nat*(kb3 x*cc1 x+ka3 x*bb1 x)). Definition FF2 (x:vec) := -(x 14%nat*(kb3 x*cc2 x+ka3 x*bb2 x)).
Definition HH1 (x:vec) := x 15%nat*(x 11%nat*(kb3 x*cc1 x)-x 12%nat*(ka3 x*bb1 x)). Definition HH2 (x:vec) := x 15%nat*(x 11%nat*(kb3 x*cc2 x)-x 12%nat*(ka3 x*bb2 x)).
Definition q1_ (x:vec) := x 0%nat*x 2%nat-x 1%nat*x 3%nat. Definition q2_ (x:vec) := x 0%nat*x 3%nat+x 1%nat*x 2%nat.
Definition dL (x:vec) : vec := fun i => match i with
 | 0%nat => 2*x 2%nat | 1%nat => 2*x 3%nat
 | 2%nat => x 4%nat*x 0%nat+n2 x*(x 0%nat*FF1 x+x 1%nat*FF2 x) | 3%nat => x 4%nat*x 1%nat+n2 x*(x 0%nat*FF2 x-x 1%nat*FF1 x)
 | 4%nat => 4*(q1_ x*FF1 x+q2_ x*FF2 x) | 5%nat => 2*(n2 x*x 7%nat) | 6%nat => 2*(n2 x*x 8%nat) | 7%nat => 2*(n2 x*HH1 x) | 8%nat => 2*(n2 x*HH2 x)
 | 9%nat => -(ka3 x*(bb1 x*(2*(n2 x*x 7%nat)+4*(x 11%nat*q1_ x))+bb2 x*(2*(n2 x*x 8%nat)+4*(x 11%nat*q2_ x))))
 | 10%nat => -(kb3 x*(cc1 x*(4*(x 12%nat*q1_ x)-2*(n2 x*x 7%nat))+cc2 x*(4*(x 12%nat*q2_ x)-2*(n2 x*x 8%nat)))) | _ => 0 end.
Lemma c16 (Q:nat->Prop) : Q 0%nat -> Q 1%nat -> Q 2%nat -> Q 3%nat -> Q 4%nat -> Q 5%nat -> Q 6%nat -> Q 7%nat -> Q 8%nat -> Q 9%nat -> Q 10%nat -> Q 11%nat -> Q 12%nat -> Q 13%nat -> Q 14%nat -> Q 15%nat -> forall i, (i<16)%nat -> Q i.
Proof. intros. do 16 (destruct i as [|i]; [assumption|]). lia. Qed.
Lemma chL_eq x i : (i<16)%nat -> chL x i = dL x i.
Proof. revert i. apply c16; (match goal with |- ?a = ?b => let y := eval cbv [ch champ evR ev opA cs pLc oL oLc nth facR length Nat.add Nat.sub] in a in change (y = b) end); cbn [dL]; unfold HH1,HH2,FF1,FF2,q1_,q2_,ka3,kb3,cc1,cc2,bb1,bb2,a1_,a2_,n2; ring. Qed.
