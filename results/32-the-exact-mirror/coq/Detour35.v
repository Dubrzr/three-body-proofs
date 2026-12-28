(* Le detour universel : une ligne brisee xi, la meme pour toutes les directions z d'un demi-plan, rend le cote u^2 z + xi(u^3) moins cher que le choc.  Calcul en nombres entiers, verifie par Coq. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool Classical. From Coquelicot Require Import Coquelicot.
Require Import Outil26 Gen5 Base30 Chaine30 Conc30. Open Scope R_scope.
Local Open Scope Z_scope.
Definition Dz := 1048576.
Definition seg_ (j:Z) : nat := if j <? 30 then 0%nat else if j <? 50 then 1%nat else if j <? 80 then 2%nat else 3%nat.
Definition sx (k:nat) := match k with 0%nat => 43200 | 1%nat => 15500 | 2%nat => 1300 | _ => -965 end.
Definition sy (k:nat) := match k with 0%nat => 3000 | 1%nat => 12200 | 2%nat => 6200 | _ => -480 end.
Definition cx (k:nat) := match k with 0%nat => 5046775 | 1%nat => 5981650 | 2%nat => 8200400 | _ => 9650000 end.
Definition cy (k:nat) := match k with 0%nat => -102200 | 1%nat => -412700 | 2%nat => 524800 | _ => 4800000 end.
Definition cei p q := -((-p)/q).
Definition blo s c j := (Z.min (s*j) (s*(j+1))*Dz)/2000000+Z.min ((c*4*Dz)/(10000*(j*j))) ((c*4*Dz)/(10000*((j+1)*(j+1)))).
Definition bhi s c j := cei (Z.max (s*j) (s*(j+1))*Dz) 2000000+Z.max (cei (c*4*Dz) (10000*(j*j))) (cei (c*4*Dz) (10000*((j+1)*(j+1)))).
Definition mini_ xl xh := if 0 <? xl then xl else if xh <? 0 then -xh else 0.
Fixpoint zsom (n:nat) (f:nat->Z) := match n with O => 0 | S n => zsom n f+f n end.
Definition ju (q:nat) := 10+Z.of_nat q.
(* les boites, calculees une fois pour toutes *)
Definition boite (q:nat) := let j := ju q in let k := seg_ j in (blo (sx k) (cx k) j,bhi (sx k) (cx k) j,blo (sy k) (cy k) j,bhi (sy k) (cy k) j).
Definition terme (i k:Z) (b:Z*Z*Z*Z) := let '(xl,xh,yl,yh) := b in let xm := mini_ (i*8192+xl) ((i+1)*8192+xh) in let ym := mini_ (k*8192+yl) ((k+1)*8192+yh) in Dz*Dz/Z.sqrt (xm*xm+ym*ym)+1.
Definition posi (i k:Z) (b:Z*Z*Z*Z) := let '(xl,xh,yl,yh) := b in let xm := mini_ (i*8192+xl) ((i+1)*8192+xh) in let ym := mini_ (k*8192+yl) ((k+1)*8192+yh) in 0 <? Z.sqrt (xm*xm+ym*ym).
Definition mn2 a := if 0 <=? a then a*a else if a+1 <=? 0 then (a+1)*(a+1) else 0. Definition mx2 a := Z.max (a*a) ((a+1)*(a+1)).
Definition exclu i k := (1006009*16384 <? 1000000*(mn2 i+mn2 k)) || (1000000*(mx2 i+mx2 k) <? 994009*16384) || (1000*(i+1)+1732*(k+1) <? -768).
Fixpoint lsom (l:list (Z*Z*Z*Z)) (i k acc:Z) := match l with nil => acc | b::l => lsom l i k (acc+terme i k b) end.
Definition boites := List.map boite (seq 0 190).
Definition bonne (L:list (Z*Z*Z*Z)) i k := if exclu i k then true else (forallb (posi i k) L && (lsom L i k 0*(1000000000*128) <=? 300*Dz*(572541700*128-Z.max (120015000*i) (120015000*(i+1))-Z.max (55240000*k) (55240000*(k+1))))).
Definition gamme := List.map (fun q => Z.of_nat q-131) (seq 0 262).
Lemma tb (L:list (Z*Z*Z*Z)) (g:list Z) : forallb (fun i => forallb (fun k => bonne L i k) g) g = true -> forall i k, In i g -> In k g -> bonne L i k = true.
Proof. intros H i k Hi Hk. rewrite forallb_forall in H. specialize (H i Hi). cbv beta in H. rewrite forallb_forall in H. exact (H k Hk). Qed.
Lemma bonne_e (L:list (Z*Z*Z*Z)) i k : bonne L i k = true -> exclu i k = false -> forallb (posi i k) L = true /\ (lsom L i k 0*(1000000000*128) <= 300*Dz*(572541700*128-Z.max (120015000*i) (120015000*(i+1))-Z.max (55240000*k) (55240000*(k+1)))).
Proof. unfold bonne. intros H X. rewrite X in H. apply andb_true_iff in H. destruct H as [H1 H2]. split. exact H1. apply Z.leb_le. exact H2. Qed.
Lemma tout_bon_ok : forallb (fun i => forallb (fun k => bonne boites i k) gamme) gamme = true. Proof. vm_compute. reflexivity. Qed.
Lemma sort_ i k : In i gamme -> In k gamme -> exclu i k = false -> forallb (posi i k) boites = true /\ (lsom boites i k 0*(1000000000*128) <= 300*Dz*(572541700*128-Z.max (120015000*i) (120015000*(i+1))-Z.max (55240000*k) (55240000*(k+1)))).
Proof. intros Hi Hk. exact (bonne_e boites i k (tb boites gamme tout_bon_ok i k Hi Hk)). Qed.
