(* Choisir les releves : le triangle d'arrivee, releve dans la bonne classe et dans une autre face que le depart. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool Classical. From Coquelicot Require Import Coquelicot.
Require Import Outil26 Gen5 Base30 Chaine30 Conc30 Lisse30 Exis30 Euler30 Flot30 Conv30 Etat30 Rot30 Donnee30 Taille30 Triple30 Choix30 Spin31 Exis31 Conc31 Rel31 Coupe31 Deck31 RotS31 Traverse31 Topo31 Relie31 Tour31 Cert31 Iso31 Hopf31 Signe31 Pli31 Choc31 Comp31. Open Scope R_scope.
Lemma pm_sq s : s*s = 1 -> s = 1 \/ s = -1.
Proof. intro H. assert (E: (s-1)*(s+1) = 0) by lra. apply Rmult_integral in E. destruct E; [left|right]; lra. Qed.
Lemma epsp e f : pm (eps e f). Proof. unfold eps,pm. destruct (Nat.eqb (e+f) 2); auto. Qed.
Lemma nio_gm e s z f : (e<3)%nat -> (f<3)%nat -> s*s = 1 -> nio f (gm e s z) = eps e f*nio f z.
Proof. intros He Hf Hs. unfold nio,Nw,rh,io,eps. destruct (gm_w e s z He) as [w1 [w2 [w3 w4]]]. destruct e as [|[|[|e]]]; try lia; destruct f as [|[|[|f]]]; try lia; cbn [Nat.add Nat.eqb]; rewrite ?w1,?w2,?w3,?w4; set (a := wa z); set (b := wb z); set (c := wc z); set (d := wd z); destruct (pm_sq s Hs) as [-> | ->]; ring. Qed.
Lemma gm_xi_ e s x y : (e<3)%nat -> xi x (gm e s y) = s*xi x (gm e 1 y).
Proof. intro He. unfold xi. destruct (gm_w e s y He) as [-> [-> [-> ->]]]. destruct (gm_w e 1 y He) as [-> [-> [-> ->]]]. destruct e as [|[|[|e]]]; try lia; ring. Qed.
(* l'oppose : meme point, memes racines, spineur oppose *)
Definition neg (z:vec) : vec := gm 2 (-1) (gm 2 1 z).
Lemma m1m1 : (-1)*(-1) = 1. Proof. ring. Qed. Lemma o1o1 : 1*1 = 1. Proof. ring. Qed.
Lemma neg_relS z : relS z -> relS (neg z). Proof. intro H. apply gm_relS; [lia|exact m1m1|]. apply gm_relS; [lia|exact o1o1|auto]. Qed.
Lemma neg_4 z : ext4 (neg z) z. Proof. intros i Hi. unfold neg. rewrite !gm_4 by auto. reflexivity. Qed.
Lemma neg_dt x z f : (f<3)%nat -> dt f x (neg z) = dt f x z. Proof. intro Hf. unfold neg. rewrite !gm_dt by lia. destruct (Nat.eqb 2 f); ring. Qed.
Lemma neg_xi x z : xi x (neg z) = -xi x z. Proof. unfold neg,xi. destruct (gm_w 2 (-1) (gm 2 1 z) ltac:(lia)) as [-> [-> [-> ->]]]. destruct (gm_w 2 1 z ltac:(lia)) as [-> [-> [-> ->]]]. ring. Qed.
Lemma neg_nio z f : (f<3)%nat -> nio f (neg z) = nio f z. Proof. intro Hf. unfold neg. rewrite !nio_gm by (lia||exact m1m1||exact o1o1). destruct (epsp 2 f) as [-> | ->]; ring. Qed.
Lemma gm_gm_neg e s x y : (e<3)%nat -> s*s = 1 -> xi x (gm e s (gm e (-s) y)) = -xi x y.
Proof. intros He Hs. unfold xi. destruct (gm_w e s (gm e (-s) y) He) as [-> [-> [-> ->]]]. destruct (gm_w e (-s) y He) as [-> [-> [-> ->]]]. destruct e as [|[|[|e]]]; try lia; set (a := wa y); set (b := wb y); set (c := wc y); set (d := wd y); set (a' := wa x); set (b' := wb x); set (c' := wc x); set (d' := wd x); destruct (pm_sq s Hs) as [-> | ->]; ring. Qed.
(* le releve canonique par rapport a une reference *)
Lemma canon ref X : relS ref -> relS X -> (forall e, (e<3)%nat -> dt e ref X<>0) -> exists X', relS X' /\ ext4 X' X /\ (forall e, (e<3)%nat -> 0<dt e ref X') /\ 0<xi ref X'.
Proof. intros Rf Rx Hd. assert (St: forall e Z, (e<3)%nat -> relS Z -> dt e ref Z<>0 -> exists Z', relS Z' /\ ext4 Z' Z /\ 0<dt e ref Z' /\ forall f, (f<3)%nat -> f<>e -> dt f ref Z' = dt f ref Z).
 { intros e Z He Rz Nz. destruct (Rlt_dec 0 (dt e ref Z)) as [L|L]. exists Z. split; [exact Rz|]. split; [intros i Hi; reflexivity|]. split; auto. exists (gm e 1 Z). split. apply gm_relS; auto. ring. split. apply gm_4. split. rewrite gm_dt by auto. rewrite Nat.eqb_refl. lra. intros f Hf Hfe. rewrite gm_dt by auto. destruct (Nat.eqb_spec e f); auto. subst; tauto. }
 destruct (St 0%nat X ltac:(lia) Rx (Hd 0%nat ltac:(lia))) as [X0 [R0 [E0 [P0 Q0]]]]. destruct (St 1%nat X0 ltac:(lia) R0) as [X1 [R1 [E1 [P1 Q1]]]]. rewrite Q0 by lia. apply Hd; lia. destruct (St 2%nat X1 ltac:(lia) R1) as [X2 [R2 [E2 [P2 Q2]]]]. rewrite Q1,Q0 by lia. apply Hd; lia.
 assert (P: forall e, (e<3)%nat -> 0<dt e ref X2). { apply (Base30.t3 (fun e => 0<dt e ref X2)). rewrite Q2,Q1 by lia. exact P0. rewrite Q2 by lia. exact P1. exact P2. } assert (E: ext4 X2 X) by (intros i Hi; rewrite E2,E1,E0 by auto; reflexivity).
 assert (Nx: xi ref X2<>0). { apply xi_nz. apply Rf. apply R2. pose proof (P 0%nat ltac:(lia)). pose proof (P 1%nat ltac:(lia)). pose proof (P 2%nat ltac:(lia)). lra. } destruct (Rlt_dec 0 (xi ref X2)) as [L|L]. exists X2. auto. exists (neg X2). split. now apply neg_relS. split. intros i Hi. rewrite neg_4 by auto. now apply E. split. intros e He. rewrite neg_dt by auto. now apply P. rewrite neg_xi. lra. Qed.
Lemma sgn_ex x : x<>0 -> exists s, pm s /\ 0<s*x. Proof. intro H. destruct (Rlt_dec 0 x). exists 1. split; [now left|lra]. exists (-1). split; [now right|lra]. Qed.
Lemma sgn_ex3 (g:nat->R) : (forall f, (f<3)%nat -> g f<>0) -> exists sg, (forall f, (f<3)%nat -> pm (sg f)) /\ forall f, (f<3)%nat -> 0<sg f*g f.
Proof. intro H. destruct (sgn_ex _ (H 0%nat ltac:(lia))) as [a [a1 a2]]. destruct (sgn_ex _ (H 1%nat ltac:(lia))) as [b [b1 b2]]. destruct (sgn_ex _ (H 2%nat ltac:(lia))) as [c [c1 c2]]. exists (fun f => match f with 0%nat => a | 1%nat => b | _ => c end). split; [apply (Base30.t3 (fun f => pm (match f with 0%nat => a | 1%nat => b | _ => c end)))|apply (Base30.t3 (fun f => 0<(match f with 0%nat => a | 1%nat => b | _ => c end)*g f))]; auto. Qed.
Lemma crs_n z : relS z -> crs z<>0 -> forall f, (f<3)%nat -> nio f z<>0.
Proof. intros R H. rewrite crs_nio in H by auto. intros f Hf E. apply H. destruct f as [|[|[|f]]]; try lia; unfold nio in E; rewrite E; field. Qed.
(* trois signes de produit positif : tous positifs, ou deux negatifs *)
Lemma motifs (t:nat->R) : (forall f, (f<3)%nat -> t f<>0) -> 0<t 0%nat*t 1%nat*t 2%nat -> (forall f, (f<3)%nat -> 0<t f) \/ exists e, (e<3)%nat /\ forall f, (f<3)%nat -> 0<eps e f*t f.
Proof. intros N P. pose proof (N 0%nat ltac:(lia)) as n0. pose proof (N 1%nat ltac:(lia)) as n1. pose proof (N 2%nat ltac:(lia)) as n2. set (a := t 0%nat) in *. set (b := t 1%nat) in *. set (c := t 2%nat) in *.
 destruct (Rlt_dec 0 a) as [A|A]; destruct (Rlt_dec 0 b) as [B|B]; destruct (Rlt_dec 0 c) as [C|C].
 - left. apply (Base30.t3 (fun f => 0<t f)); auto.
 - exfalso. assert (0<a*b) by now apply Rmult_lt_0_compat. nra.
 - exfalso. assert (0<a*c) by now apply Rmult_lt_0_compat. nra.
 - right. exists 2%nat. split; [lia|]. apply (Base30.t3 (fun f => 0<eps 2 f*t f)); unfold eps; cbn [Nat.add Nat.eqb]; fold a b c; lra.
 - exfalso. assert (0<b*c) by now apply Rmult_lt_0_compat. nra.
 - right. exists 1%nat. split; [lia|]. apply (Base30.t3 (fun f => 0<eps 1 f*t f)); unfold eps; cbn [Nat.add Nat.eqb]; fold a b c; lra.
 - right. exists 0%nat. split; [lia|]. apply (Base30.t3 (fun f => 0<eps 0 f*t f)); unfold eps; cbn [Nat.add Nat.eqb]; fold a b c; lra.
 - exfalso. assert (0<a*b) by nra. nra. Qed.
Lemma max3 (g:nat->R) : exists z x y, ((z<3)%nat /\ (x<3)%nat /\ (y<3)%nat) /\ (z<>x /\ z<>y /\ x<>y) /\ g x<=g z /\ g y<=g z.
Proof. destruct (Rle_dec (g 0%nat) (g 1%nat)); destruct (Rle_dec (g 1%nat) (g 2%nat)); destruct (Rle_dec (g 0%nat) (g 2%nat)); first [exists 0%nat,1%nat,2%nat; repeat split; (lia||lra)|exists 1%nat,0%nat,2%nat; repeat split; (lia||lra)|exists 2%nat,0%nat,1%nat; repeat split; (lia||lra)]. Qed.
Theorem classe ref XB kz sz sg : (kz<3)%nat -> sz*sz = 1 -> relS ref -> relS XB -> (forall e, (e<3)%nat -> 0<dt e ref XB) -> 0<xi ref XB -> (forall f, (f<3)%nat -> pm (sg f)) -> 0<(sg 0%nat*nio 0 XB)*(sg 1%nat*nio 1 XB)*(sg 2%nat*nio 2 XB) ->
 exists Zs e, (e<3)%nat /\ relS Zs /\ ext4 Zs XB /\ (forall k, (k<3)%nat -> k<>kz -> 0<dt k ref Zs) /\ ~Gz ref kz sz Zs /\ forall f, (f<3)%nat -> 0<eps e f*sg f*nio f Zs.
Proof. intros Hk Hs Rf Rb Db Xb Ps Pp. assert (N: forall f, (f<3)%nat -> sg f*nio f XB<>0) by (apply (Base30.t3 (fun f => sg f*nio f XB<>0)); intro E; rewrite E in Pp; lra).
 destruct (motifs (fun f => sg f*nio f XB) N Pp) as [I|[e [He P]]].
 - exists (gm kz (-sz) XB),kz. assert (Hs': (-sz)*(-sz) = 1) by lra. split; auto. split; [now apply gm_relS|]. split; [apply gm_4|]. split; [|split].
   + intros k Hk3 Hkz. rewrite gm_dt by auto. destruct (Nat.eqb_spec kz k); [subst; tauto|auto].
   + intros [[C1 _]|[_ C2]]. pose proof (C1 kz Hk) as c. rewrite gm_dt,Nat.eqb_refl in c by auto. pose proof (Db kz Hk). lra. rewrite gm_gm_neg in C2 by auto. lra.
   + intros f Hf. rewrite nio_gm by auto. replace (eps kz f*sg f*(eps kz f*nio f XB)) with ((eps kz f*eps kz f)*(sg f*nio f XB)) by ring. pose proof (I f Hf). assert (E: eps kz f*eps kz f = 1) by (destruct (epsp kz f) as [-> | ->]; ring). rewrite E. lra.
 - exists (neg XB),e. split; auto. split; [now apply neg_relS|]. split; [apply neg_4|]. split; [|split].
   + intros k Hk3 Hkz. rewrite neg_dt by auto. auto.
   + intros [[_ C2]|[C1 _]]. rewrite neg_xi in C2. lra. pose proof (C1 kz Hk) as c. rewrite gm_dt,Nat.eqb_refl,neg_dt in c by auto. pose proof (Db kz Hk). lra.
   + intros f Hf. rewrite neg_nio by auto. pose proof (P f Hf). rewrite Rmult_assoc. auto. Qed.
