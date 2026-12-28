(* In English: a finite list of links whose first box, seen backwards in time, and whose last box lie in the escape region. The motion exists for all
   time: a body comes from infinity until the time 0, the syzygies from 0 to a time T are those of the list, and from T on a body goes away for ever. *)
(* Une liste finie de maillons, de la region d'evasion (vue a l'envers) a la region d'evasion. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool FunctionalExtensionality. From Coquelicot Require Import Coquelicot.
Require Import Mouvement2 Perm2 Final2 Suites2 Enum.
Require Import Suite Flot Arc Bouts Sym Ballet Code6 Depart6 Vol6 Appli6 Norm6 Forme6 Unic6 Vols6 Glob6 Point6 Real9 Repos9 Miroir10 Boucle10 Reseau10 Tour11.
Require Import Evade14 Fini14 Chaine14 Fuite14 Deux32. Import ListNotations. Open Scope R_scope.
Section Ch.
Variables (tm:R)(cA cF:v4->v4)(H:list lien).
Hypotheses (t0m:0<tm)(CH:chem tm (rC cA) H cF)(H0:H<>[])(HA:forall z, bx z -> crit (S6 (cA z)))(HF:forall z, bx z -> crit (S6 (cF z))).
Definition dm2 := Li 1 cA cA (fun _ _ _ _ => 0) (fun _ => tm).
Notation m := (length H).
Definition ad (l:Z) : lien := match l with Z0 => nth 0 H dm2 | Zpos p => nth (Pos.to_nat p) H dm2 | Zneg _ => dm2 end.
Lemma ad_n i : ad (Z.of_nat i) = nth i H dm2. Proof. destruct i as [|i]. reflexivity. cbn [Z.of_nat ad]. now rewrite SuccNat2Pos.id_succ. Qed.
Lemma mp : (0<m)%nat. Proof. destruct H; [congruence|simpl; lia]. Qed.
Lemma nH2 i : (i<m)%nat -> bonl tm (nth i H dm2) /\ (i = 0%nat -> lg (nth i H dm2) = rC cA) /\ ((S i<m)%nat -> ld (nth i H dm2) = lg (nth (S i) H dm2)) /\ (S i = m -> ld (nth i H dm2) = cF).
Proof. exact (chem_nth tm dm2 H _ _ CH i). Qed.
Lemma nth_c2 i : contr (lN (nth i H dm2)).
Proof. destruct (Nat.lt_ge_cases i m) as [L|L]. apply (nH2 i L). rewrite nth_overflow by exact L. exact contr_0. Qed.
Lemma ad_c l : contr (lN (ad l)). Proof. destruct l; cbn [ad]; auto using nth_c2. exact contr_0. Qed.
Notation nx := (fun l => l+1)%Z. Notation pv := (fun l => l-1)%Z.
Notation Sol := (solch Z nx (fun l => lN (ad l))).
Lemma existe_d : exists z s, Sol z s. Proof. exact (chaine_c Z nx pv pnz' (fun l => lN (ad l)) ad_c). Qed.
Section S.
Variables (z:Z->v4)(s:Z->R). Hypothesis HS : Sol z s.
Definition wd (i:nat) : v4 := if Nat.ltb i m then lg (nth i H dm2) (z (Z.of_nat i)) else cF (z (Z.of_nat i)).
Definition kd (i:nat) : nat := lk (nth i H dm2). Definition Td (i:nat) : R := lT (nth i H dm2) (s (Z.of_nat i)).
Lemma vol_d i : (i<m)%nat -> vol tm (kd i) (wd i) (wd (S i)) (Td i).
Proof. intro L. pose proof HS as [a b c]. unfold kd,Td,wd. rewrite (proj2 (Nat.ltb_lt i m) L). destruct (nH2 i L) as [[_ F] [_ [q1 q2]]]. assert (E: (if Nat.ltb (S i) m then lg (nth (S i) H dm2) (z (Z.of_nat (S i))) else cF (z (Z.of_nat (S i)))) = ld (nth i H dm2) (z (Z.of_nat i+1)%Z)).
 { replace (Z.of_nat (S i)) with (Z.of_nat i+1)%Z by lia. destruct (Nat.ltb (S i) m) eqn:q. apply Nat.ltb_lt in q. now rewrite q1. apply Nat.ltb_ge in q. now rewrite q2 by lia. }
 rewrite E. apply F; auto. intro j. pose proof (c (Z.of_nat i) j) as C. cbv beta in C. rewrite ad_n in C. exact C. Qed.
Lemma kd2 i : lt2 (kd i). Proof. destruct (Nat.lt_ge_cases i m) as [L|L]. apply (vol_d i L). unfold kd. rewrite nth_overflow by lia. now left. Qed.
Lemma Td1 i : tm<=Td i. Proof. destruct (Nat.lt_ge_cases i m) as [L|L]. apply (vol_d i L). unfold Td. rewrite nth_overflow by lia. cbn [lT dm2]. lra. Qed.
Lemma cr0 : crit (S6 (RR (wd 0))).
Proof. unfold wd. rewrite (proj2 (Nat.ltb_lt 0 m) mp). destruct (nH2 0 mp) as [_ [q _]]. rewrite q by reflexivity. rewrite RR_rC'. apply HA,sw_bx,HS. Qed.
Lemma crm : crit (S6 (wd m)). Proof. unfold wd. rewrite (proj2 (Nat.ltb_ge m m)) by lia. apply HF,HS. Qed.
Lemma kd_deb i : (i<=m)%nat -> deb6 kd i = firstn i (map lk H).
Proof. induction i as [|i IH]; intro L. reflexivity. cbn [deb6]. rewrite IH by lia. assert (E: kd i = nth i (map lk H) 0%nat). { unfold kd. rewrite (nth_indep _ 0%nat (lk dm2)) by (rewrite map_length; lia). now rewrite map_nth. }
 rewrite E. assert (Lk: (i<length (map lk H))%nat) by (rewrite map_length; lia). clear -Lk. revert Lk. generalize (map lk H) as l. induction i as [|i IH]; intros l K; destruct l as [|x l]; simpl in K; try lia. reflexivity. cbn [firstn nth app]. f_equal. apply IH. lia. Qed.
Notation tt := (tt6 Td).
Theorem suite_d : exists (G:R->etat) (c a:R), (forall A B, sol 1 G A B) /\ G 0 = S6 (wd 0) /\ (forall l, (l<=m)%nat -> exists c a, c^2+a^2 = 1 /\ G (tt l) = rot c a (act (firstn l (map lk H)) (S6 (wd l)))) /\
 (forall l t, (l<m)%nat -> tt l<t<tt (S l) -> aire (G t)<>0) /\ c^2+a^2 = 1 /\ (forall t, tt m<=t -> exists y, G t = rot c a (act (map lk H) y) /\ parti y (6+11/10*(t-tt m))) /\ (forall t, t<=0 -> exists y, G t = trv (rot (-1) 0 (pm 3 y)) /\ parti y (6+11/10*(-t))).
Proof. destruct (globale_d wd kd Td tm m t0m kd2 Td1 vol_d mp cr0 crm) as [G [c [a [G1 [G2 [G3 [G4 [G5 [G6 G7]]]]]]]]]. exists G,c,a. split; [exact G1|]. split; [exact G2|]. split; [|split; [exact G4|split; [exact G5|split; [|exact G7]]]].
 - intros l L. destruct (G3 l L) as [c1 [a1 [e1 e2]]]. exists c1,a1. split; auto. rewrite e2,Pm_act,kd_deb by exact L. reflexivity.
 - intros t Ht. destruct (G6 t Ht) as [y [e1 e2]]. exists y. split; auto. rewrite e1,Pm_act,kd_deb by lia. rewrite firstn_all2; [reflexivity|]. rewrite map_length. lia. Qed.
End S.
End Ch.
(* ---- un etat ou un corps est parti loin ---- *)
Definition loin_ (Y:etat) (k:nat) (D:R) := ~typ k Y /\ forall i j, lt2 i -> lt2 j -> i<>k -> j<>k -> i<>j -> (pX Y i-pX Y j)^2+(pY Y i-pY Y j)^2<1 /\ D^2<=(pX Y k-pX Y i)^2+(pY Y k-pY Y i)^2.
Lemma loin_trv Y k D : loin_ Y k D -> loin_ (trv Y) k D.
Proof. intros [N P]. split. intro K. apply N. now apply typ_trv. intros i j a b c d e. assert (E: forall x, pX (trv Y) x = pX Y x /\ pY (trv Y) x = pY Y x) by (intros [|[|[|x]]]; split; reflexivity). rewrite !(proj1 (E _)),!(proj2 (E _)). now apply P. Qed.
Lemma loin_act L c a y D : tous2 L -> c^2+a^2 = 1 -> 0<D -> parti y D -> loin_ (rot c a (act L y)) (im L 2) D.
Proof. intros TL G6 D0 e2. assert (By: bon y) by apply e2. destruct (act_canon L TL) as [S6' _]. unfold im3 in *. set (a1 := im L 1) in *. set (b1 := im L 2) in *. set (c1 := im L 3) in *. destruct (six_dis _ _ _ S6') as [d1 [d2 d3]]. split.
 - intro Hb. apply typ_rot in Hb; auto. assert (A: aire y = 0) by (apply (act_aire L); auto; apply Hb). destruct (parti_typ y D D0 e2 A) as [q|q]; apply (act_typ L _ _ TL By) in q; pose proof (typ_unique _ _ _ (act_bon L y By) Hb q) as w; [exact (d1 (eq_sym w))|exact (d2 w)].
 - destruct (parti_dist y D D0 e2) as [p1 [p2 p3]].
   assert (P: forall j j', lt2 j -> lt2 j' -> (pX (rot c a (act L y)) (im L j)-pX (rot c a (act L y)) (im L j'))^2+(pY (rot c a (act L y)) (im L j)-pY (rot c a (act L y)) (im L j'))^2 = (pX y j-pX y j')^2+(pY y j-pY y j')^2).
   { intros j j' Hj Hj'. rewrite !px_rot,!py_rot. destruct (act_pos L y j TL By Hj) as [u1 u2]. destruct (act_pos L y j' TL By Hj') as [u3 u4]. rewrite u1,u2,u3,u4. transitivity ((c^2+a^2)*((pX y j-pX y j')^2+(pY y j-pY y j')^2)). ring. rewrite G6. ring. }
   assert (l1: lt2 1) by now left. assert (l2: lt2 2) by (right; now left). assert (l3: lt2 3) by (right; now right).
   intros i j Hi Hj ib jb ij. destruct (six_cas _ _ _ i S6' Hi) as [ei|[ei|ei]]; [|contradiction|]; destruct (six_cas _ _ _ j S6' Hj) as [ej|[ej|ej]]; try contradiction; try (exfalso; congruence); rewrite ei,ej.
   + split. unfold a1,c1. rewrite P by auto. exact p1. unfold a1,b1. rewrite P by auto. exact p2.
   + split. unfold a1,c1. rewrite P by auto. replace ((pX y 3-pX y 1)^2+(pY y 3-pY y 1)^2) with ((pX y 1-pX y 3)^2+(pY y 1-pY y 3)^2) by ring. exact p1. unfold c1,b1. rewrite P by auto. exact p3. Qed.
