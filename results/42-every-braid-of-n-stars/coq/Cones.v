(* Cones : l'ecart entre deux mouvements d'un meme lien. Colonnes 0,1 instables (forte, faible), 2,3 stables (faible, forte).
   own = (d0,d1,del2,del3), oth = (del0,del1,d2,d3) ; d : ecart au depart, del : ecart a l'arrivee. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool. From Bignums Require Import BigZ. From Coquelicot Require Import Coquelicot.
Require Import Num Suite Reste Prog Pentes Calc CalcOk CalcOk2 Cartes Etape Etape2 Etape3 Lien LienOk LienOk2 LienOk3 Controle.
Import ListNotations.
Section Code. Local Open Scope bigZ_scope.
Definition sh (x b:BigZ.t) := BigZ.succ (BigZ.shiftr (x*b) 16).
Definition av0 (t:BigZ.t) (p:BigZ.t*BigZ.t) := BigZ.abs (t-fst p)+snd p.
Definition srg (g:list BigZ.t) (SS:list (list bo)) k := ps_ g (comp4 (nth k SS [])) 0 0.
Definition tgg (g:list BigZ.t) (F':repere) k := ps_ g (map (fun m => ex (-m)) (nth k (rB F') [])) 0 0.
Definition u_ (g:list BigZ.t) SS F' (i k:nat) := av0 (if Nat.eqb k i then UG else 0) (if Nat.ltb k 2 then srg g SS k else tgg g F' k).
Definition o_ (g:list BigZ.t) SS F' (k:nat) := av0 0 (if Nat.ltb k 2 then tgg g F' k else srg g SS k).
Definition bas (p:BigZ.t*BigZ.t) := -fst p-snd p.
Record cst := Cst { ka:BigZ.t; sg:BigZ.t }.   (* en 65536emes : le fort vaut au plus ka fois le faible, l'autre paire au plus sg fois *)
(* U i k, O i k : majorants (unite UG) ; L : minorant du gain faible ; c : cone cote depart, c' : cone cote arrivee *)
Definition cpos (c:cst) := BigZ.leb 1 (ka c) && BigZ.leb (ka c) 65536 && BigZ.leb 1 (sg c) && BigZ.leb (sg c) 65536.
Definition coneb (U O:nat->nat->BigZ.t) (L:BigZ.t) (c c':cst) : bool :=
 let l := fun i => U i 0%nat+U i 1%nat+sh (U i 2%nat+U i 3%nat) (sg c')+(O i 0%nat+O i 1%nat)+sh (O i 2%nat+O i 3%nat) (sg c) in
 let k := fun i z => U i 0%nat+U i 1%nat+sh (U i 2%nat+U i 3%nat) (sg c')+sh (O i 0%nat) (ka c')+z+sh (O i 2%nat+O i 3%nat) (sg c) in
 cpos c && cpos c' && BigZ.ltb (l 0%nat) UG && BigZ.ltb (l 1%nat) UG &&
 BigZ.ltb (65536*l 2%nat) (sg c'*UG) && BigZ.ltb (65536*l 3%nat) (sg c'*UG) &&
 BigZ.ltb (65536*k 0%nat (O 0%nat 1%nat)) (ka c*(L-k 1%nat 0)).
Definition gm (G:list (list BigZ.t)) i := nth i G [].
(* sens direct (cone W) et sens inverse (cone V) *)
Definition coneW (SS:list (list bo)) (F':repere) (G:list (list BigZ.t)) (c c':cst) := coneb (fun i k => u_ (gm G i) SS F' i k) (fun i k => o_ (gm G i) SS F' k) (bas (tgg (gm G 1) F' 1)) c c'.
Definition coneV (SS:list (list bo)) (F':repere) (G:list (list BigZ.t)) (c c':cst) := coneb (fun i k => u_ (gm G (3-i)) SS F' (3-i) (3-k)) (fun i k => o_ (gm G (3-i)) SS F' (3-k)) (bas (srg (gm G 2) SS 2)) c' c.
End Code.
Open Scope R_scope.
Definition e2 (b:BigZ.t) := IZR (zz b)/65536.
Lemma sh_ok x b : (0<=zz x)%Z -> (0<=zz b)%Z -> IZR (zz x)*e2 b<=IZR (zz (sh x b)).
Proof. intros Hx Hb. unfold sh,e2. rewrite BigZ.spec_succ,BigZ.spec_shiftr by (vm_compute; discriminate). rewrite Num.sr by (vm_compute; discriminate). change (2^zz 16%bigZ)%Z with 65536%Z. rewrite plus_IZR,BigZ.spec_mul. apply Rmult_le_reg_r with 65536. lra. replace (IZR (zz x)*(IZR (zz b)/65536)*65536) with (IZR (zz x)*IZR (zz b)) by field. rewrite <- plus_IZR,<- !mult_IZR. apply IZR_le. pose proof (Z.div_mod (zz x*zz b) 65536 ltac:(lia)). pose proof (Z.mod_pos_bound (zz x*zz b) 65536 ltac:(lia)). lia. Qed.
Lemma e2_pos b : (1<=zz b<=65536)%Z -> 0<e2 b<=1. Proof. intros [H K]. apply IZR_le in H,K. unfold e2. lra. Qed.
Lemma cpos_ok c : cpos c = true -> (1<=zz (ka c)<=65536)%Z /\ (1<=zz (sg c)<=65536)%Z.
Proof. intro H. unfold cpos in H. apply andb_prop in H. destruct H as [H D]. apply andb_prop in H. destruct H as [H C]. apply andb_prop in H. destruct H as [A B]. apply leb_le in A,B,C,D. change (zz 1%bigZ) with 1%Z in *. change (zz 65536%bigZ) with 65536%Z in *. lia. Qed.
(* le lemme, avec des nombres reels quelconques *)
Section Gen.
Variables (U O:nat->nat->BigZ.t) (L:BigZ.t) (c c':cst) (s t:nat->nat->R) (own oth:nat->R). Notation w := (IZR (zz UG)).
Hypotheses (HU:forall i k, (i<4)%nat -> (k<4)%nat -> Rabs (s i k)*w<=IZR (zz (U i k)))(HO:forall i k, (i<4)%nat -> (k<4)%nat -> Rabs (t i k)*w<=IZR (zz (O i k)))
 (HL:IZR (zz L)<=-t 1%nat 1%nat*w)(REL:forall i, (i<4)%nat -> own i = s i 0%nat*own 0%nat+s i 1%nat*own 1%nat+s i 2%nat*own 2%nat+s i 3%nat*own 3%nat-(t i 0%nat*oth 0%nat+t i 1%nat*oth 1%nat+t i 2%nat*oth 2%nat+t i 3%nat*oth 3%nat))(C:coneb U O L c c' = true).
Lemma wpos : 0<w. Proof. rewrite UGE. unfold UGr. apply Rmult_lt_0_compat. apply u0. apply IZR_lt. lia. Qed.
Lemma Upos i k : (i<4)%nat -> (k<4)%nat -> (0<=zz (U i k))%Z. Proof. intros Hi Hk. apply le_IZR. eapply Rle_trans; [|apply HU; auto]. apply Rmult_le_pos. apply Rabs_pos. apply Rlt_le,wpos. Qed.
Lemma Opos i k : (i<4)%nat -> (k<4)%nat -> (0<=zz (O i k))%Z. Proof. intros Hi Hk. apply le_IZR. eapply Rle_trans; [|apply HO; auto]. apply Rmult_le_pos. apply Rabs_pos. apply Rlt_le,wpos. Qed.
Lemma prodm a x A M : Rabs a*w<=A -> Rabs x<=M -> 0<=M -> Rabs (a*x)*w<=A*M.
Proof. intros H K M0. rewrite Rabs_mult. replace (Rabs a*Rabs x*w) with ((Rabs a*w)*Rabs x) by ring. apply Rmult_le_compat; auto. apply Rmult_le_pos. apply Rabs_pos. apply Rlt_le,wpos. apply Rabs_pos. Qed.
Lemma tri8 a b c0 d e f g h : Rabs (a+b+c0+d-(e+f+g+h))<=Rabs a+Rabs b+Rabs c0+Rabs d+Rabs e+Rabs f+Rabs g+Rabs h.
Proof. repeat (eapply Rle_trans; [apply Rabs_triang|]; rewrite ?Rabs_Ropp). pose proof (Rabs_triang a b). pose proof (Rabs_triang (a+b) c0). pose proof (Rabs_triang (a+b+c0) d). pose proof (Rabs_triang e f). pose proof (Rabs_triang (e+f) g). pose proof (Rabs_triang (e+f+g) h). lra. Qed.
Lemma conds : ((1<=zz (ka c)<=65536)%Z /\ (1<=zz (ka c')<=65536)%Z /\ (1<=zz (sg c)<=65536)%Z /\ (1<=zz (sg c')<=65536)%Z) /\
 let l := fun i => IZR (zz (U i 0%nat))+IZR (zz (U i 1%nat))+(IZR (zz (U i 2%nat))+IZR (zz (U i 3%nat)))*e2 (sg c')+(IZR (zz (O i 0%nat))+IZR (zz (O i 1%nat)))+(IZR (zz (O i 2%nat))+IZR (zz (O i 3%nat)))*e2 (sg c) in
 let k := fun i z => IZR (zz (U i 0%nat))+IZR (zz (U i 1%nat))+(IZR (zz (U i 2%nat))+IZR (zz (U i 3%nat)))*e2 (sg c')+IZR (zz (O i 0%nat))*e2 (ka c')+z+(IZR (zz (O i 2%nat))+IZR (zz (O i 3%nat)))*e2 (sg c) in
 l 0%nat<w /\ l 1%nat<w /\ l 2%nat<w*e2 (sg c') /\ l 3%nat<w*e2 (sg c') /\ k 0%nat (IZR (zz (O 0%nat 1%nat)))<e2 (ka c)*(IZR (zz L)-k 1%nat 0).
Proof. pose proof C as Q. unfold coneb in Q. cbv beta zeta in Q. apply andb_prop in Q. destruct Q as [Q Q9]. apply andb_prop in Q. destruct Q as [Q Q8]. apply andb_prop in Q. destruct Q as [Q Q7]. apply andb_prop in Q. destruct Q as [Q Q6]. apply andb_prop in Q. destruct Q as [Q Q5]. apply andb_prop in Q. destruct Q as [Qa Qb].
 destruct (cpos_ok _ Qa) as [Q1 Q3]. destruct (cpos_ok _ Qb) as [Q2 Q4]. split; [auto|]. rewrite BigZ.spec_ltb in Q5,Q6,Q7,Q8,Q9. apply Z.ltb_lt in Q5,Q6,Q7,Q8,Q9.
 assert (S2: forall (A:nat->nat->BigZ.t) i j k b, (0<=zz (A i j))%Z -> (0<=zz (A i k))%Z -> (1<=zz b<=65536)%Z -> (IZR (zz (A i j))+IZR (zz (A i k)))*e2 b<=IZR (zz (sh (A i j+A i k)%bigZ b))). { intros A i j k b H1 H2 H3. rewrite <- plus_IZR. rewrite <- BigZ.spec_add. apply sh_ok; [|lia]. rewrite BigZ.spec_add. lia. }
 assert (S1: forall (A:nat->nat->BigZ.t) i j b, (0<=zz (A i j))%Z -> (1<=zz b<=65536)%Z -> IZR (zz (A i j))*e2 b<=IZR (zz (sh (A i j) b))). { intros A i j b H1 H2. apply sh_ok; [auto|lia]. }
 assert (R: forall i, (i<4)%nat -> (IZR (zz (U i 2%nat))+IZR (zz (U i 3%nat)))*e2 (sg c')<=IZR (zz (sh (U i 2%nat+U i 3%nat)%bigZ (sg c'))) /\ (IZR (zz (O i 2%nat))+IZR (zz (O i 3%nat)))*e2 (sg c)<=IZR (zz (sh (O i 2%nat+O i 3%nat)%bigZ (sg c))) /\ IZR (zz (O i 0%nat))*e2 (ka c')<=IZR (zz (sh (O i 0%nat) (ka c')))).
 { intros i Hi. split; [|split]. apply S2; auto; apply Upos; lia. apply S2; auto; apply Opos; lia. apply S1; auto; apply Opos; lia. }
 destruct (R 0%nat ltac:(lia)) as (R01&R02&R03). destruct (R 1%nat ltac:(lia)) as (R11&R12&R13). destruct (R 2%nat ltac:(lia)) as (R21&R22&R23). destruct (R 3%nat ltac:(lia)) as (R31&R32&R33).
 cbv zeta. split; [|split; [|split; [|split]]].
 - rewrite !BigZ.spec_add in Q5. apply IZR_lt in Q5. rewrite !plus_IZR in Q5. lra.
 - rewrite !BigZ.spec_add in Q6. apply IZR_lt in Q6. rewrite !plus_IZR in Q6. lra.
 - rewrite !BigZ.spec_mul,!BigZ.spec_add in Q7. apply IZR_lt in Q7. rewrite !mult_IZR,!plus_IZR in Q7. change (IZR (zz 65536%bigZ)) with 65536 in Q7. unfold e2 at 3. unfold e2 in *. lra.
 - rewrite !BigZ.spec_mul,!BigZ.spec_add in Q8. apply IZR_lt in Q8. rewrite !mult_IZR,!plus_IZR in Q8. change (IZR (zz 65536%bigZ)) with 65536 in Q8. unfold e2 in *. lra.
 - rewrite !BigZ.spec_mul,!BigZ.spec_sub,!BigZ.spec_add in Q9. apply IZR_lt in Q9. rewrite !mult_IZR,!minus_IZR,!plus_IZR in Q9. change (IZR (zz 65536%bigZ)) with 65536 in Q9. change (IZR (zz 0%bigZ)) with 0 in Q9. pose proof (e2_pos _ Q1) as E1.
   set (kk0:=IZR (zz (U 0%nat 0%nat))+IZR (zz (U 0%nat 1%nat))+(IZR (zz (U 0%nat 2%nat))+IZR (zz (U 0%nat 3%nat)))*e2 (sg c')+IZR (zz (O 0%nat 0%nat))*e2 (ka c')+IZR (zz (O 0%nat 1%nat))+(IZR (zz (O 0%nat 2%nat))+IZR (zz (O 0%nat 3%nat)))*e2 (sg c)).
   set (kk1:=IZR (zz (U 1%nat 0%nat))+IZR (zz (U 1%nat 1%nat))+(IZR (zz (U 1%nat 2%nat))+IZR (zz (U 1%nat 3%nat)))*e2 (sg c')+IZR (zz (O 1%nat 0%nat))*e2 (ka c')+0+(IZR (zz (O 1%nat 2%nat))+IZR (zz (O 1%nat 3%nat)))*e2 (sg c)).
   match type of Q9 with 65536*?A<IZR (zz (ka c))*(IZR (zz L)-?B) => assert (KA: kk0<=A) by (unfold kk0; lra); assert (KB: kk1<=B) by (unfold kk1; lra); assert (Q10: A<e2 (ka c)*(IZR (zz L)-B)) by (unfold e2; lra); assert (Q11: e2 (ka c)*(IZR (zz L)-B)<=e2 (ka c)*(IZR (zz L)-kk1)) by (apply Rmult_le_compat_l; lra) end. lra. Qed.
Lemma maj i A B C0 C1 D : (i<4)%nat -> 0<=A -> 0<=B -> 0<=C0 -> 0<=C1 -> 0<=D -> Rabs (own 0%nat)<=A -> Rabs (own 1%nat)<=A -> Rabs (own 2%nat)<=B -> Rabs (own 3%nat)<=B -> Rabs (oth 0%nat)<=C0 -> Rabs (oth 1%nat)<=C1 -> Rabs (oth 2%nat)<=D -> Rabs (oth 3%nat)<=D ->
 Rabs (own i)*w<=(IZR (zz (U i 0%nat))+IZR (zz (U i 1%nat)))*A+(IZR (zz (U i 2%nat))+IZR (zz (U i 3%nat)))*B+IZR (zz (O i 0%nat))*C0+IZR (zz (O i 1%nat))*C1+(IZR (zz (O i 2%nat))+IZR (zz (O i 3%nat)))*D.
Proof. intros Hi A0 B0 C00 C10 D0 H0 H1 H2 H3 K0 K1 K2 K3. rewrite (REL i Hi) at 1. pose proof wpos as W.
 pose proof (prodm _ _ _ _ (HU i 0%nat Hi ltac:(lia)) H0 A0). pose proof (prodm _ _ _ _ (HU i 1%nat Hi ltac:(lia)) H1 A0). pose proof (prodm _ _ _ _ (HU i 2%nat Hi ltac:(lia)) H2 B0). pose proof (prodm _ _ _ _ (HU i 3%nat Hi ltac:(lia)) H3 B0).
 pose proof (prodm _ _ _ _ (HO i 0%nat Hi ltac:(lia)) K0 C00). pose proof (prodm _ _ _ _ (HO i 1%nat Hi ltac:(lia)) K1 C10). pose proof (prodm _ _ _ _ (HO i 2%nat Hi ltac:(lia)) K2 D0). pose proof (prodm _ _ _ _ (HO i 3%nat Hi ltac:(lia)) K3 D0).
 eapply Rle_trans. apply Rmult_le_compat_r. lra. apply tri8. lra. Qed.
Theorem cone_a : let m := Rmax (Rabs (own 0%nat)) (Rabs (own 1%nat)) in let mu := Rmax (Rabs (oth 0%nat)) (Rabs (oth 1%nat)) in Rabs (oth 2%nat)<=e2 (sg c)*m -> Rabs (oth 3%nat)<=e2 (sg c)*m ->
 m<=mu /\ Rabs (own 2%nat)<=e2 (sg c')*mu /\ Rabs (own 3%nat)<=e2 (sg c')*mu.
Proof. intros m mu H2 H3. destruct conds as [(K1&K2&K3&K4) Q]. cbv zeta in Q. destruct Q as (L0&L1&L2&L3&_). pose proof wpos as W. pose proof (e2_pos _ K3) as E3. pose proof (e2_pos _ K4) as E4. set (s0:=e2 (sg c)) in *. set (s1:=e2 (sg c')) in *.
 assert (M0: 0<=m) by (unfold m; eapply Rle_trans; [apply Rabs_pos|apply Rmax_l]). assert (N0: 0<=mu) by (unfold mu; eapply Rle_trans; [apply Rabs_pos|apply Rmax_l]).
 assert (m0: Rabs (own 0%nat)<=m) by apply Rmax_l. assert (m1: Rabs (own 1%nat)<=m) by apply Rmax_r. assert (n0: Rabs (oth 0%nat)<=mu) by apply Rmax_l. assert (n1: Rabs (oth 1%nat)<=mu) by apply Rmax_r.
 set (b:=Rmax (Rabs (own 2%nat)) (Rabs (own 3%nat))). assert (b2: Rabs (own 2%nat)<=b) by apply Rmax_l. assert (b3: Rabs (own 3%nat)<=b) by apply Rmax_r. set (T:=Rmax m (b/s1)).
 assert (Tm: m<=T) by apply Rmax_l. assert (Tb: b<=s1*T). { assert (b/s1<=T) by apply Rmax_r. replace b with (s1*(b/s1)) by (field; lra). apply Rmult_le_compat_l; lra. }
 assert (KEY: T<=mu). { apply Rnot_lt_le. intro N. assert (T0: 0<T) by lra.
  assert (MA: forall i, (i<4)%nat -> Rabs (own i)*w<=(IZR (zz (U i 0%nat))+IZR (zz (U i 1%nat))+(IZR (zz (U i 2%nat))+IZR (zz (U i 3%nat)))*s1+(IZR (zz (O i 0%nat))+IZR (zz (O i 1%nat)))+(IZR (zz (O i 2%nat))+IZR (zz (O i 3%nat)))*s0)*T).
  { intros i Hi. eapply Rle_trans. apply (maj i T (s1*T) T T (s0*T)); try assumption; try lra; try (apply Rmult_le_pos; lra). eapply Rle_trans; [exact H2|]. apply Rmult_le_compat_l; lra. eapply Rle_trans; [exact H3|]. apply Rmult_le_compat_l; lra. right. ring. }
  pose proof (MA 0%nat ltac:(lia)) as A0. pose proof (MA 1%nat ltac:(lia)) as A1. pose proof (MA 2%nat ltac:(lia)) as A2. pose proof (MA 3%nat ltac:(lia)) as A3.
  assert (X: forall x l q, Rabs x*w<=l*T -> l<w*q -> Rabs x<q*T). { intros x l q Y1 Y2. apply Rmult_lt_reg_r with w; auto. eapply Rle_lt_trans; [exact Y1|]. replace (q*T*w) with (w*q*T) by ring. apply Rmult_lt_compat_r; auto. }
  assert (B0: Rabs (own 0%nat)<1*T) by (eapply X; [exact A0|lra]). assert (B1: Rabs (own 1%nat)<1*T) by (eapply X; [exact A1|lra]). assert (B2: Rabs (own 2%nat)<s1*T) by (eapply X; [exact A2|lra]). assert (B3: Rabs (own 3%nat)<s1*T) by (eapply X; [exact A3|lra]).
  assert (m<T) by (unfold m; apply Rmax_lub_lt; lra). assert (b<s1*T) by (unfold b; apply Rmax_lub_lt; lra). assert (b/s1<T). { apply Rmult_lt_reg_r with s1. lra. unfold Rdiv. rewrite Rmult_assoc,Rinv_l by lra. lra. } assert (T<T) by (unfold T at 1; apply Rmax_lub_lt; lra). lra. }
 split; [lra|]. assert (s1*T<=s1*mu) by (apply Rmult_le_compat_l; lra). split; lra. Qed.
Theorem cone_b : Rabs (oth 2%nat)<=e2 (sg c)*Rmax (Rabs (own 0%nat)) (Rabs (own 1%nat)) -> Rabs (oth 3%nat)<=e2 (sg c)*Rmax (Rabs (own 0%nat)) (Rabs (own 1%nat)) -> Rabs (oth 0%nat)<=e2 (ka c')*Rabs (oth 1%nat) ->
 Rabs (own 0%nat)<=e2 (ka c)*Rabs (own 1%nat) /\ (oth 1%nat<>0 -> 0<own 1%nat*oth 1%nat).
Proof. intros H2 H3 H0. destruct (cone_a H2 H3) as (A1&A2&A3). destruct conds as [(K1&K2&K3&K4) Q]. cbv zeta in Q. destruct Q as (_&_&_&_&L4). pose proof wpos as W. pose proof (e2_pos _ K1) as E1. pose proof (e2_pos _ K2) as E2'. pose proof (e2_pos _ K3) as E3. pose proof (e2_pos _ K4) as E4.
 set (v:=Rabs (oth 1%nat)) in *. assert (V0: 0<=v) by apply Rabs_pos. assert (Mv: Rmax (Rabs (oth 0%nat)) v = v). { apply Rmax_right. eapply Rle_trans; [exact H0|]. rewrite <- (Rmult_1_l v) at 2. apply Rmult_le_compat_r; lra. } fold v in A1,A2,A3. rewrite Mv in A1,A2,A3.
 pose proof (Rmax_l (Rabs (own 0%nat)) (Rabs (own 1%nat))) as R0. pose proof (Rmax_r (Rabs (own 0%nat)) (Rabs (own 1%nat))) as R1. set (m:=Rmax (Rabs (own 0%nat)) (Rabs (own 1%nat))) in *. set (s0:=e2 (sg c)) in *. set (s1:=e2 (sg c')) in *. set (k1:=e2 (ka c')) in *.
 assert (P0: 0<=s0*v) by (apply Rmult_le_pos; lra). assert (P1: 0<=s1*v) by (apply Rmult_le_pos; lra). assert (P2': 0<=k1*v) by (apply Rmult_le_pos; lra). assert (P3: s0*m<=s0*v) by (apply Rmult_le_compat_l; lra).
 set (kk0:=IZR (zz (U 0%nat 0%nat))+IZR (zz (U 0%nat 1%nat))+(IZR (zz (U 0%nat 2%nat))+IZR (zz (U 0%nat 3%nat)))*s1+IZR (zz (O 0%nat 0%nat))*k1+IZR (zz (O 0%nat 1%nat))+(IZR (zz (O 0%nat 2%nat))+IZR (zz (O 0%nat 3%nat)))*s0) in *.
 set (kk1:=IZR (zz (U 1%nat 0%nat))+IZR (zz (U 1%nat 1%nat))+(IZR (zz (U 1%nat 2%nat))+IZR (zz (U 1%nat 3%nat)))*s1+IZR (zz (O 1%nat 0%nat))*k1+0+(IZR (zz (O 1%nat 2%nat))+IZR (zz (O 1%nat 3%nat)))*s0) in *.
 assert (B0: Rabs (own 0%nat)*w<=kk0*v). { eapply Rle_trans. apply (maj 0%nat v (s1*v) (k1*v) v (s0*v)); try assumption; try lra; try lia; try (now apply Rle_refl). unfold kk0. right. ring. }
 (* la partie principale de own 1 *)
 assert (B1: Rabs (own 1%nat+t 1%nat 1%nat*oth 1%nat)*w<=kk1*v). { rewrite (REL 1%nat ltac:(lia)) at 1. replace (s 1%nat 0%nat*own 0%nat+s 1%nat 1%nat*own 1%nat+s 1%nat 2%nat*own 2%nat+s 1%nat 3%nat*own 3%nat-(t 1%nat 0%nat*oth 0%nat+t 1%nat 1%nat*oth 1%nat+t 1%nat 2%nat*oth 2%nat+t 1%nat 3%nat*oth 3%nat)+t 1%nat 1%nat*oth 1%nat) with (s 1%nat 0%nat*own 0%nat+s 1%nat 1%nat*own 1%nat+s 1%nat 2%nat*own 2%nat+s 1%nat 3%nat*own 3%nat-(t 1%nat 0%nat*oth 0%nat+0+t 1%nat 2%nat*oth 2%nat+t 1%nat 3%nat*oth 3%nat)) by ring.
  assert (H1: (1<4)%nat) by lia. assert (z0: Rabs (own 0%nat)<=v) by lra. pose proof (prodm _ _ _ v (HU 1%nat 0%nat H1 ltac:(lia)) z0 V0). assert (z1: Rabs (own 1%nat)<=v) by lra. pose proof (prodm _ _ _ v (HU 1%nat 1%nat H1 ltac:(lia)) z1 V0). assert (z2: Rabs (own 2%nat)<=(s1*v)) by lra. pose proof (prodm _ _ _ (s1*v) (HU 1%nat 2%nat H1 ltac:(lia)) z2 P1). assert (z3: Rabs (own 3%nat)<=(s1*v)) by lra. pose proof (prodm _ _ _ (s1*v) (HU 1%nat 3%nat H1 ltac:(lia)) z3 P1).
  pose proof (prodm _ _ _ (k1*v) (HO 1%nat 0%nat H1 ltac:(lia)) H0 P2'). assert (y2: Rabs (oth 2%nat)<=s0*v) by lra. pose proof (prodm _ _ _ (s0*v) (HO 1%nat 2%nat H1 ltac:(lia)) y2 P0). assert (y3: Rabs (oth 3%nat)<=s0*v) by lra. pose proof (prodm _ _ _ (s0*v) (HO 1%nat 3%nat H1 ltac:(lia)) y3 P0).
  eapply Rle_trans. apply Rmult_le_compat_r. lra. apply tri8. rewrite Rabs_R0. unfold kk1. lra. }
 assert (LL: IZR (zz L)*v<=Rabs (t 1%nat 1%nat*oth 1%nat)*w). { rewrite Rabs_mult. fold v. replace (Rabs (t 1%nat 1%nat)*v*w) with ((Rabs (t 1%nat 1%nat)*w)*v) by ring. apply Rmult_le_compat_r; auto. eapply Rle_trans; [exact HL|]. apply Rmult_le_compat_r. lra. rewrite <- Rabs_Ropp. apply Rle_abs. }
 assert (B2: (IZR (zz L)-kk1)*v<=Rabs (own 1%nat)*w). { pose proof (Rabs_triang_inv (t 1%nat 1%nat*oth 1%nat) (own 1%nat+t 1%nat 1%nat*oth 1%nat)) as TI. replace (t 1%nat 1%nat*oth 1%nat-(own 1%nat+t 1%nat 1%nat*oth 1%nat)) with (-own 1%nat) in TI by ring. rewrite Rabs_Ropp in TI. apply Rmult_le_compat_r with (r:=w) in TI; [|lra]. lra. }
 assert (KP: 0<=kk0). { unfold kk0. assert (forall k, (k<4)%nat -> 0<=IZR (zz (U 0%nat k))) by (intros k Hk; apply IZR_le,Upos; lia). assert (forall k, (k<4)%nat -> 0<=IZR (zz (O 0%nat k))) by (intros k Hk; apply IZR_le,Opos; lia). pose proof (H 0%nat ltac:(lia)). pose proof (H 1%nat ltac:(lia)). pose proof (H 2%nat ltac:(lia)). pose proof (H 3%nat ltac:(lia)). pose proof (H1 0%nat ltac:(lia)). pose proof (H1 1%nat ltac:(lia)). pose proof (H1 2%nat ltac:(lia)). pose proof (H1 3%nat ltac:(lia)).
  assert (0<=(IZR (zz (U 0%nat 2%nat))+IZR (zz (U 0%nat 3%nat)))*s1) by (apply Rmult_le_pos; lra). assert (0<=IZR (zz (O 0%nat 0%nat))*k1) by (apply Rmult_le_pos; lra). assert (0<=(IZR (zz (O 0%nat 2%nat))+IZR (zz (O 0%nat 3%nat)))*s0) by (apply Rmult_le_pos; lra). lra. }
 split.
 - apply Rmult_le_reg_r with w; auto. eapply Rle_trans; [exact B0|]. replace (e2 (ka c)*Rabs (own 1%nat)*w) with (e2 (ka c)*(Rabs (own 1%nat)*w)) by ring. eapply Rle_trans; [|apply Rmult_le_compat_l; [lra|exact B2]]. rewrite <- Rmult_assoc. apply Rmult_le_compat_r; lra.
 - intro NZ. assert (V1: 0<v) by (now apply Rabs_pos_lt). assert (D0: 0<IZR (zz L)-kk1). { apply Rnot_le_lt. intro N. assert (e2 (ka c)*(IZR (zz L)-kk1)<=0). { rewrite <- (Rmult_0_r (e2 (ka c))). apply Rmult_le_compat_l; lra. } lra. }
   (* own1*oth1*w >= (L-kk1) v^2 *)
   assert (E: own 1%nat*oth 1%nat*w = (-t 1%nat 1%nat*w)*(oth 1%nat*oth 1%nat)+(own 1%nat+t 1%nat 1%nat*oth 1%nat)*oth 1%nat*w) by ring. assert (Q1: IZR (zz L)*(v*v)<=(-t 1%nat 1%nat*w)*(oth 1%nat*oth 1%nat)). { unfold v. rewrite <- Rabs_mult,(Rabs_pos_eq (oth 1%nat*oth 1%nat)) by nra. apply Rmult_le_compat_r. nra. exact HL. }
   assert (Q2: -(kk1*v*v)<=(own 1%nat+t 1%nat 1%nat*oth 1%nat)*oth 1%nat*w). { assert (Rabs ((own 1%nat+t 1%nat 1%nat*oth 1%nat)*oth 1%nat*w)<=kk1*v*v). { rewrite !Rabs_mult,(Rabs_pos_eq w) by lra. fold v. replace (Rabs (own 1%nat+t 1%nat 1%nat*oth 1%nat)*v*w) with (Rabs (own 1%nat+t 1%nat 1%nat*oth 1%nat)*w*v) by ring. apply Rmult_le_compat_r; auto. } apply Rabs_le_between in H. lra. }
   assert (Q3: 0<(IZR (zz L)-kk1)*(v*v)) by (apply Rmult_lt_0_compat; [auto|nra]). apply Rmult_lt_reg_r with w; auto. rewrite Rmult_0_l,E. nra. Qed.
End Gen.
