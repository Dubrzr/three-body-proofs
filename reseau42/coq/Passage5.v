(* Les quatre sortes de liens du reseau, ce qu'on calcule pour chacune, et ce que le calcul prouve. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool FunctionalExtensionality. From Bignums Require Import BigZ. From Coquelicot Require Import Coquelicot.
Require Import Num Suite Reste Prog Pentes Calc CalcOk CalcOk2 Cartes Etape Etape2 Etape3 Lien LienOk LienOk2 LienOk3 Controle ControleOk ControleOk2 Cones Cones2 Phys Passage Passage2 Passage3.
Import ListNotations.
Section Code. Local Open Scope bigZ_scope.
Definition tol (c:cst) (tb:etat_t) (j j0 j1 j2 i:nat) := elarg Sc (colk tb j i) (sh (absb (colk tb j0 i)) (ka c)+sh (absb (colk tb j1 i)+absb (colk tb j2 i)) (sg c)).
Definition arme (cW cV:cst) (x:bool) (l:nat*nat) (e t:etat_t) : bool := let w := tol cW t 1 0 2 3 in let v := tol cV t 2 3 1 0 in
 lettre (fst l) (w 3%nat) (w 4%nat) && lettre (snd l) (v 3%nat) (v 4%nat) && (if x then pos_ (moins (mul P Sc (w 3%nat) (v 4%nat)) (mul P Sc (w 4%nat) (v 3%nat))) else true).
Definition prise (kb:BigZ.t) (L:list (list BigZ.t)) (e t:etat_t) : bool := match L with [] => true | _ => let g := kk (gros Sc kb (eC e) (eS e)) in
 forallb (fun c => forallb (fun i => BigZ.leb (BigZ.abs (bm (g (3+i)%nat)-nth i c 0)+be (g (3+i)%nat)) (BigZ.shiftl 1 (P-36))) [0%nat;1%nat;2%nat;3%nat]) L end.
End Code.
Inductive genre := Simple (l:list pas_t) | Fin (l:list (pas_t*list (list BigZ.t))) | Bras (cW cV:cst) (x:bool) (L:list ((cst*cst)*(cst*cst))) (l:list (pas_t*(nat*nat))) | Boucle (l:list (pas_t*code)) (cK:list BigZ.t).
Record maillon := Ma { mI:bool; mW:BigZ.t; mg:genre; mF:repere; mF':repere; mG:list (list BigZ.t) }.
Definition pas_de g := match g with Simple l => l | Fin l => map fst l | Bras _ _ _ _ l => map fst l | Boucle l _ => map fst l end.
Definition duree m := tpsp (pas_de (mg m)) (length (pas_de (mg m))).
Definition conesb SS F' G (L:list ((cst*cst)*(cst*cst))) := forallb (fun q => coneW SS F' G (fst (fst q)) (snd (fst q)) && coneV SS F' G (fst (snd q)) (snd (snd q))) L.
Definition brasb (kb:BigZ.t) I W l L F F' G : bool := let (o,e) := depart kb I W F in let (o',e') := route P Sc kb (carte I) outs l o e in o' && bilan kb e' F' G && conesb (eS e') F' G L.
Definition verifie (kb:BigZ.t) (m:maillon) : bool := let (I,W,g,F,F',G) := m in bienb F && bienb F' && detb G && negb (Nat.eqb (length (pas_de g)) 0) && match g with
 | Simple l => lien kb I W (map (fun p => (p,fun _ _ => true)) l) F F' G
 | Fin l => lien kb I W (map (fun q => (fst q,prise kb (snd q))) l) F F' G
 | Bras cW cV x L l => cpos cW && cpos cV && brasb kb I W (map (fun q => (fst q,arme cW cV x (snd q))) l) L F F' G
 | Boucle l cK => lienK kb I W l cK F F' G end.
Open Scope R_scope.
(* enonces *)
Definition vecW (s:nat->nat->R) (a b d:R) (i:nat) := s 1%nat i+a*s 0%nat i+b*s 2%nat i+d*s 3%nat i.
Definition vecV (s:nat->nat->R) (a b d:R) (i:nat) := s 2%nat i+a*s 3%nat i+b*s 1%nat i+d*s 0%nat i.
Definition armeP (cW cV:cst) (x:bool) (l:nat*nat) (s:nat->nat->R) := forall a b d a' b' d', Rabs a<=e2 (ka cW) -> Rabs b<=e2 (sg cW) -> Rabs d<=e2 (sg cW) -> Rabs a'<=e2 (ka cV) -> Rabs b'<=e2 (sg cV) -> Rabs d'<=e2 (sg cV) ->
 lettreP (fst l) (vecW s a b d 3) (vecW s a b d 4) /\ lettreP (snd l) (vecV s a' b' d' 3) (vecV s a' b' d' 4) /\ (x = true -> 0<vecW s a b d 3*vecV s a' b' d' 4-vecW s a b d 4*vecV s a' b' d' 3).
(* pour un ecart d au depart, del a l'arrivee : cone W dans un sens, cone V dans l'autre *)
Definition coneP2 (F':repere) (L:list ((cst*cst)*(cst*cst))) (s:nat->nat->R) := forall d del, lieP F' s d del -> forall q, In q L -> coneP (fst (fst q)) (snd (fst q)) d del /\ coneP (snd (snd q)) (fst (snd q)) (inv4 del) (inv4 d).
Definition ecartsP kb (f:(nat->R)->R->list R) t (Q:(nat->nat->R)->Prop) := forall x x', boite kb 4 x -> boite kb 4 x' -> exists s, Q s /\ forall i, nth i (f x t) 0-nth i (f x' t) 0 = (x 0%nat-x' 0%nat)*s 0%nat i+(x 1%nat-x' 1%nat)*s 1%nat i+(x 2%nat-x' 2%nat)*s 2%nat i+(x 3%nat-x' 3%nat)*s 3%nat i.
Definition dpris := (Pas 0 0 0 0 0,@nil (list BigZ.t)). Definition dbras := (Pas 0 0 0 0 0,(0,0)%nat).
Definition bon (kb:BigZ.t) (m:maillon) : Prop := let (I,W,g,F,F',G) := m in let T := duree m in let ts := tpsp (pas_de g) in exists f, Passage kb I W T F F' G f /\ match g with
 | Simple _ => True
 | Fin l => forall k c, (k<length l)%nat -> In c (snd (nth k l dpris)) -> forall x, boite kb 4 x -> let z := f x (ts k) in voisin c (nth 3 z 0) (nth 4 z 0) (nth 5 z 0) (nth 6 z 0)
 | Bras cW cV x L l => (forall k, (k<length l)%nat -> forall t, ts k<=t<=ts (S k) -> ecartsP kb f t (armeP cW cV x (snd (nth k l dbras)))) /\ ecartsP kb f T (coneP2 F' L)
 | Boucle l cK => forall X1 Y1 U1 V1, voisin cK X1 Y1 U1 V1 -> exists g, g 0 = etatv I (vr W) X1 Y1 U1 V1 /\ (exists dl, 0<dl /\ forall t, -dl<t<T+dl -> newton I (vr W) g t) /\
     forall k, (k<length l)%nat -> forall t, ts k<=t<=ts (S k) -> forall x, boite kb 4 x -> relation (snd (nth k l dcod)) (f x t) (g t) end.
Section Col.
Variables (kb:BigZ.t) (HK:(0<=zz kb)%Z) (h:(nat->R)->list R) (CC:list bo) (tb:etat_t).
Hypotheses (E:forall j, (j<4)%nat -> forall x x', boite kb 4 x -> boite kb 4 x' -> (forall k, (k<4)%nat -> k<>j -> x k = x' k) -> x j<>x' j -> exists v, Forall2 inb v (nth j (eS tb) []) /\ length v = 9%nat /\ forall i, nth i (h x) 0-nth i (h x') 0 = (x j-x' j)*nth i v 0)(M:forall x x', memes 4 x x' -> h x = h x').
Lemma col1 j x x' : (j<4)%nat -> boite kb 4 x -> boite kb 4 x' -> (forall k, (k<4)%nat -> k<>j -> x k = x' k) -> exists v, length v = 9%nat /\ Forall2 inb v (nth j (eS tb) []) /\ forall i, nth i (h x) 0-nth i (h x') 0 = (x j-x' j)*nth i v 0.
Proof. intros Hj B B' H. pose proof (ro0 kb HK) as R0. destruct (Req_dec (x j) (x' j)) as [Q|Q].
 - destruct (E j Hj (fun k => if Nat.eq_dec k j then rho kb else 0) (fun _ => 0)) as [v [V1 [V2 _]]]. intros k _. destruct (Nat.eq_dec k j); lra. intros k _. lra. intros k _ Hk. destruct (Nat.eq_dec k j); [contradiction|auto]. destruct (Nat.eq_dec j j); [lra|contradiction n; auto].
   exists v. split; [exact V2|]. split; [exact V1|]. intro i. rewrite (M x x'). rewrite Q. ring. intros k Hk. destruct (Nat.eq_dec k j) as [->|N]; auto.
 - destruct (E j Hj x x' B B' H Q) as [v [V1 [V2 V3]]]. exists v. auto. Qed.
Theorem colonnes x x' : boite kb 4 x -> boite kb 4 x' -> exists s:nat->nat->R, dansb tb s /\ forall i, nth i (h x) 0-nth i (h x') 0 = (x 0%nat-x' 0%nat)*s 0%nat i+(x 1%nat-x' 1%nat)*s 1%nat i+(x 2%nat-x' 2%nat)*s 2%nat i+(x 3%nat-x' 3%nat)*s 3%nat i.
Proof. intros B B'. assert (P0: forall j, (j<4)%nat -> exists v, length v = 9%nat /\ Forall2 inb v (nth j (eS tb) []) /\ forall i, nth i (h (mel j x x')) 0-nth i (h (mel (S j) x x')) 0 = (x j-x' j)*nth i v 0).
 { intros j Hj. destruct (col1 j (mel j x x') (mel (S j) x x') Hj (mel_boite kb _ _ _ B B') (mel_boite kb _ _ _ B B')) as [v [V1 [V2 V3]]]. intros k Hk Hn. unfold mel. destruct (Nat.ltb_spec k j),(Nat.ltb_spec k (S j)); auto; lia.
   exists v. split; [exact V1|]. split; [exact V2|]. intro i. rewrite V3. unfold mel. destruct (Nat.ltb_spec j j),(Nat.ltb_spec j (S j)); try lia. reflexivity. }
 destruct (P0 0%nat ltac:(lia)) as [v0 [A0 [B0 C0]]]. destruct (P0 1%nat ltac:(lia)) as [v1 [A1 [B1 C1]]]. destruct (P0 2%nat ltac:(lia)) as [v2 [A2 [B2 C2]]]. destruct (P0 3%nat ltac:(lia)) as [v3 [A3 [B3 C3]]].
 exists (fun j i => nth i (match j with 0%nat => v0 | 1%nat => v1 | 2%nat => v2 | _ => v3 end) 0). split.
 - intros j i Hj Hi. unfold colk. destruct j as [|[|[|[|j]]]]; try lia; now apply F2n.
 - intro i. specialize (C0 i). specialize (C1 i). specialize (C2 i). specialize (C3 i). assert (E0: h (mel 0 x x') = h x) by (apply M; intros k Hk; reflexivity). assert (E4: h (mel 4 x x') = h x') by (apply M; intros k Hk; unfold mel; destruct (Nat.ltb_spec k 4); auto; lia). rewrite E0 in C0. rewrite E4 in C3. lra. Qed.
End Col.
Lemma tol_ok c tb s j j0 j1 j2 i a b d : (1<=zz (ka c)<=65536)%Z -> (1<=zz (sg c)<=65536)%Z -> dansb tb s -> (j<4)%nat -> (j0<4)%nat -> (j1<4)%nat -> (j2<4)%nat -> (i<9)%nat -> Rabs a<=e2 (ka c) -> Rabs b<=e2 (sg c) -> Rabs d<=e2 (sg c) -> inb (s j i+a*s j0 i+b*s j1 i+d*s j2 i) (tol c tb j j0 j1 j2 i).
Proof. intros K1 K2 D Hj H0 H1 H2 Hi Ha Hb Hd. unfold tol. apply (elarg_ok P Sc HS HP) with (s j i). now apply D. pose proof u0 as U. pose proof (absb_ok P Sc HP _ _ (D j0 i H0 Hi)) as A0. pose proof (absb_ok P Sc HP _ _ (D j1 i H1 Hi)) as A1. pose proof (absb_ok P Sc HP _ _ (D j2 i H2 Hi)) as A2. fold u56 in *.
 assert (Z0: forall k, (k<4)%nat -> (0<=zz (absb (colk tb k i)))%Z). { intros k Hk. apply le_IZR. eapply Rle_trans; [|apply (absb_ok P Sc HP _ _ (D k i Hk Hi))]. apply Rmult_le_pos. apply Rabs_pos. apply Rlt_le,u0. }
 rewrite BigZ.spec_add,plus_IZR. pose proof (sh_ok (absb (colk tb j0 i)) (ka c) (Z0 j0 H0) ltac:(lia)) as S0. assert (S1: IZR (zz (absb (colk tb j1 i)+absb (colk tb j2 i))%bigZ)*e2 (sg c)<=IZR (zz (sh (absb (colk tb j1 i)+absb (colk tb j2 i))%bigZ (sg c)))). { apply sh_ok; [|lia]. rewrite BigZ.spec_add. pose proof (Z0 j1 H1). pose proof (Z0 j2 H2). lia. }
 rewrite BigZ.spec_add,plus_IZR in S1. pose proof (e2_pos _ K1) as E1. pose proof (e2_pos _ K2) as E2'.
 replace (s j i+a*s j0 i+b*s j1 i+d*s j2 i-s j i) with (a*s j0 i+(b*s j1 i+d*s j2 i)) by ring.
 assert (T0: Rabs (a*s j0 i)*u56<=IZR (zz (absb (colk tb j0 i)))*e2 (ka c)). { rewrite Rabs_mult. replace (Rabs a*Rabs (s j0 i)*u56) with ((Rabs (s j0 i)*u56)*Rabs a) by ring. apply Rmult_le_compat; auto. apply Rmult_le_pos; [apply Rabs_pos|lra]. apply Rabs_pos. }
 assert (T1: Rabs (b*s j1 i)*u56<=IZR (zz (absb (colk tb j1 i)))*e2 (sg c)). { rewrite Rabs_mult. replace (Rabs b*Rabs (s j1 i)*u56) with ((Rabs (s j1 i)*u56)*Rabs b) by ring. apply Rmult_le_compat; auto. apply Rmult_le_pos; [apply Rabs_pos|lra]. apply Rabs_pos. }
 assert (T2: Rabs (d*s j2 i)*u56<=IZR (zz (absb (colk tb j2 i)))*e2 (sg c)). { rewrite Rabs_mult. replace (Rabs d*Rabs (s j2 i)*u56) with ((Rabs (s j2 i)*u56)*Rabs d) by ring. apply Rmult_le_compat; auto. apply Rmult_le_pos; [apply Rabs_pos|lra]. apply Rabs_pos. }
 pose proof (Rabs_triang (a*s j0 i) (b*s j1 i+d*s j2 i)) as Q1. pose proof (Rabs_triang (b*s j1 i) (d*s j2 i)) as Q2. eapply Rle_trans. apply Rmult_le_compat_r. lra. exact Q1. rewrite Rmult_plus_distr_r. assert (Rabs (b*s j1 i+d*s j2 i)*u56<=(Rabs (b*s j1 i)+Rabs (d*s j2 i))*u56) by (apply Rmult_le_compat_r; lra). lra. Qed.
Lemma arme_ok cW cV x l e tb s : cpos cW = true -> cpos cV = true -> dansb tb s -> arme cW cV x l e tb = true -> armeP cW cV x l s.
Proof. intros CW CV D H a b d a' b' d' Ha Hb Hd Ha' Hb' Hd'. destruct (cpos_ok _ CW) as [W1 W2]. destruct (cpos_ok _ CV) as [V1 V2]. unfold arme in H. cbv zeta in H. apply andb_prop in H. destruct H as [H HX]. apply andb_prop in H. destruct H as [HW HV].
 pose proof (tol_ok cW tb s 1 0 2 3 3 a b d W1 W2 D ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Ha Hb Hd) as w3. pose proof (tol_ok cW tb s 1 0 2 3 4 a b d W1 W2 D ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Ha Hb Hd) as w4.
 pose proof (tol_ok cV tb s 2 3 1 0 3 a' b' d' V1 V2 D ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Ha' Hb' Hd') as v3. pose proof (tol_ok cV tb s 2 3 1 0 4 a' b' d' V1 V2 D ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Ha' Hb' Hd') as v4.
 split; [|split]. eapply lettre_ok; eauto. eapply lettre_ok; eauto. intros ->. eapply (pos_ok); [|exact HX]. apply moins_ok; apply (mul_ok P Sc HS HP); auto. Qed.
