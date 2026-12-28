(* Une demi-orbite : du depart (parametre X, petit) a la section d'arrivee, morceau de trajectoire borne, de duree minoree. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool FunctionalExtensionality. From Bignums Require Import BigN BigZ. From Coquelicot Require Import Coquelicot.
Require Import Num Gen1 Gen2 Gen3 Gen4 Gen5 Prog2 Pas2 Boule2 Champ2 Flot2 Flot3 Mat2 Chaine2 Pasok2 Long2 Orb2 Geo2 Nomb2 Exist2 Dep2 Etats2 Inv2 Rel2 Prog3 Jets Jets2 Champ3 Isq Struc Pas3 Pas3a Pas3b Pas3ok Chaine3 Fin3 Serie Alg Subst Subst2 An Germ FlotA FlotB Racine Arr Arr2 Arr3 Depart3 Vol Temps Carte4 Carte5 Simi Semb Zero Arcm. Import ListNotations. Open Scope R_scope.
Section C.
Variables (Q:R->vec)(T:R)(p pT:vec). Hypothesis O : orbite etat_0 Q T p pT. Hypothesis Ap : 0<a1f (full pT).
Variables (r:R)(z:vec->R->vec)(y:vec->vec)(w:vec->R->vec)(b:vec->vec)(eta e':R).
Hypotheses (r0:0<r)(e0:0<eta)(e1:0<e')(Hy:forall i, (i<11)%nat -> An (fun X => y X i))(Hy0:forall i, (i<11)%nat -> y z0 i = full pT i)(Hb:forall i, (i<13)%nat -> An (fun X => b X i))(Hb0:forall i, (i<13)%nat -> b z0 i = bas pT i).
Hypothesis H : forall X, bv X r -> (solB (z X) (-eta) (T+eta) /\ (forall i, (i<11)%nat -> z X 0 i = full (st p X) i) /\ (forall i, (i<11)%nat -> z X T i = y X i) /\ forall u i, 0<=u<=T -> (i<11)%nat -> Rabs (z X u i-Q u i)<=1) /\
  (forall t, -e'<t<31/32+e' -> forall i, (i<13)%nat -> is_derive (fun t => w X t i) t (cfin (w X t) i)) /\ (forall i, (i<13)%nat -> w X 0 i = wi (y X) i) /\ (forall i, (i<13)%nat -> w X (31/32) i = b X i) /\ (forall u i, 0<=u<=31/32 -> (i<13)%nat -> Rabs (w X u i-bas pT i)<=1).
Lemma An_pet f c : An f -> f z0 = c -> forall e, 0<e -> exists s, 0<s /\ forall X, bv X s -> Rabs (f X-c)<=e.
Proof. intros A <- e He. destruct (An_cont f e A He) as [s [s0 B]]. exists s. split; auto. Qed.
Theorem demi : exists s M dl, 0<s /\ 0<=M /\ 0<dl /\ forall X, bv X s -> exists D, dl<=D /\ Arcm M D (full (st p X)) (b X) /\ bonG (b X) /\ sgf (b X) = 0 /\ Lq (b X) = 0 /\ net (st p X).
Proof. pose proof (oT0 _ _ _ _ _ O) as T0. destruct (net_loc Q T p pT O) as [rn [rn0 HN]].
 destruct (majn 11 (fun t i _ => Q t i) 0 T (Rlt_le _ _ T0)) as [MQ [mq HQ]]. { intros t i s Ht Hi. apply (ex_derive_continuous (V:=R_NormedModule) (fun t => Q t i)). eexists. exact (oS _ _ _ _ _ O (-1) (T+1) t ltac:(lra) i Hi). }
 destruct (majb (bas pT) 13) as [Mb [mb Hbb]]. set (Kb := Mb+1).
 assert (Asg: An (fun X => sgf (y X))) by (unfold sgf; apply An_plus; apply An_mult; apply Hy; lia).
 assert (Zsg: sgf (y z0) = 0). { unfold sgf. rewrite !Hy0 by lia. rewrite !full_lt by lia. rewrite (oRT _ _ _ _ _ O 6%nat),(oRT _ _ _ _ _ O 7%nat) by lia. ring. }
 assert (Aa: An (fun X => a1f (y X))). { unfold a1f. apply An_plus; [apply An_plus; apply An_mult; apply Hy; lia|apply An_plus; apply An_mult; try (apply Hy; lia); apply An_F; auto; lia]. }
 assert (Za: a1f (y z0) = a1f (full pT)) by (apply a1f_ext; exact Hy0).
 set (ep := Rmin (eta/2) (T/2)/(2*Kb+2)). assert (Kp: 0<2*Kb+2) by (unfold Kb; lra). assert (mp: 0<Rmin (eta/2) (T/2)) by (apply Rmin_glb_lt; lra). assert (epp: 0<ep) by (unfold ep; apply Rdiv_lt_0_compat; auto).
 destruct (An_pet _ 0 Asg Zsg ep epp) as [s1 [s1p B1]]. destruct (An_pet _ (a1f (full pT)) Aa Za (a1f (full pT)/2) ltac:(lra)) as [s2 [s2p B2]].
 set (s := Rmin (Rmin r rn) (Rmin s1 s2)). assert (ls: s<=r /\ s<=rn /\ s<=s1 /\ s<=s2). { unfold s. pose proof (Rmin_l (Rmin r rn) (Rmin s1 s2)). pose proof (Rmin_r (Rmin r rn) (Rmin s1 s2)). pose proof (Rmin_l r rn). pose proof (Rmin_r r rn). pose proof (Rmin_l s1 s2). pose proof (Rmin_r s1 s2). repeat split; lra. }
 assert (sp: 0<s) by (unfold s; repeat apply Rmin_glb_lt; auto). destruct ls as [l1 [l2 [l3 l4]]]. exists s,(MQ+Mb+2),(T/2). split; auto. split. lra. split. lra. intros X BX.
 assert (BB: forall u, s<=u -> bv X u) by (intros u Hu; now apply (bv_le X s)). destruct (H X (BB r l1)) as [[S1 [S2 [S3 S4]]] [K1 [K2 [K3 K4]]]]. specialize (B1 X (BB _ l3)). specialize (B2 X (BB _ l4)). specialize (HN X (BB _ l2)). rewrite Rminus_0_r in B1.
 assert (P0: 0<a1f (y X)) by (apply Rabs_le_between in B2; lra).
 assert (W0: forall i, (i<11)%nat -> w X 0 i = z X T i). { intros i Hi. rewrite K2,S3 by lia. now apply wi_lt. }
 assert (KK: forall s, 0<=s<=31/32 -> Rabs (w X s 11%nat)<=Kb). { intros u Hu. pose proof (K4 u 11%nat Hu ltac:(lia)) as h. pose proof (Hbb 11%nat ltac:(lia)). replace (w X u 11%nat) with ((w X u 11%nat-bas pT 11%nat)+bas pT 11%nat) by ring. eapply Rle_trans; [apply Rabs_triang|]. unfold Kb. lra. }
 assert (W12: Rabs (w X 0 12%nat)*Kb<=Rmin (eta/2) (T/2)). { rewrite K2 by lia. unfold wi. cbn [Nat.ltb Nat.leb Nat.eqb]. replace (32*sgf (y X)/31) with (32/31*sgf (y X)) by field. rewrite Rabs_mult,(Rabs_right (32/31)) by lra. apply Rle_trans with (2*ep*Kb). apply Rmult_le_compat_r. unfold Kb; lra. pose proof (Rabs_pos (sgf (y X))). lra. unfold ep. apply Rle_trans with (Rmin (eta/2) (T/2)*((2*Kb)/(2*Kb+2))). right. field. lra. rewrite <- (Rmult_1_r (Rmin (eta/2) (T/2))) at 2. apply Rmult_le_compat_l. lra. apply Rmult_le_reg_r with (2*Kb+2); auto. unfold Rdiv. rewrite Rmult_assoc,Rinv_l by lra. lra. }
 pose proof (Rmin_l (eta/2) (T/2)) as m1. pose proof (Rmin_r (eta/2) (T/2)) as m2. assert (HA: Rabs (w X 0 12%nat)*Kb<eta) by lra.
 pose proof (arr_tout (z X) T eta (w X) e' Kb (Rlt_le _ _ T0) e1 S1 K1 W0 KK HA) as AT. set (thX := th (w X)) in *. set (tau := thX (31/32)).
 assert (tb: forall s, 0<=s<=31/32 -> Rabs (thX s)<=Rmin (eta/2) (T/2)). { intros u Hu. eapply Rle_trans; [|exact W12]. unfold thX,th. set (MM := Rabs (w X 0 12%nat)*Kb). assert (M0: 0<=MM) by (apply Rmult_le_pos; [apply Rabs_pos|unfold Kb; lra]). eapply Rle_trans; [apply (abs_RInt_le_const (gv (w X)) 0 u MM); [lra|exists (thX u); apply (th_i (w X) e' e1 K1); lra|]|]. intros t Ht. unfold gv. rewrite Rabs_Ropp,Rabs_mult. apply Rmult_le_compat_l. apply Rabs_pos. apply KK. lra. rewrite Rminus_0_r. rewrite <- (Rmult_1_l MM) at 2. apply Rmult_le_compat_r; lra. }
 pose proof (tb (31/32) ltac:(lra)) as tbt. fold tau in tbt. apply Rabs_le_between in tbt. assert (Dp: T/2<=T+tau) by lra. exists (T+tau). split; auto.
 assert (Eb: forall i, (i<11)%nat -> z X (T+tau) i = b X i). { intros i Hi. rewrite <- K3 by lia. symmetry. apply AT; auto. lra. }
 assert (NB: bonG (z X 0)). { destruct (full_bon _ HN) as [b1 [b2 b3]]. unfold bonG,r3,r2,r1,X1,Y1 in *. rewrite !S2 by lia. auto. }
 assert (NF: bonG (b X)). { pose proof (bon_flot (z X) (-eta) (T+eta) 0 S1 ltac:(lra) NB (T+tau) ltac:(lra)) as [b1 [b2 b3]]. unfold bonG,r3,r2,r1,X1,Y1 in *. rewrite <- !Eb by lia. auto. }
 split; [|split; [exact NF|split; [|split; [|exact HN]]]].
 - split. lra. exists (z X),(eta/2). split. lra. split. eapply solB_inc; [| |exact S1]; lra. split; auto. split; auto. intros t i Ht Hi. destruct (Rle_dec t T) as [l|l].
  + pose proof (S4 t i ltac:(lra) Hi) as h. pose proof (HQ t ltac:(lra) i false Hi) as h2. cbv beta in h2. replace (z X t i) with ((z X t i-Q t i)+Q t i) by ring. eapply Rle_trans; [apply Rabs_triang|]. lra.
  + assert (IV: exists u, 0<=u<=31/32 /\ thX u = t-T). { assert (Z0: thX 0 = 0) by (unfold thX; apply (th_0 (w X))). destruct (Req_dec t (T+tau)) as [Et|Et]. exists (31/32). split. lra. fold tau. lra.
     destruct (Ranalysis5.IVT_interv (fun u => thX u-(t-T)) 0 (31/32)) as [u [Hu Eu]]. intros x Hx. apply continuity_pt_filterlim. eapply (cont_der (fun u => thX u-(t-T))). apply (dsub thX (fun _ => t-T)); [apply (th_d (w X) e' e1 K1); cbv beta; lra|apply dcst]. lra. rewrite Z0. lra. fold tau. lra. exists u. split; auto. lra. }
    destruct IV as [u [Hu Eu]]. pose proof (AT u Hu i Hi) as E. rewrite Eu in E. replace (T+(t-T)) with t in E by ring. rewrite <- E. pose proof (K4 u i Hu ltac:(lia)) as h. pose proof (Hbb i ltac:(lia)). replace (w X u i) with ((w X u i-bas pT i)+bas pT i) by ring. eapply Rle_trans; [apply Rabs_triang|]. lra.
 - pose proof (sg_fin (w X) (y X) e' e1 K1 K2 P0) as Z. unfold sgf in *. rewrite !K3 in Z by lia. exact Z.
 - assert (E: Lq (b X) = Lq (z X (T+tau))) by (unfold Lq,X1,Y1,U1,V1; rewrite !Eb by lia; reflexivity). rewrite E. rewrite (Lq_cst (z X) _ _ S1 (T+tau) 0) by lra. transitivity (Lq (st p X)). unfold Lq,X1,Y1,U1,V1. rewrite !S2 by lia. rewrite !full_lt by lia. reflexivity. unfold st. apply dep_L. Qed.
End C.
