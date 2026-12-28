(* Les dernieres conditions, ramenees a des calculs : la vitesse d'arrivee, la position d'arrivee, les vingt resultats. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool FunctionalExtensionality. From Bignums Require Import BigN BigZ. From Coquelicot Require Import Coquelicot.
Require Import Num Gen1 Gen2 Gen3 Gen4 Gen5 Prog2 Pas2 Boule2 Champ2 Flot2 Flot3 Mat2 Chaine2 Pasok2 Long2 Orb2 Geo2 Nomb2 Exist2 Dep2 Etats2 Inv2 Rel2 Prog3 Jets Jets2 Champ3 Isq Struc Pas3 Pas3a Pas3b Pas3ok Chaine3 Verif3 Fin3 NormB Juge Arr Arr2 Arr3 Depart3 Carte4 Carte5 Carte6 Enonce Fin37. Import ListNotations. Open Scope R_scope.
Definition ndb (s:etat2) : bool := match complet (boite s) with Some X => Nat.eqb (length (boite s)) 8 && posb (plus Sc (ex (BigZ.shiftl (BigZ.of_Z 23) P)) (fab Sc 15 (mul P Sc (dot P Sc [nb 0 X;nb 1 X] [nb 2 X;nb 3 X]) (mul P Sc (nb 9 X) (nb 9 X))))) | None => false end.
Definition resB (N K:nat) (s:etat2) (L:list dirv) : list (option (list bo)) := map (fin3 N K s) L.
Definition BB (R_:list (option (list bo))) : list (list bo) := map (fun o => match o with Some l => l | None => [] end) R_.
Definition tousS (R_:list (option (list bo))) : bool := Nat.eqb (length R_) 20 && forallb (fun o => match o with Some _ => true | None => false end) R_.
Lemma resB_ok N K s L : tousS (resB N K s L) = true -> forall m, (m<20)%nat -> fin3 N K s (nth m L D0) = Some (nth m (BB (resB N K s L)) []).
Proof. unfold tousS. rewrite andb_true_iff,Nat.eqb_eq,forallb_forall. intros [LL H] m Hm. unfold resB in LL. rewrite map_length in LL. set (d := fun o:option (list bo) => match o with Some l => l | None => [] end).
 assert (E1: nth m (BB (resB N K s L)) [] = d (nth m (resB N K s L) None)) by exact (map_nth d (resB N K s L) None m).
 assert (E2: nth m (resB N K s L) None = fin3 N K s (nth m L D0)). { unfold resB. rewrite (nth_indep _ None (fin3 N K s D0)) by (rewrite map_length; lia). apply map_nth. }
 rewrite E1,E2. assert (I: In (nth m (resB N K s L) None) (resB N K s L)) by (apply nth_In; unfold resB; rewrite map_length; lia). specialize (H _ I). rewrite E2 in H. destruct (fin3 N K s (nth m L D0)) as [l|]; [reflexivity|discriminate]. Qed.
Section D.
Variables (Q:R->vec)(T:R)(p pT:vec)(sF:etat2). Hypotheses (O:orbite etat_0 Q T p pT)(HTl:T = duree lpas)(HM:mene etat_0 sF lpas).
Lemma pT_f : (forall i, (i<8)%nat -> pT i = flot lpas p i) /\ net (flot lpas p) /\ dedans sF (flot lpas p) /\ dedans etat_0 p.
Proof. pose proof (ded0 p (opos _ _ _ _ _ O)) as Dp. destruct HM as [M1 _]. destruct (M1 p Dp) as [_ [Nx [AR [Dx _]]]]. split; auto. destruct (arcB_sol _ _ _ AR) as [f [e [e0 [T0 [Sf [F0 FT]]]]]]. rewrite <- HTl in *. intros i Hi.
 pose proof (oS _ _ _ _ _ O (-e) (T+e)) as SQ. pose proof (uniB f Q (-e) (T+e) 0 Sf SQ ltac:(lra) ltac:(intros k Hk; rewrite F0 by auto; symmetry; now apply (Rel2.o0 _ _ _ _ _ O)) T ltac:(lra) i ltac:(lia)) as U. rewrite FT in U by lia. rewrite (oT _ _ _ _ _ O) in U by lia. rewrite !full_lt in U by auto. now symmetry. Qed.
Lemma full_f i : (i<11)%nat -> full pT i = full (flot lpas p) i. Proof. intro Hi. apply full_ext; auto. apply pT_f. Qed.
Hypothesis W : wf sF.
Lemma nd_ok : ndb sF = true -> 23-15*out (full pT) 0%nat<>0.
Proof. unfold ndb. destruct (complet (boite sF)) as [X|] eqn:E; [|discriminate]. intro H. apply andb_true_iff in H as [L8 H]. apply Nat.eqb_eq in L8. destruct pT_f as [_ [_ [Dx _]]]. set (x := flot lpas p) in *.
 destruct (complet_ok x (boite sF) X) as [_ [_ I]]; auto. intros i Hi. now apply boite_ok.
 assert (P0: 0<IZR 23+IZR 15*((full x 0%nat*full x 2%nat+full x 1%nat*full x 3%nat)*(full x 9%nat*full x 9%nat))). { eapply NormB.pos_ok; [|exact H]. apply b_plus. rewrite <- (q_shl 23). apply ex_ok. apply Pas3a.b_fab. apply b_mul; [apply b_dot2; apply I; lia|apply b_mul; apply I; lia]. }
 unfold out. rewrite !full_f by lia. fold x. lra. Qed.
Lemma ap_ok (L DF:list dirv) (B:list (list bo)) N' K' : L = L20 -> okC etat_0 L lpas sF DF -> (forall m, (m<20)%nat -> fin3 N' K' sF (nth m DF D0) = Some (nth m B [])) -> 0<a1f (full pT).
Proof. intros EL [_ OC] HB. destruct pT_f as [_ [_ [Dx Dp]]]. pose proof (ini_ok etat_0 p 1 0 0 0 wf0 Dp) as I0. cbv zeta in I0. assert (E0: nth 0 L D0 = ini etat_0 (vect [1;0;0;0]%Z)) by (rewrite EL; reflexivity). rewrite <- E0 in I0.
 destruct (OC p 0%nat _ _ _ Dp ltac:(rewrite EL; cbn; lia) I0) as [Y1 [Y2 [Y3 [O' _]]]]. destruct (fin3_ok N' K' sF (nth 0 DF D0) (nth 0 B []) (flot lpas p) Y1 Y2 Y3 W Dx O' (HB 0%nat ltac:(lia))) as [A _]. rewrite (a1f_ext (full pT) (full (flot lpas p))). exact A. exact full_f. Qed.
End D.
Theorem tests (sF:etat2)(DF:list dirv)(N' K':nat) : (exists Q p pT, orbite etat_0 Q (duree lpas) p pT) -> wf sF -> mene etat_0 sF lpas -> okC etat_0 L20 lpas sF DF ->
 ndb sF = true -> tousS (resB N' K' sF DF) = true -> juge (tabV (BB (resB N' K' sF DF))) = true -> the_statement.
Proof. intros [Q [p [pT O]]] W HM HC H1 H2 H3. pose proof (resB_ok N' K' sF DF H2) as HB. apply (la_fin Q (duree lpas) p pT sF DF (BB (resB N' K' sF DF)) N' K'); auto.
 - exact (ap_ok Q (duree lpas) p pT sF O eq_refl HM W L20 DF _ N' K' eq_refl HC HB). - exact (nd_ok Q (duree lpas) p pT sF O eq_refl HM W H1). Qed.
