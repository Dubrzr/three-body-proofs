(* Resultat XXXV. Un vol sans arret reste loin de l'arret et loin de toute collision, avec les memes marges pour tous les vols qui partent d'un etat voisin. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool FunctionalExtensionality Ranalysis5. From Coquelicot Require Import Coquelicot.
Require Import Suite Flot Arc Bouts Sym Ballet Code6 Depart6 Vol6 Appli6 Norm6 Forme6 Unic6 Vols6 Glob6 Point6 Real9 Repos9 Miroir10 Boucle10 Reseau10 Proche38 Voisin38.
Import ListNotations. Open Scope R_scope.
(* energie cinetique au moins k, chaque distance entre 1/C et C *)
Definition surv (k C:R) (y:etat) := k<=Cin y /\ forall p, /C<=y p CG<=C.
Lemma surv_mono k C k' C' y : k'<=k -> C<=C' -> 0<C -> surv k C y -> surv k' C' y.
Proof. intros Hk HC C0 [a b]. split. lra. intro p. specialize (b p). assert (/C'<=/C) by (apply Rinv_le_contravar; lra). lra. Qed.
Lemma ctn_c (Q:R->etat) p c t : (forall A B, sol 1 Q A B) -> continuous (fun t => Q t p c) t.
Proof. intro H. apply (ex_derive_continuous (fun t => Q t p c)). eexists. apply (H (t-1) (t+1) t). lra. Qed.
Lemma ctn_aire (Q:R->etat) t : (forall A B, sol 1 Q A B) -> continuous (fun t => aire (Q t)) t.
Proof. intro H. apply (ex_derive_continuous (fun t => aire (Q t))). eexists. apply (d_aire_t Q (t-1) (t+1)). apply H. lra. Qed.
Lemma ctn_carre (f:R->R) t : continuous f t -> continuous (fun t => f t^2) t.
Proof. intro H. apply (continuous_ext (fun t => f t*f t)). intro x. simpl. ring. now apply (continuous_mult f f t). Qed.
Lemma ctn_Cin (Q:R->etat) t : (forall A B, sol 1 Q A B) -> continuous (fun t => Cin (Q t)) t.
Proof. intro H. unfold Cin,Rdiv. assert (S: forall p c, continuous (fun t => Q t p c^2) t) by (intros; now apply (ctn_carre (fun t => Q t p c)),ctn_c). apply (continuous_mult (fun t => Q t A3 CU^2+Q t A3 CV^2+(Q t A2 CU^2+Q t A2 CV^2)+(Q t A1 CU^2+Q t A1 CV^2)) (fun _ => /6) t); [|apply continuous_const].
 apply (continuous_plus (fun t => Q t A3 CU^2+Q t A3 CV^2+(Q t A2 CU^2+Q t A2 CV^2)) (fun t => Q t A1 CU^2+Q t A1 CV^2) t). apply (continuous_plus (fun t => Q t A3 CU^2+Q t A3 CV^2) (fun t => Q t A2 CU^2+Q t A2 CV^2) t). apply (continuous_plus (fun t => Q t A3 CU^2) (fun t => Q t A3 CV^2) t); apply S. apply (continuous_plus (fun t => Q t A2 CU^2) (fun t => Q t A2 CV^2) t); apply S. apply (continuous_plus (fun t => Q t A1 CU^2) (fun t => Q t A1 CV^2) t); apply S. Qed.
Lemma mini (f:R->R) a b : a<=b -> (forall t, continuous f t) -> (forall t, 0<f t) -> exists m, 0<m /\ forall t, a<=t<=b -> m<=f t.
Proof. intros ab C P. destruct (continuity_ab_min f a b ab) as [m [Hm Im]]. intros c _. apply continuity_pt_filterlim. apply C. exists (f m). split. apply P. exact Hm. Qed.
(* tant qu'il n'y a pas d'alignement l'aire garde son signe *)
Lemma aire_neg Q w T : (forall A B, sol 1 Q A B) -> Q 0 = S6 w -> sain w -> 0<T -> (forall t, 0<t<T -> aire (Q t)<>0) -> forall t, 0<t<T -> aire (Q t)<0.
Proof. intros S E W T0 N t Ht. assert (D: is_derive (fun t => aire (Q t)) 0 (daire (S6 w))) by (rewrite <- E; apply (d_aire_t Q (-1) 1); [apply S|lra]). assert (D0: daire (S6 w)<0) by (apply daire_S6; apply W). assert (Z0: aire (Q 0) = 0) by (rewrite E; apply (typ_S6 w); apply W).
 destruct (Rlt_dec (aire (Q t)) 0) as [|P0]; auto. exfalso. pose proof (N t Ht) as Nt. assert (P: 0<aire (Q t)) by lra. clear P0 Nt.
 assert (X: exists s, 0<s<t /\ aire (Q s)<0).
 { apply is_derive_Reals in D. destruct (D (-daire (S6 w)/2) ltac:(lra)) as [d Hd]. set (s := Rmin (d/2) (t/2)). pose proof (cond_pos d). assert (Hs: 0<s /\ s<d /\ s<t) by (unfold s,Rmin; destruct (Rle_dec (d/2) (t/2)); lra). exists s. split. lra. specialize (Hd s ltac:(lra) ltac:(rewrite Rabs_right; lra)). rewrite Rplus_0_l,Z0,Rminus_0_r in Hd. apply Rabs_def2 in Hd.
   assert (Q1: aire (Q s)/s<0) by lra. apply (Rmult_lt_compat_r s) in Q1; [|lra]. unfold Rdiv in Q1. rewrite Rmult_assoc,Rinv_l in Q1 by lra. lra. }
 destruct X as [s [Hs Ls]]. destruct (IVT_gen (fun t => aire (Q t)) s t 0) as [x [Hx Ex]]. intro x. apply continuity_pt_filterlim. now apply (ctn_aire Q). unfold Rmin,Rmax. destruct (Rle_dec (aire (Q s)) (aire (Q t))); lra. unfold Rmin,Rmax in Hx. destruct (Rle_dec s t); [|lra]. apply (N x); [|exact Ex].
 assert (x<>s) by (intros ->; lra). assert (x<>t) by (intros ->; lra). lra. Qed.
Theorem local (Q:R->etat) (w:v4) (T2:R) : (forall A B, sol 1 Q A B) -> Q 0 = S6 w -> sain w -> 0<T2 -> 0<aire (Q T2) -> (forall t, ~nul (Q t)) ->
 exists de k C, 0<de /\ 0<k /\ 0<C /\ forall w' Q' T', sain w' -> (forall i, Rabs (w' i-w i)<de) -> (forall A B, sol 1 Q' A B) -> Q' 0 = S6 w' -> 0<T' -> (forall t, 0<t<T' -> aire (Q' t)<>0) -> forall t, 0<=t<=T' -> surv k C (Q' t).
Proof. intros S E W T0 P NN. destruct (cont_sol Q (-1) (T2+1) 0 T2 (S _ _) ltac:(lra) ltac:(lra) ltac:(lra)) as [M [M0 HM]].
 assert (CP: forall t, 0<Cin (Q t)). { intro t. pose proof (Cin0 (Q t)). destruct (Req_dec (Cin (Q t)) 0) as [Z|]; [|lra]. exfalso. apply (NN t). apply Cin_nul. lra. }
 destruct (mini (fun t => Cin (Q t)) 0 T2 ltac:(lra) (fun t => ctn_Cin Q t S) CP) as [m [m0 Hm]].
 assert (GG: forall p, exists g, 0<g /\ forall t, 0<=t<=T2 -> g<=Q t p CG). { intro p. apply mini. lra. intro t. now apply ctn_c. intro t. apply (S (t-1) (t+1) t). lra. }
 destruct (GG A3) as [g3 [g30 h3]]. destruct (GG A2) as [g2 [g20 h2]]. destruct (GG A1) as [g1 [g10 h1]]. set (g := Rmin g1 (Rmin g2 g3)). assert (g0: 0<g) by (unfold g; repeat apply Rmin_pos; auto).
 assert (Hg: forall t p, 0<=t<=T2 -> g<=Q t p CG). { intros t p Ht. unfold g. pose proof (Rmin_l g1 (Rmin g2 g3)). pose proof (Rmin_r g1 (Rmin g2 g3)). pose proof (Rmin_l g2 g3). pose proof (Rmin_r g2 g3). specialize (h1 t Ht). specialize (h2 t Ht). specialize (h3 t Ht). destruct p; lra. } clearbody g. clear GG g3 g30 h3 g2 g20 h2 g1 g10 h1.
 set (a := aire (Q T2)) in *. set (L := 2*M+1). assert (L0: 1<=L) by (unfold L; lra). set (e := Rmin 1 (Rmin (m/(2*L)) (Rmin (g/2) (a/(4*L))))).
 assert (He: 0<e /\ e<=1 /\ e*L<=m/2 /\ e<=g/2 /\ 2*(e*L)<=a/2). { assert (a1: 0<m/(2*L)) by (apply Rdiv_lt_0_compat; lra). assert (a2: 0<a/(4*L)) by (apply Rdiv_lt_0_compat; lra). split. unfold e. repeat apply Rmin_pos; lra. assert (E1: e<=1) by apply Rmin_l. assert (E0: e<=Rmin (m/(2*L)) (Rmin (g/2) (a/(4*L)))) by apply Rmin_r. pose proof (Rmin_l (m/(2*L)) (Rmin (g/2) (a/(4*L)))) as E2. pose proof (Rmin_r (m/(2*L)) (Rmin (g/2) (a/(4*L)))) as E3. pose proof (Rmin_l (g/2) (a/(4*L))) as E4. pose proof (Rmin_r (g/2) (a/(4*L))) as E5.
   split; [exact E1|]. split; [|split; [lra|]]. replace (m/2) with (m/(2*L)*L) by (field; lra). apply Rmult_le_compat_r; lra. replace (a/2) with (2*(a/(4*L)*L)) by (field; lra). apply Rmult_le_compat_l. lra. apply Rmult_le_compat_r; lra. }
 clearbody e. destruct He as [e0 [e1 [e2 [e3 e4]]]]. destruct (proche Q (-1) (T2+1) T2 (S _ _) ltac:(lra) ltac:(lra) ltac:(lra) e e0) as [d1 [d10 PR]]. destruct (S6_proche w W d1 d10) as [de [de0 SP]].
 exists de,(m/2),(Rmax (M+1) (2/g)). split; auto. split. lra. split. eapply Rlt_le_trans; [|apply Rmax_l]. lra.
 intros w' Q' T' W' D' S' E' T0' N'. assert (I0: forall p c, Rabs (Q' 0 p c-Q 0 p c)<d1) by (intros; rewrite E,E'; now apply SP).
 assert (TT: T'<=T2). { destruct (Rle_dec T' T2) as [|N]; auto. exfalso. pose proof (aire_neg Q' w' T' S' E' W' T0' N' T2 ltac:(lra)) as A1. pose proof (PR Q' (-1) (T2+1) T2 (S' _ _) ltac:(lra) ltac:(lra) ltac:(lra) I0 T2) as A2.
   assert (A3: Rabs (aire (Q' T2)-aire (Q T2))<=2*(e*(2*M+1))). { apply (aire_d (Q T2) (Q' T2) M e); auto. intros; apply HM; lra. intros p c. left. apply A2. lra. } fold a in A3. fold L in A3. apply Rabs_le_between in A3. lra. }
 intros t Ht. pose proof (fun p c => PR Q' (-1) (T'+1) T' (S' _ _) ltac:(lra) ltac:(lra) ltac:(lra) I0 t p c Ht) as B. split.
 - pose proof (Cin_d (Q t) (Q' t) M e ltac:(intros; apply HM; lra) ltac:(intros p c; left; apply B) e1 M0) as q. fold L in q. apply Rabs_le_between in q. pose proof (Hm t ltac:(lra)). cbv beta in H. lra.
 - intro p. pose proof (Hg t p ltac:(lra)) as q1. pose proof (B p CG) as q2. apply Rabs_def2 in q2. pose proof (HM t p CG ltac:(lra)) as q3. apply Rabs_le_between in q3. pose proof (Rmax_l (M+1) (2/g)) as r1. pose proof (Rmax_r (M+1) (2/g)) as r2. split; [|lra].
   assert (r3: 0<2/g) by (apply Rdiv_lt_0_compat; lra). apply Rle_trans with (/(2/g)). apply Rinv_le_contravar; lra. replace (/(2/g)) with (g/2) by (field; lra). lra. Qed.
