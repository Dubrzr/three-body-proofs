(* Arcs de trajectoire du mouvement relatif, avec la liste de leurs alignements ; recollement de deux arcs. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Sorted FunctionalExtensionality. From Coq Require Import Ranalysis5. From Coquelicot Require Import Coquelicot.
Require Import SuiteM FlotM.
Import ListNotations. Open Scope R_scope.
(* aire du triangle (signee), sa vitesse, produits scalaires des cotes *)
Definition aire (y:etat) := y A3 CX*y A2 CY-y A3 CY*y A2 CX.
Definition daire (y:etat) := (y A3 CU*y A2 CY+y A3 CX*y A2 CV)-(y A3 CV*y A2 CX+y A3 CY*y A2 CU).
Definition ps (y:etat) p q := y p CX*y q CX+y p CY*y q CY.
(* corps k entre les deux autres : cotes 13 = q1-q3, 12 = q2-q1, 23 = q2-q3 *)
Definition typ (k:nat) (y:etat) := aire y = 0 /\ match k with 1%nat => 0<ps y A3 A2 | 2%nat => ps y A2 A1<0 | 3%nat => ps y A3 A1<0 | _ => False end.
Lemma etat_ext (y z:etat) : (forall p c, y p c = z p c) -> y = z. Proof. intro H. apply functional_extensionality. intro p. apply functional_extensionality. intro c. apply H. Qed.
Lemma colle (f g:R->R) b l : f b = g b -> is_derive f b l -> is_derive g b l -> is_derive (fun t => if Rle_dec t b then f t else g t) b l.
Proof. intros E H K. apply is_derive_Reals in H. apply is_derive_Reals in K. apply is_derive_Reals. intros eps He. destruct (H eps He) as [d1 H1]. destruct (K eps He) as [d2 K1].
 assert (Hd: 0<Rmin d1 d2) by (apply Rmin_pos; [apply d1|apply d2]). exists (mkposreal _ Hd). intros x Hx Hx2. simpl in Hx2. pose proof (Rmin_l d1 d2). pose proof (Rmin_r d1 d2).
 destruct (Rle_dec b b) as [_|n]; [|lra]. destruct (Rle_dec (b+x) b). apply H1; lra. rewrite E. apply K1; lra. Qed.
Section A.
Variable mu:ms.
Definition sol (f:R->etat) (A B:R) := forall t, A<t<B -> bon (f t) /\ forall p c, is_derive (fun t => f t p c) t (champ mu (f t) p c).
Lemma colle_sol f g T A B d : 0<d -> A<T<B -> sol f A (T+d) -> sol g (T-d) B -> f T = g T -> sol (fun t => if Rle_dec t T then f t else g t) A B.
Proof. intros D H Sf Sg E t Ht. destruct (Rtotal_order t T) as [L|[L|L]].
 - destruct (Rle_dec t T) as [_|n]; [|lra]. destruct (Sf t ltac:(lra)) as [h1 h2]. split; auto. intros p c. apply is_derive_ext_loc with (fun t => f t p c); auto. exists (mkposreal (T-t) ltac:(lra)). intros z Hz. apply Rabs_lt_between' in Hz. simpl in Hz. destruct (Rle_dec z T); auto. lra.
 - subst t. destruct (Rle_dec T T) as [_|n]; [|lra]. destruct (Sf T ltac:(lra)) as [h1 h2]. destruct (Sg T ltac:(lra)) as [h3 h4]. split; auto. intros p c.
   apply (is_derive_ext (fun t => if Rle_dec t T then f t p c else g t p c)). intro z. destruct (Rle_dec z T); reflexivity. apply colle; auto. now rewrite E. rewrite E. apply h4.
 - destruct (Rle_dec t T) as [n|_]; [lra|]. destruct (Sg t ltac:(lra)) as [h1 h2]. split; auto. intros p c. apply is_derive_ext_loc with (fun t => g t p c); auto. exists (mkposreal (t-T) ltac:(lra)). intros z Hz. apply Rabs_lt_between' in Hz. simpl in Hz. destruct (Rle_dec z T); auto. lra. Qed.
Lemma sol_dec g A B T : sol g A B -> sol (fun t => g (t-T)) (A+T) (B+T).
Proof. intros H t Ht. destruct (H (t-T) ltac:(lra)) as [h1 h2]. split; auto. intros p c. pose proof (h2 p c) as K. evar_last. apply (is_derive_comp (fun t => g t p c) (fun t => t-T)). exact K. auto_derive. exact I. reflexivity. unfold scal; simpl; unfold mult; simpl. ring. Qed.
Lemma sol_inc f A B A' B' : A<=A' -> B'<=B -> sol f A B -> sol f A' B'. Proof. intros ? ? H t Ht. apply H. lra. Qed.
Definition av (u v:R*nat) := fst u<fst v.
Definition arc T y y' (l:list nat) := 0<T /\ exists f d L, 0<d /\ sol f (-d) (T+d) /\ f 0 = y /\ f T = y' /\ map snd L = l /\ StronglySorted av L /\
 (forall u, In u L -> 0<=fst u<=T /\ typ (snd u) (f (fst u))) /\ (forall t, 0<=t<=T -> aire (f t) = 0 -> In t (map fst L)).
Lemma SS_app L1 L2 : StronglySorted av L1 -> StronglySorted av L2 -> (forall u v, In u L1 -> In v L2 -> av u v) -> StronglySorted av (L1++L2).
Proof. induction 1 as [|u L H IH F]; intros K G; simpl; auto. constructor. apply IH; auto. intros; apply G; auto. now right. rewrite Forall_app. split; auto. apply Forall_forall. intros v Hv. apply G; auto. now left. Qed.
Definition dec T (u:R*nat) := (fst u+T,snd u).
Lemma SS_dec T L : StronglySorted av L -> StronglySorted av (map (dec T) L).
Proof. induction 1 as [|u L H IH F]; simpl; constructor; auto. apply Forall_map. eapply Forall_impl; [|exact F]. intros v Hv. unfold av,dec in *; simpl. lra. Qed.
Theorem arc_app T1 T2 y y' y'' l1 l2 : arc T1 y y' l1 -> arc T2 y' y'' l2 -> aire y'<>0 -> arc (T1+T2) y y'' (l1++l2).
Proof. intros [P1 [f [d1 [L1 [D1 [S1 [F0 [F1 [M1 [O1 [I1 Z1]]]]]]]]]]] [P2 [g [d2 [L2 [D2 [S2 [G0 [G1 [M2 [O2 [I2 Z2]]]]]]]]]]] N. split. lra.
 set (d := Rmin d1 d2). assert (Hd: 0<d<=d1 /\ d<=d2) by (unfold d; split; [split; [apply Rmin_pos; auto|apply Rmin_l]|apply Rmin_r]).
 exists (fun t => if Rle_dec t T1 then f t else g (t-T1)),d,(L1++map (dec T1) L2). split. lra. split; [|split; [|split; [|split; [|split; [|split]]]]].
 - apply (colle_sol f (fun t => g (t-T1)) T1 (-d) (T1+T2+d) d); try lra. eapply sol_inc; [| |exact S1]; lra. eapply sol_inc; [| |apply (sol_dec g _ _ T1 S2)]; lra. rewrite F1. replace (T1-T1) with 0 by ring. now rewrite G0.
 - destruct (Rle_dec 0 T1); [auto|lra]. - destruct (Rle_dec (T1+T2) T1); [lra|]. replace (T1+T2-T1) with T2 by ring. auto.
 - rewrite map_app,map_map. unfold dec; simpl. change (map snd L1++map snd L2 = l1++l2). now rewrite M1,M2.
 - apply SS_app; auto. now apply SS_dec. intros u v Hu Hv. apply in_map_iff in Hv. destruct Hv as [w [<- Hw]]. destruct (I1 u Hu) as [[_ a1] [b1 _]]. destruct (I2 w Hw) as [[a2 _] [b2 _]]. unfold av,dec; simpl.
   assert (fst u<>T1) by (intro e; rewrite e,F1 in b1; auto). assert (fst w<>0) by (intro e; rewrite e,G0 in b2; auto). lra.
 - intros u Hu. apply in_app_or in Hu. destruct Hu as [Hu|Hu]. destruct (I1 u Hu) as [a1 b1]. split. lra. destruct (Rle_dec (fst u) T1); [auto|lra].
   apply in_map_iff in Hu. destruct Hu as [w [<- Hw]]. destruct (I2 w Hw) as [a2 b2]. unfold dec; simpl. split. lra. assert (fst w<>0) by (intro e; rewrite e,G0 in b2; destruct b2; auto). destruct (Rle_dec (fst w+T1) T1); [lra|]. replace (fst w+T1-T1) with (fst w) by ring. auto.
 - intros t Ht H. rewrite map_app. apply in_or_app. destruct (Rle_dec t T1). left. apply Z1; auto; lra. right. rewrite map_map. unfold dec; simpl. apply (Z2 (t-T1) ltac:(lra)) in H. apply in_map_iff in H. destruct H as [w [E Hw]]. apply in_map_iff. exists w. split; auto. simpl. lra. Qed.
(* un pas de la serie de Taylor est un arc *)
Section Pas.
Variables h:R. Variables y M:etat. Hypotheses (h0:0<h)(HM:majo mu h y M)(By:bon y)(Hg:forall p, M p CG<=2*y p CG).
Definition Y (s:R) : etat := fun p c => yy mu h y p c s.
Lemma Y0 : Y 0 = y. Proof. apply etat_ext. intros. unfold Y. apply yy0. Qed.
Lemma dY s p c : Rabs s<8 -> is_derive (fun s => Y s p c) s (h*champ mu (Y s) p c). Proof. intro S. exact (ode mu h y M (Rlt_le _ _ h0) HM s S p c). Qed.
Lemma sol_Y : sol (fun t => Y (t/h)) (-(2*h)) (2*h).
Proof. intros t Ht. assert (S: Rabs (t/h)<2). { apply Rabs_def1; apply Rmult_lt_reg_r with h; auto; unfold Rdiv; rewrite ?Rmult_assoc,?Rinv_l,?Rmult_1_r; lra. }
 split. apply (reste_bon mu h y M (Rlt_le _ _ h0) HM By Hg). lra. intros p c. evar_last. apply (is_derive_comp (fun s => Y s p c) (fun t => t/h)). apply dY. lra. auto_derive. exact I. reflexivity. unfold scal; simpl; unfold mult; simpl. field. lra. Qed.
Lemma d_aire s : Rabs s<8 -> is_derive (fun s => aire (Y s)) s (h*daire (Y s)).
Proof. intro S. pose proof (dY s A3 CX S) as d1. pose proof (dY s A2 CY S) as d2. pose proof (dY s A3 CY S) as d3. pose proof (dY s A2 CX S) as d4. unfold champ in d1,d2,d3,d4. unfold aire,daire.
 set (a := fun s => Y s A3 CX) in *. set (b := fun s => Y s A2 CY) in *. set (c := fun s => Y s A3 CY) in *. set (e := fun s => Y s A2 CX) in *.
 assert (e1: is_derive a s (h*Y s A3 CU)) by exact d1. assert (e2: is_derive b s (h*Y s A2 CV)) by exact d2. assert (e3: is_derive c s (h*Y s A3 CV)) by exact d3. assert (e4: is_derive e s (h*Y s A2 CU)) by exact d4. clear d1 d2 d3 d4.
 change (is_derive (fun s => a s*b s-c s*e s) s (h*((Y s A3 CU*b s+a s*Y s A2 CV)-(Y s A3 CV*e s+c s*Y s A2 CU)))). auto_derive. repeat split; eexists; eassumption. rewrite (UD _ _ _ e1),(UD _ _ _ e2),(UD _ _ _ e3),(UD _ _ _ e4). ring. Qed.
Lemma mono e a b : (e = 1 \/ e = -1) -> -8<a -> b<8 -> (forall s, a<=s<=b -> 0<e*daire (Y s)) -> forall u v, a<=u -> u<v -> v<=b -> e*aire (Y u)<e*aire (Y v).
Proof. intros He Ha Hb D u v H1 H2 H3. destruct (MVT_gen (fun s => e*aire (Y s)) u v (fun s => e*(h*daire (Y s)))) as [c [Hc E]].
 - intros x Hx. rewrite Rmin_left,Rmax_right in Hx by lra. apply (is_derive_scal (fun s => aire (Y s))). apply d_aire. apply Rabs_def1; lra.
 - intros x Hx. rewrite Rmin_left,Rmax_right in Hx by lra. apply continuity_pt_filterlim. apply (ex_derive_continuous (fun s => e*aire (Y s))). exists (e*(h*daire (Y x))). apply (is_derive_scal (fun s => aire (Y s))). apply d_aire. apply Rabs_def1; lra.
 - rewrite Rmin_left,Rmax_right in Hc by lra. pose proof (D c ltac:(lra)). assert (0<e*(h*daire (Y c))*(v-u)). { replace (e*(h*daire (Y c))*(v-u)) with (h*(e*daire (Y c))*(v-u)) by ring. apply Rmult_lt_0_compat; [now apply Rmult_lt_0_compat|lra]. } lra. Qed.
Lemma cont_aire s : Rabs s<8 -> continuous (fun s => aire (Y s)) s.
Proof. intro S. apply (ex_derive_continuous (fun s => aire (Y s))). eexists. now apply d_aire. Qed.
Lemma mk_arc sf L : 0<sf<2 -> StronglySorted av L -> (forall u, In u L -> 0<=fst u<=sf /\ typ (snd u) (Y (fst u))) -> (forall s, 0<=s<=sf -> aire (Y s) = 0 -> In s (map fst L)) -> arc (h*sf) y (Y sf) (map snd L).
Proof. intros Hs O I Z. split. apply Rmult_lt_0_compat; lra. exists (fun t => Y (t/h)),(h*(2-sf)),(map (fun u => (h*fst u,snd u)) L). assert (0<h*(2-sf)) by (apply Rmult_lt_0_compat; lra). assert (Hf: h*(2-sf)<2*h) by nra.
 split; auto. split; [|split; [|split; [|split; [|split; [|split]]]]].
 - eapply sol_inc; [| |apply sol_Y]; lra. - unfold Rdiv. rewrite Rmult_0_l. apply Y0. - f_equal. field. lra. - rewrite map_map. reflexivity.
 - clear I Z. induction O as [|u L H1 IH F]; simpl; constructor; auto. apply Forall_map. eapply Forall_impl; [|exact F]. intros v Hv. unfold av in *; simpl. now apply Rmult_lt_compat_l.
 - intros u Hu. apply in_map_iff in Hu. destruct Hu as [w [<- Hw]]. simpl. destruct (I w Hw) as [a1 b1]. split. split. apply Rmult_le_pos; lra. apply Rmult_le_compat_l; lra. replace (h*fst w/h) with (fst w) by (field; lra). exact b1.
 - intros t Ht H1. assert (0<=t/h<=sf). { split; apply Rmult_le_reg_r with h; auto; unfold Rdiv; rewrite Rmult_assoc,Rinv_l; lra. } apply Z in H1; auto. rewrite map_map. simpl. apply in_map_iff in H1. destruct H1 as [w [E Hw]]. apply in_map_iff. exists w. split; auto. rewrite E. field. lra. Qed.
(* les quatre situations possibles sur un pas *)
Lemma pas_vide : (forall s, 0<=s<=1 -> aire (Y s)<>0) -> arc h y (Y 1) [].
Proof. intro H. replace h with (h*1) at 1 by ring. apply (mk_arc 1 []); simpl. lra. constructor. tauto. intros s Hs E. exact (H s Hs E). Qed.
Lemma pas_mono e : (e = 1 \/ e = -1) -> (forall s, 0<=s<=1 -> 0<e*daire (Y s)) -> 0<aire y*aire (Y 1) -> arc h y (Y 1) [].
Proof. intros He D S. apply pas_vide. intros s Hs E. pose proof (mono e 0 1 He ltac:(lra) ltac:(lra) D) as K. rewrite <- Y0 in S. set (A := aire (Y 0)) in *. set (B := aire (Y 1)) in *.
 assert (K0: e*A<=0). { destruct (Req_dec s 0) as [->|]. fold A in E. rewrite E. lra. pose proof (K 0 s ltac:(lra) ltac:(lra) ltac:(lra)) as k. rewrite E in k. fold A in k. lra. }
 assert (K1: 0<=e*B). { destruct (Req_dec s 1) as [->|]. fold B in E. rewrite E. lra. pose proof (K s 1 ltac:(lra) ltac:(lra) ltac:(lra)) as k. rewrite E in k. fold B in k. lra. }
 destruct He as [->| ->]; nra. Qed.
Lemma pas_debut e k : (e = 1 \/ e = -1) -> (forall s, 0<=s<=1 -> 0<e*daire (Y s)) -> typ k y -> arc h y (Y 1) [k] /\ aire (Y 1)<>0.
Proof. intros He D T. pose proof (mono e 0 1 He ltac:(lra) ltac:(lra) D) as K. assert (A0: aire (Y 0) = 0) by (rewrite Y0; apply T).
 assert (N: forall s, 0<s<=1 -> aire (Y s)<>0). { intros s Hs E. pose proof (K 0 s ltac:(lra) ltac:(lra) ltac:(lra)) as k'. rewrite A0,E in k'. lra. }
 split; [|apply N; lra]. replace h with (h*1) at 1 by ring. apply (mk_arc 1 [(0,k)]); simpl. lra. repeat constructor. intros u [<-|[]]. simpl. rewrite Y0. split; auto; lra. intros s Hs E. left. destruct (Req_dec s 0); auto. exfalso. apply (N s); auto; lra. Qed.
Lemma pas_croise e k : (e = 1 \/ e = -1) -> (forall s, 0<=s<=1 -> 0<e*daire (Y s)) -> aire y*aire (Y 1)<0 -> (forall s, 0<=s<=1 -> aire (Y s) = 0 -> typ k (Y s)) -> arc h y (Y 1) [k].
Proof. intros He D S T. pose proof (mono e 0 1 He ltac:(lra) ltac:(lra) D) as K. rewrite <- Y0 in S.
 pose proof (K 0 1 ltac:(lra) ltac:(lra) ltac:(lra)) as K01.
 assert (I: exists s, 0<=s<=1 /\ aire (Y s) = 0).
 { destruct (IVT_interv (fun s => e*aire (Y s)) 0 1) as [s [Hs E]]; try lra.
   - intros x Hx. apply continuity_pt_filterlim. apply (continuous_mult (fun _ => e) (fun s => aire (Y s))). apply continuous_const. apply cont_aire. apply Rabs_def1; lra.
   - destruct He as [->| ->]; nra. - destruct He as [->| ->]; nra. - exists s. split; auto. destruct He as [->| ->]; lra. }
 destruct I as [s0 [Hs E]]. assert (U: forall s, 0<=s<=1 -> aire (Y s) = 0 -> s = s0). { intros s Hs' E'. destruct (Rtotal_order s s0) as [L|[L|L]]; auto; exfalso; [pose proof (K s s0 ltac:(lra) L ltac:(lra)) as k'|pose proof (K s0 s ltac:(lra) L ltac:(lra)) as k']; rewrite E,E' in k'; lra. }
 replace h with (h*1) at 1 by ring. apply (mk_arc 1 [(s0,k)]); simpl. lra. repeat constructor. intros u [<-|[]]. simpl. split; auto. intros s Hs' E'. left. symmetry. now apply U. Qed.
Lemma pas_fin e k sf : (e = 1 \/ e = -1) -> 0<sf<=9/8 -> (forall s, 0<=s<=9/8 -> 0<e*daire (Y s)) -> typ k (Y sf) -> arc (h*sf) y (Y sf) [k].
Proof. intros He Hs D T. pose proof (mono e 0 (9/8) He ltac:(lra) ltac:(lra) D) as K. apply (mk_arc sf [(sf,k)]); simpl. lra. repeat constructor. intros u [<-|[]]. simpl. split; auto; lra.
 intros s Hs' E. left. destruct (Req_dec s sf); auto. exfalso. pose proof (K s sf ltac:(lra) ltac:(lra) ltac:(lra)) as k'. rewrite E,(proj1 T) in k'. lra. Qed.
End Pas.
End A.
