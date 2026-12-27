(* Retour des variables de Levi-Civita au vrai mouvement : une solution reguliere dont p ne s'annule pas donne un morceau de vrai mouvement. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool Classical. From Coquelicot Require Import Coquelicot.
Require Import Gen1 Gen2 Gen5 Local Flot FlotH Topo1 Vis Prog26 Outil26 Flot26 Base30 Chaine30 Euler30 Flot30 Conv30 Etat30 Taille30 Limite30 Triple30 Voisin30 Vol30 Clock30 ProgLc Lc30 Lcb30. Import ListNotations. Open Scope R_scope.
Section C.
Variables m1 m2 m3 : R. Hypotheses (M1 : 0<m1) (M2 : 0<m2) (M3 : 0<m3).
Notation Ms := (Ms m1 m2 m3). Notation ac := (acc m1 m2 m3). Notation be1 := (be1 m1 m2). Notation be2 := (be2 m1 m2). Notation vol := (vol m1 m2 m3).
Definition ICo (L:vec) := L 4%nat*n2 L = 2*(L 2%nat*L 2%nat+L 3%nat*L 3%nat)-L 13%nat /\ (0<L 9%nat /\ L 9%nat^2*(bb1 L^2+bb2 L^2) = 1) /\ (0<L 10%nat /\ L 10%nat^2*(cc1 L^2+cc2 L^2) = 1) /\ (L 11%nat = be1 /\ L 12%nat = be2 /\ L 13%nat = m1+m2 /\ L 14%nat = m3 /\ L 15%nat = Ms).
Section L.
Variables (L:R->vec) (A B:R). Hypotheses (HL : svL L A B) (AB : A<0<B) (I0 : ICo (L 0)).
Lemma dLi s i : A<s<B -> (i<16)%nat -> is_derive (fun s => L s i) s (dL (L s) i). Proof. intros Hs Hi. rewrite <- chL_eq by auto. now apply HL. Qed.
Lemma cLi s i : A<s<B -> (i<16)%nat -> continuous (fun s => L s i) s. Proof. intros Hs Hi. eapply cont_d. now apply dLi. Qed.
Lemma cst_L s i : A<s<B -> (11<=i<16)%nat -> L s i = L 0 i.
Proof. intros Hs Hi. apply (cst0 (fun s => L s i) A B AB); auto. intros u Hu. pose proof (dLi u i Hu ltac:(lia)) as D. do 11 (destruct i as [|i]; [lia|]). do 5 (destruct i as [|i]; [exact D|]). lia. Qed.
Lemma ds s : A<s<B -> is_derive (fun s => n2 (L s)) s (4*(L s 0%nat*L s 2%nat+L s 1%nat*L s 3%nat)) /\ is_derive (fun s => a1_ (L s)) s (4*q1_ (L s)) /\ is_derive (fun s => a2_ (L s)) s (4*q2_ (L s)) /\
 is_derive (fun s => bb1 (L s)) s (2*(n2 (L s)*L s 7%nat)+L s 11%nat*(4*q1_ (L s))) /\ is_derive (fun s => bb2 (L s)) s (2*(n2 (L s)*L s 8%nat)+L s 11%nat*(4*q2_ (L s))) /\ is_derive (fun s => cc1 (L s)) s (L s 12%nat*(4*q1_ (L s))-2*(n2 (L s)*L s 7%nat)) /\ is_derive (fun s => cc2 (L s)) s (L s 12%nat*(4*q2_ (L s))-2*(n2 (L s)*L s 8%nat)).
Proof. intro Hs. pose proof (dLi s 0%nat Hs ltac:(lia)) as d0. pose proof (dLi s 1%nat Hs ltac:(lia)) as d1. pose proof (dLi s 5%nat Hs ltac:(lia)) as d5. pose proof (dLi s 6%nat Hs ltac:(lia)) as d6. pose proof (dLi s 11%nat Hs ltac:(lia)) as d11. pose proof (dLi s 12%nat Hs ltac:(lia)) as d12. cbn [dL] in d0,d1,d5,d6,d11,d12.
 assert (Da1: is_derive (fun s => a1_ (L s)) s (4*q1_ (L s))). { unfold a1_. evar_last. apply dmo; apply dpr; eassumption. unfold q1_. ring. } assert (Da2: is_derive (fun s => a2_ (L s)) s (4*q2_ (L s))). { unfold a2_. evar_last. apply dsc. apply dpr; eassumption. unfold q2_. ring. }
 split; [|split; [exact Da1|split; [exact Da2|split; [|split; [|split]]]]].
 - unfold n2. evar_last. apply dso; apply dpr; eassumption. eqR. cbv beta. ring.
 - unfold bb1. evar_last. apply dso. exact d5. apply dpr. exact d11. exact Da1. eqR. cbv beta. ring.
 - unfold bb2. evar_last. apply dso. exact d6. apply dpr. exact d11. exact Da2. eqR. cbv beta. ring.
 - unfold cc1. evar_last. apply dmo. apply dpr. exact d12. exact Da1. exact d5. eqR. cbv beta. ring.
 - unfold cc2. evar_last. apply dmo. apply dpr. exact d12. exact Da2. exact d6. eqR. cbv beta. ring. Qed.
Lemma un_kL (k x y:R->R) (dx dy:R->R) : (forall s, A<s<B -> is_derive x s (dx s)) -> (forall s, A<s<B -> is_derive y s (dy s)) -> (forall s, A<s<B -> continuous dx s /\ continuous dy s) -> (forall s, A<s<B -> is_derive k s (-(k s*k s*k s*(x s*dx s+y s*dy s)))) -> 0<k 0 -> k 0^2*(x 0^2+y 0^2) = 1 -> forall s, A<s<B -> 0<k s /\ k s^2*(x s^2+y s^2) = 1.
Proof. intros Dx Dy Cd Dk K0 N0. assert (Nk: forall s, A<s<B -> k s^2*(x s^2+y s^2) = 1).
 { intros s Hs. assert (Q: k s*k s*(x s*x s+y s*y s)-1 = 0); [|lra]. apply (lin0 (fun s => k s*k s*(x s*x s+y s*y s)-1) (fun s => -2*(k s*k s*(x s*dx s+y s*dy s))) A B AB); auto.
   - intros u Hu. evar_last. apply dmo. apply dpr. apply dpr; now apply Dk. apply dso; apply dpr; auto. apply dcst. cbv beta. ring.
   - intros u Hu. destruct (Cd u Hu) as [c1 c2]. pose proof (cont_d _ _ _ (Dk u Hu)) as ck. pose proof (cont_d _ _ _ (Dx u Hu)) as cx. pose proof (cont_d _ _ _ (Dy u Hu)) as cy. apply ctm. apply continuous_const. apply ctm. now apply ctm. apply ctp; now apply ctm.
   - lra. }
 intros s Hs. split; auto. revert s Hs. apply (signe k A B AB); auto. intros s Hs. eapply cont_d. now apply Dk. intros s Hs E. pose proof (Nk s Hs) as K. rewrite E in K. lra. Qed.
Lemma ICo_inv s : A<s<B -> ICo (L s).
Proof. intro Hs. destruct I0 as [C0 [K9 [K10 [c1 [c2 [c3 [c4 c5]]]]]]]. assert (Cs: L s 11%nat = be1 /\ L s 12%nat = be2 /\ L s 13%nat = m1+m2 /\ L s 14%nat = m3 /\ L s 15%nat = Ms) by (repeat split; rewrite cst_L by (auto; lia); assumption).
 assert (Cq: forall u, A<u<B -> continuous (fun s => q1_ (L s)) u /\ continuous (fun s => q2_ (L s)) u /\ continuous (fun s => n2 (L s)) u). { intros u Hu. pose proof (cLi u 0%nat Hu ltac:(lia)). pose proof (cLi u 1%nat Hu ltac:(lia)). pose proof (cLi u 2%nat Hu ltac:(lia)). pose proof (cLi u 3%nat Hu ltac:(lia)). unfold q1_,q2_,n2. split; [|split]. apply ctn; now apply ctm. apply ctp; now apply ctm. apply ctp; now apply ctm. }
 split; [|split; [|split; auto]].
 - assert (Q: L s 4%nat*n2 (L s)-2*(L s 2%nat*L s 2%nat+L s 3%nat*L s 3%nat) = L 0 4%nat*n2 (L 0)-2*(L 0 2%nat*L 0 2%nat+L 0 3%nat*L 0 3%nat)); [|rewrite (cst_L s 13%nat Hs) by lia; lra].
   apply (cst0 (fun s => L s 4%nat*n2 (L s)-2*(L s 2%nat*L s 2%nat+L s 3%nat*L s 3%nat)) A B AB); auto. intros u Hu. destruct (ds u Hu) as [dn _]. pose proof (dLi u 2%nat Hu ltac:(lia)) as d2. pose proof (dLi u 3%nat Hu ltac:(lia)) as d3. pose proof (dLi u 4%nat Hu ltac:(lia)) as d4. cbn [dL] in d2,d3,d4. evar_last. apply dmo. apply dpr. exact d4. exact dn. apply dsc. apply dso; apply dpr; eassumption. cbv beta. unfold q1_,q2_,n2. ring.
 - apply (un_kL (fun s => L s 9%nat) (fun s => bb1 (L s)) (fun s => bb2 (L s)) (fun s => 2*(n2 (L s)*L s 7%nat)+L s 11%nat*(4*q1_ (L s))) (fun s => 2*(n2 (L s)*L s 8%nat)+L s 11%nat*(4*q2_ (L s)))); try apply K9; auto.
   + intros u Hu. apply (ds u Hu). + intros u Hu. apply (ds u Hu).
   + intros u Hu. destruct (Cq u Hu) as [q1 [q2 q3]]. pose proof (cLi u 7%nat Hu ltac:(lia)). pose proof (cLi u 8%nat Hu ltac:(lia)). pose proof (cLi u 11%nat Hu ltac:(lia)). split; apply ctp; apply ctm; try apply continuous_const; auto; try (now apply ctm); apply ctm; auto; apply continuous_const.
   + intros u Hu. pose proof (dLi u 9%nat Hu ltac:(lia)) as d9. cbn [dL] in d9. evar_last. exact d9. unfold ka3. ring.
 - apply (un_kL (fun s => L s 10%nat) (fun s => cc1 (L s)) (fun s => cc2 (L s)) (fun s => L s 12%nat*(4*q1_ (L s))-2*(n2 (L s)*L s 7%nat)) (fun s => L s 12%nat*(4*q2_ (L s))-2*(n2 (L s)*L s 8%nat))); try apply K10; auto.
   + intros u Hu. apply (ds u Hu). + intros u Hu. apply (ds u Hu).
   + intros u Hu. destruct (Cq u Hu) as [q1 [q2 q3]]. pose proof (cLi u 7%nat Hu ltac:(lia)). pose proof (cLi u 8%nat Hu ltac:(lia)). pose proof (cLi u 12%nat Hu ltac:(lia)). split; apply ctn; apply ctm; try apply continuous_const; auto; try (now apply ctm); apply ctm; auto; apply continuous_const.
   + intros u Hu. pose proof (dLi u 10%nat Hu ltac:(lia)) as d10. cbn [dL] in d10. evar_last. exact d10. unfold kb3. ring. Qed.
End L.
Definition xL (L:vec) : vec := fun i => match i with 0%nat => a1_ L | 1%nat => a2_ L | 2%nat => bb1 L | _ => bb2 L end.
Definition vL (L:vec) : vec := fun i => match i with 0%nat => 2*q1_ L/n2 L | 1%nat => 2*q2_ L/n2 L | 2%nat => L 7%nat+L 11%nat*(2*q1_ L/n2 L) | _ => L 8%nat+L 11%nat*(2*q2_ L/n2 L) end.
Lemma xL_n L : ICo L -> 0<=n2 L /\ ns 0 (xL L) = n2 L /\ 0<ns 1 (xL L) /\ L 9%nat = /ns 1 (xL L) /\ 0<ns 2 (xL L) /\ L 10%nat = /ns 2 (xL L).
Proof. intros [_ [[a1 a2] [[b1 b2] [c1 [c2 _]]]]]. assert (n0: 0<=n2 L) by (unfold n2; nra). split; auto. split. { apply Rsqr_inj. apply ns0. exact n0. unfold Rsqr. rewrite ns2. cbn [s1 s2 xL]. unfold a1_,a2_,n2. ring. }
 assert (E: s1 2 (xL L) = cc1 L /\ s2 2 (xL L) = cc2 L). { cbn [s1 s2 xL]. unfold bb1,bb2,cc1,cc2. rewrite c1,c2. pose proof (be12 m1 m2 M1 M2) as b. replace be2 with (1-be1) by lra. split; ring. } destruct E as [E1 E2].
 destruct (inverse _ _ _ a1 a2) as [p1 q1]. destruct (inverse _ _ _ b1 b2) as [p2 q2]. unfold ns. rewrite E1,E2. auto. Qed.
Lemma dxL (L:R->vec) A B s : svL L A B -> A<0<B -> ICo (L 0) -> A<s<B -> 0<n2 (L s) -> (forall i, (i<4)%nat -> is_derive (fun s => xL (L s) i) s (2*n2 (L s)*vL (L s) i)) /\ forall i, (i<4)%nat -> is_derive (fun s => vL (L s) i) s (2*n2 (L s)*ac 0 (xL (L s)) i).
Proof. intros HL AB I0 Hs np. pose proof (ICo_inv L A B HL AB I0 s Hs) as Ic. destruct (xL_n (L s) Ic) as [_ [N0 [N1 [k9 [N2 k10]]]]]. destruct (ds L A B HL s Hs) as [dn [da1 [da2 [db1 [db2 _]]]]]. pose proof (dLi L A B HL s) as D. destruct Ic as [C0 [_ [_ [c1 [c2 [c3 [c4 c5]]]]]]].
 pose proof (D 0%nat Hs ltac:(lia)) as d0. pose proof (D 1%nat Hs ltac:(lia)) as d1. pose proof (D 2%nat Hs ltac:(lia)) as d2. pose proof (D 3%nat Hs ltac:(lia)) as d3. pose proof (D 7%nat Hs ltac:(lia)) as d7. pose proof (D 8%nat Hs ltac:(lia)) as d8. pose proof (D 11%nat Hs ltac:(lia)) as d11. cbn [dL] in d0,d1,d2,d3,d7,d8,d11.
 assert (E4: L s 4%nat = (2*(L s 2%nat*L s 2%nat+L s 3%nat*L s 3%nat)-L s 13%nat)/n2 (L s)) by (apply (Rmult_eq_reg_r (n2 (L s))); [|lra]; rewrite C0; field; lra).
 split. { apply q4; cbn [xL vL]. evar_last. exact da1. field. lra. evar_last. exact da2. field. lra. evar_last. exact db1. field. lra. evar_last. exact db2. field. lra. }
 (* acceleration de la paire et de la 3e etoile *)
 assert (E: s1 2 (xL (L s)) = cc1 (L s) /\ s2 2 (xL (L s)) = cc2 (L s)). { cbn [s1 s2 xL]. unfold bb1,bb2,cc1,cc2. rewrite c1,c2. pose proof (be12 m1 m2 M1 M2) as b. replace be2 with (1-be1) by lra. split; ring. } destruct E as [e1 e2]. cbn [s1 s2 xL] in e1,e2.
 assert (P: phi 0 (ns 0 (xL (L s))) = (/n2 (L s))^3 /\ phi 0 (ns 1 (xL (L s))) = ka3 (L s) /\ phi 0 (ns 2 (xL (L s))) = kb3 (L s)). { rewrite !phi_0 by lra. rewrite N0. unfold ka3,kb3. rewrite k9,k10. repeat split; ring. } destruct P as [P0 [P1 P2]].
 assert (A0: ac 0 (xL (L s)) 0%nat = -(m1+m2)*((/n2 (L s))^3*a1_ (L s))+FF1 (L s)). { cbn [Base30.acc]. rewrite P0,P1,P2. cbn [xL]. rewrite e1. unfold FF1. rewrite c4. ring. }
 assert (A1: ac 0 (xL (L s)) 1%nat = -(m1+m2)*((/n2 (L s))^3*a2_ (L s))+FF2 (L s)). { cbn [Base30.acc]. rewrite P0,P1,P2. cbn [xL]. rewrite e2. unfold FF2. rewrite c4. ring. }
 assert (A2: ac 0 (xL (L s)) 2%nat = HH1 (L s)+be1*ac 0 (xL (L s)) 0%nat). { rewrite A0. cbn [Base30.acc]. rewrite P0,P1,P2. cbn [xL]. rewrite e1. unfold HH1,FF1. rewrite c1,c2,c4,c5. unfold Lcb30.be1,Lcb30.be2,Base30.Ms. field. repeat split; lra. }
 assert (A3: ac 0 (xL (L s)) 3%nat = HH2 (L s)+be1*ac 0 (xL (L s)) 1%nat). { rewrite A1. cbn [Base30.acc]. rewrite P0,P1,P2. cbn [xL]. rewrite e2. unfold HH2,FF2. rewrite c1,c2,c4,c5. unfold Lcb30.be1,Lcb30.be2,Base30.Ms. field. repeat split; lra. }
 assert (V0: is_derive (fun s => 2*q1_ (L s)/n2 (L s)) s (2*n2 (L s)*ac 0 (xL (L s)) 0%nat)). { unfold Rdiv. evar_last. apply dpr. apply dsc. unfold q1_. apply dmo; apply dpr; eassumption. apply (inv_d (fun s => n2 (L s))). exact dn. exact np. eqR. cbv beta. rewrite A0. rewrite E4,c3. unfold q1_,a1_. generalize (FF1 (L s)) (FF2 (L s)). intros F1 F2. unfold n2. field. unfold n2 in np. lra. }
 assert (V1: is_derive (fun s => 2*q2_ (L s)/n2 (L s)) s (2*n2 (L s)*ac 0 (xL (L s)) 1%nat)). { unfold Rdiv. evar_last. apply dpr. apply dsc. unfold q2_. apply dso; apply dpr; eassumption. apply (inv_d (fun s => n2 (L s))). exact dn. exact np. eqR. cbv beta. rewrite A1. rewrite E4,c3. unfold q2_,a2_. generalize (FF1 (L s)) (FF2 (L s)). intros F1 F2. unfold n2. field. unfold n2 in np. lra. }
 apply q4; cbn [vL]. exact V0. exact V1. evar_last. apply dso. exact d7. apply dpr. exact d11. exact V0. rewrite A2,<- c1. cbv beta. ring. evar_last. apply dso. exact d8. apply dpr. exact d11. exact V1. rewrite A3,<- c1. cbv beta. ring. Qed.
Theorem lc_vol L A B sa sb : svL L A B -> A<0<B -> ICo (L 0) -> A<sa<=sb -> sb<B -> (forall s, sa<=s<=sb -> 0<n2 (L s)) -> vol (xL (L sa)) (vL (L sa)) (xL (L sb)) (vL (L sb)).
Proof. intros HL AB I0 Ha Hb Hn. assert (Cn: forall s, A<s<B -> continuous (fun s => n2 (L s)) s) by (intros s Hs; destruct (ds L A B HL s Hs) as [dn _]; eapply cont_d; exact dn).
 assert (Ex1: exists a, A<a<sa /\ forall s, a<=s<=sa -> 0<n2 (L s)). { destruct (cont1 _ sa (Cn sa ltac:(lra)) (n2 (L sa)/2) ltac:(pose proof (Hn sa ltac:(lra)); lra)) as [r [r0 Hr]]. set (d := Rmin (r/2) ((sa-A)/2)). assert (d0: 0<d) by (apply Rmin_glb_lt; lra). pose proof (Rmin_l (r/2) ((sa-A)/2)). pose proof (Rmin_r (r/2) ((sa-A)/2)). fold d in H,H0. exists (sa-d). split. lra. intros s Hs. pose proof (Hr s ltac:(apply Rabs_lt_between; lra)) as q. apply Rabs_le_between in q. pose proof (Hn sa ltac:(lra)). lra. }
 assert (Ex2: exists b, sb<b<B /\ forall s, sb<=s<=b -> 0<n2 (L s)). { destruct (cont1 _ sb (Cn sb ltac:(lra)) (n2 (L sb)/2) ltac:(pose proof (Hn sb ltac:(lra)); lra)) as [r [r0 Hr]]. set (d := Rmin (r/2) ((B-sb)/2)). assert (d0: 0<d) by (apply Rmin_glb_lt; lra). pose proof (Rmin_l (r/2) ((B-sb)/2)). pose proof (Rmin_r (r/2) ((B-sb)/2)). fold d in H,H0. exists (sb+d). split. lra. intros s Hs. pose proof (Hr s ltac:(apply Rabs_lt_between; lra)) as q. apply Rabs_le_between in q. pose proof (Hn sb ltac:(lra)). lra. }
 destruct Ex1 as [a [Haa Pa]]. destruct Ex2 as [b [Hbb Pb]]. assert (P: forall s, a<=s<=b -> 0<n2 (L s)). { intros s Hs. destruct (Rle_dec s sa). apply Pa; lra. destruct (Rle_dec s sb). apply Hn; lra. apply Pb; lra. }
 destruct (horloge (fun s => 2*n2 (L s)) a b ltac:(lra)) as [h [th [Dh [T1 [Hs1 [T2 T3]]]]]]. intros s Hs. apply ctm. apply continuous_const. apply Cn. lra. intros s Hs. pose proof (P s Hs). lra.
 pose proof (Hs1 a sa ltac:(lra) ltac:(lra)) as o1. assert (o2: h sa<=h sb) by (destruct (Req_dec sa sb) as [->|N]; [lra|apply Rlt_le,Hs1; lra]). pose proof (Hs1 sb b ltac:(lra) ltac:(lra)) as o3.
 exists (fun t => xL (L (th (h sa+t)))),(fun t => vL (L (th (h sa+t)))),(h a-h sa),(h b-h sa),(h sb-h sa). split; [|split; [lra|split; [lra|split]]].
 - intros t Ht. destruct (T3 (h sa+t) ltac:(lra)) as [T4 T5]. set (s := th (h sa+t)) in *. pose proof (P s ltac:(lra)) as np. destruct (dxL L A B s HL AB I0 ltac:(lra) np) as [Dx Dv]. assert (Dt: is_derive (fun t => th (h sa+t)) t (/(2*n2 (L s)))). { evar_last. apply (is_derive_comp th (fun t => h sa+t)). exact T5. auto_derive; auto. unfold scal; simpl; unfold mult; simpl. eqR. ring. }
   split; [|split]. + intros i Hi. evar_last. apply (compo (fun s => xL (L s) i) (fun t => th (h sa+t)) t). apply Dx; auto. exact Dt. cbv beta. fold s. field. lra. + intros i Hi. evar_last. apply (compo (fun s => vL (L s) i) (fun t => th (h sa+t)) t). apply Dv; auto. exact Dt. cbv beta. fold s. field. lra.
   + destruct (xL_n (L s) (ICo_inv L A B HL AB I0 s ltac:(lra))) as [_ [N0 [N1 [_ [N2 _]]]]]. apply t3; auto. rewrite N0. exact np.
 - intros i Hi. rewrite Rplus_0_r,T1 by lra. auto. - intros i Hi. replace (h sa+(h sb-h sa)) with (h sb) by ring. rewrite T1 by lra. auto. Qed.
Lemma Lam_ICo P1 P2 x v : P1^2-P2^2 = x 0%nat -> 2*P1*P2 = x 1%nat -> (forall e, (e<3)%nat -> 0<ns e x) -> ICo (Lam m1 m2 m3 P1 P2 x v) /\ (forall i, (i<4)%nat -> xL (Lam m1 m2 m3 P1 P2 x v) i = x i /\ vL (Lam m1 m2 m3 P1 P2 x v) i = v i).
Proof. intros H K Ps. destruct (lam_bc m1 m2 m3 M1 M2 P1 P2 x v H K) as [e1 [e2 [e3 [e4 [e5 e6]]]]]. set (L := Lam m1 m2 m3 P1 P2 x v) in *. pose proof (n_carre _ _ _ H K) as N0. pose proof (Ps 0%nat ltac:(lia)) as r0. assert (n2L: n2 L = P1*P1+P2*P2) by reflexivity.
 split. { split. rewrite n2L. unfold L. cbn [Lam]. field. lra. split. rewrite e1,e2. split. apply Rinv_0_lt_compat. apply Ps; lia. unfold L. cbn [Lam]. pose proof (Ps 1%nat ltac:(lia)) as p1. pose proof (ns2 1 x) as q. cbn [s1 s2] in q. rewrite <- q. field. lra.
   split. rewrite e3,e4. split. apply Rinv_0_lt_compat. apply Ps; lia. unfold L. cbn [Lam]. pose proof (Ps 2%nat ltac:(lia)) as p1. pose proof (ns2 2 x) as q. cbn [s1 s2] in q. rewrite <- q. field. lra. unfold L. cbn [Lam]. auto. }
 assert (v0: 2*q1_ L/n2 L = v 0%nat). { rewrite n2L. unfold q1_,L. cbn [Lam]. field. lra. } assert (v1: 2*q2_ L/n2 L = v 1%nat). { rewrite n2L. unfold q2_,L. cbn [Lam]. field. lra. }
 apply q4; cbn [xL vL]; rewrite ?v0,?v1,?e1,?e2,?e5,?e6; split; auto; unfold L; cbn [Lam]; ring. Qed.
End C.
