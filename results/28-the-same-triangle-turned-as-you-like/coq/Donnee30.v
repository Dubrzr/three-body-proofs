(* Le chemin d'essai, le chemin le moins couteux de X = n fois z1 a sa copie tournee, son retournement dans le temps, et la part de la petite force forte, qui s'evanouit. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool Classical. From Coquelicot Require Import Coquelicot.
Require Import Gen1 Gen2 Gen5 Flot Topo1 Vis Outil26 Base30 Chaine30 Conc30 Lisse30 Exis30 Prog30 Flot30 Conv30 Etat30 Rot30 Limite30 Minim30. Import ListNotations. Open Scope R_scope.
Definition rv (x:vec) : vec := fun i => match i with 10%nat|11%nat|12%nat|13%nat => -x i | _ => x i end.
Lemma rv_dq x i : (i<21)%nat -> dq30 (rv x) i = rv (fun j => -dq30 x j) i. Proof. revert i. apply c21; cbn [dq30 rv]; unfold F3; cbn [rv]; ring. Qed.
Lemma rv_10 x : ext10 (rv x) x. Proof. intros i Hi. revert i Hi. apply i10_; reflexivity. Qed.
Lemma rv_v x i : (i<4)%nat -> vt (rv x) i = -vt x i. Proof. revert i. apply q4; reflexivity. Qed.
Section C.
Variables m1 m2 m3 : R. Hypotheses (M1 : 0<m1) (M2 : 0<m2) (M3 : 0<m3).
Notation Kq := (Kq m1 m2 m3). Notation Dq := (Dq m1 m2 m3). Notation W := (W m1 m2 m3). Notation mu := (mu m1 m2 m3). Notation Ms := (Ms m1 m2 m3). Notation atteint := (atteint m1 m2 m3). Notation mv := (mv m1 m2 m3).
Lemma mv_rev dl f A B T : mv dl f A B -> 0<T<B -> mv dl (fun t => rv (f (T-t))) (T-B) (T-A).
Proof. intros H HT. pose proof H as [S [AB [C [E1 [E2 [E3 E4]]]]]]. split; [|split; [lra|]].
 - intros t Ht i Hi. rewrite ch_eq by auto. rewrite rv_dq by auto. assert (D: forall j, (j<21)%nat -> is_derive (fun t => f (T-t) j) t (-dq30 (f (T-t)) j)). { intros j Hj. pose proof (sv_1 f A B S (T-t) ltac:(lra) j Hj) as D. evar_last. apply (is_derive_comp (fun s => f s j) (fun t => T-t)). exact D. auto_derive; auto. unfold scal; simpl; unfold mult; simpl. eqR. ring. }
   assert (Dn: forall j, (j<21)%nat -> is_derive (fun t => -f (T-t) j) t (- -dq30 (f (T-t)) j)) by (intros j Hj; apply (is_derive_opp (fun t => f (T-t) j)); now apply D).
   do 10 (destruct i as [|i]; [apply (D _ Hi)|]). do 4 (destruct i as [|i]; [apply (Dn _ Hi)|]). apply (D _ Hi).
 - replace (T-0) with T by ring. pose proof (mv_coh m1 m2 m3 dl f A B H T ltac:(lra)) as [R K]. split. split. apply (rel_ext (f T)); auto. apply ext10_sy,rv_10. intros e He. destruct (s_ext e _ _ (ext10_4 _ _ (rv_10 (f T)))) as [_ [_ ->]]. rewrite <- (K e He). revert e He. apply t3; reflexivity. destruct (mv_m m1 m2 m3 dl f A B H T ltac:(lra)) as [e1 [e2 [e3 e4]]]. auto. Qed.
Lemma Kq_op u : Kq (fun i => -u i) = Kq u. Proof. unfold Base30.Kq,tr. cbn [s1 s2]. field. pose proof (Ms0 m1 m2 m3 M1 M2 M3). lra. Qed.
(* le chemin d'essai *)
Section Z.
Variables (z1:vec) (Th:R). Hypothesis R1 : rel z1.
Notation h := (Kq z1).
Lemma h0 : 0<h. Proof. pose proof (Kq_s m1 m2 m3 M1 M2 M3 0 z1 ltac:(lia)) as K. rewrite <- ns2 in K. pose proof (proj2 (proj2 (R1 0%nat ltac:(lia)))) as n0. pose proof (mu0 m1 m2 m3 M1 M2 M3 0) as mp. pose proof (Ms0 m1 m2 m3 M1 M2 M3) as sp. assert (0<mu 0*(ns 0 z1*ns 0 z1)) by (repeat apply Rmult_lt_0_compat; auto). apply Rnot_le_lt. intro N. assert (2*Ms*h<=0) by (apply Rmult_le_0_l; lra). lra. Qed.
Lemma W1_pos : 0<W 1 z1. Proof. destruct (W0 m1 m2 m3 M1 M2 M3 1 z1 ltac:(lra) (rel_n _ R1) 0%nat ltac:(lia)) as [a [b _]]. lra. Qed.
Lemma W_loin dl s : 0<=dl<=1 -> 1/2<=s -> W dl (ech s z1)<=4*W 1 z1*/sqrt s.
Proof. intros Hd Hs. set (q := sqrt s). assert (q2: q*q = s) by (apply sqrt_sqrt; lra). assert (q0: 0<q) by (apply sqrt_lt_R0; lra). assert (q1: 1/2<=q) by nra. unfold Base30.W. replace (4*tr (fun e => mu e*(/ns e z1+1*/ns e z1^2))*/q) with (tr (fun e => 4*(mu e*(/ns e z1+1*/ns e z1^2))*/q)) by (unfold tr; ring). apply tr_le. intros e He.
 rewrite ech_n by lra. pose proof (proj2 (proj2 (R1 e He))) as n0. set (n := ns e z1) in *. pose proof (mu0 m1 m2 m3 M1 M2 M3 e) as mp. rewrite <- q2. replace (4*(mu e*(/n+1*/n^2))*/q) with (mu e*(4*/q*/n+4*/q*/n^2)) by ring. apply Rmult_le_compat_l. lra.
 assert (i1: 0</n) by now apply Rinv_0_lt_compat. assert (i2: 0</n^2) by (apply Rinv_0_lt_compat; now apply pow_lt). assert (iq: 0</q) by now apply Rinv_0_lt_compat. assert (iq2: /q<=2). { rewrite <- (Rinv_inv 2). apply Rinv_le_contravar; lra. }
 replace (/(q*q*n)) with (/q*(/q*/n)) by (field; lra). replace (/(q*q*n)^2) with (/q*(/q*/q*/q)*/n^2) by (field; lra). assert (0</q*/n) by now apply Rmult_lt_0_compat. assert (A: /q*(/q*/n)<=2*(/q*/n)) by (apply Rmult_le_compat_r; lra).
 assert (q3: /q*/q<=4) by nra. assert (B: dl*(/q*(/q*/q*/q)*/n^2)<=4*(2*(/q*/n^2))). { replace (dl*(/q*(/q*/q*/q)*/n^2)) with ((dl*(/q*/q))*(/q*(/q*/n^2))) by ring. assert (0<=/q*/n^2) by (apply Rmult_le_pos; lra). apply Rmult_le_compat. apply Rmult_le_pos; [lra|nra]. apply Rmult_le_pos; lra. assert (0<=/q*/q) by nra. nra. apply Rmult_le_compat_r; lra. }
 assert (Fin: dl*(/q*(/q*/q*/q)*/n^2)<=4*/q*/n^2 \/ True) by (now right). clear Fin. assert (q4': /q*/q*/q<=8) by (replace (/q*/q*/q) with ((/q*/q)*/q) by ring; replace 8 with (4*2) by ring; apply Rmult_le_compat; try lra; nra). (* finir : 1/q^3 <= 4 pour q^2 >= 1/2 *)
 assert (q5: /q*/q<=2). { rewrite <- Rinv_mult,q2. rewrite <- (Rinv_inv 2). apply Rinv_le_contravar; lra. } assert (q6: /q*/q*/q<=4) by (replace 4 with (2*2) by ring; apply Rmult_le_compat; try lra; nra).
 assert (B': dl*(/q*(/q*/q*/q)*/n^2)<=4*/q*/n^2). { replace (dl*(/q*(/q*/q*/q)*/n^2)) with ((dl*(/q*/q*/q))*(/q*/n^2)) by ring. replace (4*/q*/n^2) with (4*(/q*/n^2)) by ring. apply Rmult_le_compat_r. apply Rmult_le_pos; lra. assert (0<=/q*/q*/q) by nra. nra. } lra. Qed.
Lemma ech_c i t0 n : 0<n-t0 -> (i<10)%nat -> continuous (fun u => ech (n-u) z1 i) t0.
Proof. intros Hp Hi. assert (C1: continuous (fun u => n-u) t0) by (eapply cont_d; auto_derive; auto). assert (C2: continuous (fun u => sqrt (n-u)) t0) by (apply (continuous_comp (fun u => n-u) sqrt); [auto|apply continuous_sqrt]). revert i Hi. apply i10_; cbn [ech]; (apply (continuous_mult (K:=R_AbsRing)); [auto|apply continuous_const]). Qed.
Lemma ech_d n u i : (i<4)%nat -> is_derive (fun u => ech (n-u) z1 i) u (-z1 i). Proof. revert i. apply q4; cbn [ech]; auto_derive; auto; ring. Qed.
Lemma droit dl a n : 0<=dl<=1 -> 1<=n -> atteint dl h (rot a (ech n z1)) (rot a (ech (1/2) z1)) (2*h*n+8*W 1 z1*sqrt n).
Proof. intros Hd Hn. pose proof h0 as h0. pose proof W1_pos as w0. set (K1 := 4*W 1 z1). assert (sq: forall u, 0<=u<=n-1/2 -> 0<sqrt (n-u)) by (intros; apply sqrt_lt_R0; lra).
 pose proof (atteint_maj m1 m2 m3 M1 M2 M3 dl h (n-1/2) (fun u => rot a (ech (n-u) z1)) (fun u => tourne a 0 (ech (n-u) z1) (fun i => -z1 i)) (fun _ => 1) (fun u => 2*h*u-2*K1*sqrt (n-u)) (fun u => 2*h+K1*/sqrt (n-u))) as Q. cbv beta in Q.
 replace (n-(n-1/2)) with (1/2) in Q by ring. rewrite Rminus_0_r in Q. apply (atteint_le _ _ _ dl h _ _ (2*h*(n-1/2)-2*K1*sqrt (1/2)-(2*h*0-2*K1*sqrt n))). { pose proof (sqrt_pos (1/2)). unfold K1. assert (0<=4*W 1 z1*sqrt (1/2)) by (apply Rmult_le_pos; lra). lra. }
 apply Q; auto; try lra.
 - intros u Hu. apply (tourne_d (fun _ => a) 0 (fun u => ech (n-u) z1) (fun i => -z1 i)). apply dcst. intros; now apply ech_d.
 - intros u Hu. apply (tourne_c (fun _ => a) (fun _ => 0) (fun u => ech (n-u) z1) (fun _ i => -z1 i)); try apply continuous_const. intros i Hi. apply ech_c. lra. lia. intros; apply continuous_const.
 - intros u Hu. apply (rot_c (fun _ => a) (fun u => ech (n-u) z1)). apply continuous_const. intros i Hi. apply ech_c. lra. lia.
 - intros u Hu. apply rot_rel,ech_rel; auto. lra.
 - intros; lra.
 - intros; apply continuous_const.
 - intros u Hu. pose proof (sq u Hu). auto_derive. lra. replace (n+-u) with (n-u) by ring. field. lra.
 - intros u Hu. pose proof (sq u Hu). rewrite Kq_tourne,W_rot by auto. rewrite Kq_op. pose proof (W_loin dl (n-u) Hd ltac:(lra)) as w. fold K1 in w. lra. Qed.
Theorem essai : exists C0, 0<=C0 /\ forall n dl, 1<=n -> 0<=dl<=1 -> atteint dl h (ech n z1) (rot Th (ech n z1)) (4*h*n+C0*sqrt n).
Proof. pose proof h0 as h0. pose proof W1_pos as w0. set (z := ech (1/2) z1). assert (Rz: rel z) by (apply ech_rel; auto; lra). set (C2 := Th^2*Kq z+W 1 z+h). assert (C20: 0<=C2). { unfold C2. pose proof (Kq0 m1 m2 m3 M1 M2 M3 z). pose proof (pow2_ge_0 Th). assert (0<=Th^2*Kq z) by now apply Rmult_le_pos. destruct (W0 m1 m2 m3 M1 M2 M3 1 z ltac:(lra) (rel_n _ Rz) 0%nat ltac:(lia)) as [a' [b _]]. lra. }
 exists (16*W 1 z1+C2). split. lra. intros n dl Hn Hd. assert (s1_: 1<=sqrt n) by (rewrite <- sqrt_1; now apply sqrt_le_1_alt).
 assert (Tour: atteint dl h z (rot Th z) C2).
 { pose proof (atteint_maj m1 m2 m3 M1 M2 M3 dl h 1 (fun u => rot (u*Th) z) (fun u => tourne (u*Th) Th z (fun _ => 0)) (fun _ => 1) (fun u => C2*u) (fun _ => C2)) as Q. cbv beta in Q. replace (0*Th) with 0 in Q by ring. rewrite Rmult_1_l in Q. replace (C2*1-C2*0) with C2 in Q by ring. apply (atteint_ext _ _ _ dl h (rot 0 z) (rot Th z)). apply rot_0. intros i _; reflexivity. apply Q; auto; try lra.
   - intros u Hu. apply (tourne_d (fun u => u*Th) Th (fun _ => z) (fun _ => 0)). auto_derive; auto; ring. intros i Hi. apply dcst.
   - intros u Hu. apply (tourne_c (fun u => u*Th) (fun _ => Th) (fun _ => z) (fun _ _ => 0)); try (intros; apply continuous_const). eapply cont_d. auto_derive; auto.
   - intros u Hu. apply (rot_c (fun u => u*Th) (fun _ => z)). eapply cont_d. auto_derive; auto. intros; apply continuous_const.
   - intros u Hu. now apply rot_rel.
   - intros; lra.
   - intros; apply continuous_const.
   - intros u Hu. auto_derive; auto; ring.
   - intros u Hu. rewrite Kq_tourne,W_rot by auto. assert (Z0: Kq (fun _ => 0) = 0) by (apply (Kq_nul m1 m2 m3 M1 M2 M3); intros i _; reflexivity). assert (Z1: Dq (fun _ => 0) (Jx z) = 0) by (apply (Dq_nulg m1 m2 m3 M1 M2 M3); intros i _; reflexivity). rewrite Z0,Z1. pose proof (W_mono m1 m2 m3 M1 M2 M3 dl 1 z ltac:(lra) (rel_n _ Rz)). unfold C2. lra. }
 pose proof (droit dl 0 n Hd Hn) as A. pose proof (droit dl Th n Hd Hn) as B. fold z in A,B. apply (atteint_ext _ _ _ dl h _ _ _ _ _ (rot_0 _) (rot_0 _)) in A. apply (atteint_rev m1 m2 m3 M1 M2 M3) in B; [|lra|now apply rot_rel].
 apply (atteint_le _ _ _ dl h _ _ (2*h*n+8*W 1 z1*sqrt n+(C2+(2*h*n+8*W 1 z1*sqrt n)))). { assert (C2*1<=C2*sqrt n) by (apply Rmult_le_compat_l; lra). lra. }
 apply (atteint_tr m1 m2 m3 dl h _ z). exact A. apply (atteint_tr m1 m2 m3 dl h _ (rot Th z)). exact Tour. exact B. Qed.
(* la donnee minimale *)
Definition Mi n dl f A B T S := mv dl f A B /\ 0<T<B /\ ext10 (f 0) (ech n z1) /\ ext10 (f T) (rot Th (ech n z1)) /\ (forall t, A<t<B -> Kq (vt (f t)) = W dl (f t)+h) /\ (forall t, A<t<B -> is_derive S t (2*Kq (vt (f t)))) /\ forall c, atteint dl h (ech n z1) (rot Th (ech n z1)) c -> S T-S 0<=c.
End Z.
Lemma Kq_rd a z : Kq (dfr z (rot a z)) = 4*sin (a/2)*sin (a/2)*Kq z.
Proof. unfold Base30.Kq,tr. destruct (s_dfr 0 z (rot a z)) as [-> ->]. destruct (s_dfr 1 z (rot a z)) as [-> ->]. destruct (s_dfr 2 z (rot a z)) as [-> ->]. destruct (rot_s 0 a z) as [-> ->]. destruct (rot_s 1 a z) as [-> ->]. destruct (rot_s 2 a z) as [-> ->].
 assert (Q: forall x y, (cos a*x-sin a*y-x)^2+(sin a*x+cos a*y-y)^2 = 4*sin (a/2)*sin (a/2)*(x^2+y^2)). { intros x y. pose proof (cs1 a) as C. destruct (cs_demi a) as [D _]. pose proof (cs1 (a/2)) as C2. replace ((cos a*x-sin a*y-x)^2+(sin a*x+cos a*y-y)^2) with ((cos a*cos a+sin a*sin a+1-2*cos a)*(x^2+y^2)) by ring. rewrite C,D. replace (cos (a/2)*cos (a/2)) with (1-sin (a/2)*sin (a/2)) by lra. ring. } rewrite !Q. field. pose proof (Ms0 m1 m2 m3 M1 M2 M3). lra. Qed.
Theorem Mi_ex z1 Th n dl : rel z1 -> sin (Th/2)<>0 -> 1<=n -> 0<dl<=1 -> exists f A B T S, Mi z1 Th n dl f A B T S.
Proof. intros R1 Hs Hn Hd. pose proof (h0 z1 R1) as h0. destruct (essai z1 Th R1) as [C0 [_ E]]. assert (RX: rel (ech n z1)) by (apply ech_rel; auto; lra). assert (XY: 0<Kq (dfr (ech n z1) (rot Th (ech n z1)))). { rewrite Kq_rd,Kq_ech by auto. assert (0<sin (Th/2)*sin (Th/2)) by (apply Rsqr_pos_lt; auto). assert (0<n^2*Kq z1) by (apply Rmult_lt_0_compat; [apply pow_lt; lra|auto]). replace (4*sin (Th/2)*sin (Th/2)*(n^2*Kq z1)) with (4*((sin (Th/2)*sin (Th/2))*(n^2*Kq z1))) by ring. apply Rmult_lt_0_compat. lra. now apply Rmult_lt_0_compat. }
 destruct (chemin_min m1 m2 m3 dl (Kq z1) M1 M2 M3 ltac:(lra) h0 _ _ RX (rot_rel Th _ RX) XY _ (E n dl Hn ltac:(lra))) as [f [A [B [T [S [H1 [H2 [H3 [H4 [H5 [H6 H7]]]]]]]]]]]. exists f,A,B,T,S. repeat (split; auto). Qed.
Section D.
Variables (z1:vec) (Th n dl:R) (f:R->vec) (A B T:R) (S:R->R). Hypotheses (R1 : rel z1) (Hn : 1<=n) (Hd : 0<dl<=1) (H : Mi z1 Th n dl f A B T S).
Notation h := (Kq z1).
Lemma Mi_AB : A<0 /\ 0<T<B. Proof. destruct H as [[_ [AB _]] [HT _]]. lra. Qed.
Lemma Mi_rel t : A<t<B -> rel (f t). Proof. intro Ht. apply (mv_coh m1 m2 m3 dl f A B (proj1 H) t Ht). Qed.
(* un morceau du chemin est un concurrent, pour n'importe quelle petite force dl' *)
Lemma morceau dl' a b (S':R->R) : 0<=dl' -> 0<=a<b -> b<=T -> (forall t, a<=t<=b -> is_derive S' t (Kq (vt (f t))+(W dl' (f t)+h))) -> atteint dl' h (f a) (f b) (S' b-S' a).
Proof. intros H0 Ha Hb DS. pose proof Mi_AB as AB. pose proof (h0 z1 R1) as h0. pose proof (proj1 H) as Hm. assert (Sh: forall (g:R->R) t l, is_derive g (a+t) l -> is_derive (fun t => g (a+t)) t l). { intros g t l D. evar_last. apply (is_derive_comp g (fun t => a+t)). exact D. auto_derive; auto. unfold scal; simpl; unfold mult; simpl. eqR. ring. } assert (Shc: forall (g:R->R) t, continuous g (a+t) -> continuous (fun t => g (a+t)) t). { intros g t D. apply (continuous_comp (fun t => a+t) g); auto. eapply cont_d. auto_derive; auto. }
 pose proof (atteint_lisse m1 m2 m3 M1 M2 M3 dl' h (b-a) (fun u => f (a+u)) (fun u => vt (f (a+u))) (fun _ => 1) (fun u => u) (fun u => S' (a+u)) H0 ltac:(lra) ltac:(lra)) as Q. cbv beta in Q. replace (a+(b-a)) with b in Q by ring. rewrite Rplus_0_r in Q. apply Q.
 - intros u Hu i Hi. apply (Sh (fun t => f t i)). apply (mv_x m1 m2 m3 dl f A B Hm); auto. lra.
 - intros u Hu i Hi. apply (Shc (fun t => f t i)). apply (mv_c m1 m2 m3 dl f A B Hm). lra. lia.
 - intros u Hu. apply Mi_rel. lra.
 - intros; lra. - intros; apply continuous_const. - intros. auto_derive; auto.
 - intros u Hu. apply (Sh S'). replace (Kq (vt (f (a+u)))/1+1*(W dl' (f (a+u))+h)) with (Kq (vt (f (a+u)))+(W dl' (f (a+u))+h)) by field. apply DS. lra. Qed.
Lemma Mi_rev : exists S', Mi (rot Th z1) (-Th) n dl (fun t => rv (f (T-t))) (T-B) (T-A) T S' /\ forall a b, S' b-S' a = S (T-a)-S (T-b).
Proof. pose proof Mi_AB as AB. exists (fun t => -S (T-t)). split; [|intros; ring]. destruct H as [Hm [HT [E0 [E1 [En [DS Mn]]]]]]. assert (Eh: Kq (rot Th z1) = h) by (now apply Kq_rot).
 assert (X1: ext10 (rot Th (ech n z1)) (ech n (rot Th z1))) by apply rot_ech. assert (X2: ext10 (ech n z1) (rot (-Th) (ech n (rot Th z1)))). { apply ext10_sy. eapply ext10_t. apply rot_ext. apply ext10_sy. apply rot_ech. apply rot_inv. }
 split. now apply mv_rev. split. lra. split. replace (T-0) with T by ring. eapply ext10_t; [apply rv_10|]. eapply ext10_t; [exact E1|exact X1]. split. replace (T-T) with 0 by ring. eapply ext10_t; [apply rv_10|]. eapply ext10_t; [exact E0|exact X2].
 assert (Kv: forall x, Kq (vt (rv x)) = Kq (vt x)) by (intro x; rewrite <- (Kq_op (vt x)); apply Kq_ext; intros i Hi; now apply rv_v). split; [|split].
 - intros t Ht. rewrite Kv,Eh. rewrite (W_ext m1 m2 m3 dl _ _ (ext10_4 _ _ (rv_10 _))). apply En. lra.
 - intros t Ht. rewrite Kv. evar_last. apply (is_derive_opp (fun t => S (T-t))). apply (is_derive_comp S (fun t => T-t)). apply DS. lra. auto_derive; auto. unfold opp,scal; simpl; unfold mult; simpl. eqR. ring.
 - intros c Hc. replace (T-T) with 0 by ring. replace (T-0) with T by ring. rewrite Eh in Hc. replace (-S 0- -S T) with (S T-S 0) by ring. apply Mn. apply (atteint_ext _ _ _ dl h _ _ _ _ _ (ext10_sy _ _ X1) (ext10_sy _ _ X2)) in Hc. apply (atteint_rev m1 m2 m3 M1 M2 M3) in Hc; auto. lra. apply ech_rel; auto. lra. Qed.
End D.
(* la petite force forte ne coute presque rien *)
Definition Dl dl x := tr (fun e => mu e*(dl*/ns e x^2)).
Definition Uu x := tr (fun e => mu e*/ns e x).
Lemma W_UD dl x : W dl x = Uu x+Dl dl x. Proof. unfold Base30.W,Uu,Dl,tr. ring. Qed.
Theorem forte_petite z1 Th n ep : rel z1 -> sin (Th/2)<>0 -> 1<=n -> 0<ep -> exists d0, 0<d0<=1 /\ forall dl f A B T S E, 0<dl<=d0 -> Mi z1 Th n dl f A B T S -> (forall t, 0<=t<=T -> is_derive E t (Dl dl (f t))) -> E T-E 0<=ep.
Proof. intros R1 Hs Hn Hep. pose proof (h0 z1 R1) as h0. set (X := ech n z1). set (Y := rot Th X). assert (Self: forall dl dl' f A B T S S', 0<dl<=1 -> 0<=dl' -> Mi z1 Th n dl f A B T S -> (forall t, 0<=t<=T -> is_derive S' t (Kq (vt (f t))+(W dl' (f t)+Kq z1))) -> atteint dl' (Kq z1) X Y (S' T-S' 0)).
 { intros dl dl' f A B T S S' Hd Hd' HM DS. destruct HM as [Hm [HT [E0 [E1 HH]]]]. apply (atteint_ext _ _ _ dl' _ _ _ _ _ _ E0 E1). apply (morceau z1 Th n dl f A B T S R1 (conj Hm (conj HT (conj E0 (conj E1 HH)))) dl' 0 T); auto; try lra. }
 set (Cs := fun c => exists dl f A B T S, 0<dl<=1 /\ Mi z1 Th n dl f A B T S /\ c = -(S T-S 0)).
 destruct (completeness Cs) as [s [Us Ls]].
 - exists 0. intros c [dl [f [A [B [T [S [Hd [HM ->]]]]]]]]. pose proof (Mi_AB z1 Th n dl f A B T S HM) as AB. destruct HM as [_ [_ [_ [_ [_ [DS _]]]]]]. assert (0*(T-0)<=S T-S 0); [|lra]. apply (accb S (fun t => 2*Kq (vt (f t)))). lra. intros; apply DS; lra. intros t Ht. pose proof (Kq0 m1 m2 m3 M1 M2 M3 (vt (f t))). lra.
 - destruct (Mi_ex z1 Th n 1 R1 Hs Hn ltac:(lra)) as [f [A [B [T [S HM]]]]]. exists (-(S T-S 0)),1,f,A,B,T,S. split. lra. split; auto.
 - assert (Ex: exists c, Cs c /\ s-ep/2<c). { apply NNPP. intro N. assert (s<=s-ep/2); [|lra]. apply Ls. intros c Hc. apply Rnot_lt_le. intro L. apply N. now exists c. } destruct Ex as [c [[d1 [f1 [A1 [B1 [T1 [S1 [Hd1 [HM1 ->]]]]]]]] Hc]].
   exists d1. split; auto. intros dl f A B T S E Hd HM DE. pose proof (Mi_AB z1 Th n dl f A B T S HM) as AB. pose proof HM as [Hm [HT [E0 [E1 [En [DS Mn]]]]]]. pose proof HM1 as [Hm' [HT' [E0' [E1' [En' [DS' Mn']]]]]]. pose proof (Mi_AB z1 Th n d1 f1 A1 B1 T1 S1 HM1) as AB1.
   assert (U1: S T-S 0<=S1 T1-S1 0). { apply Mn. apply (atteint_dl m1 m2 m3 M1 M2 M3 dl d1); try lra. apply (Self d1 d1 f1 A1 B1 T1 S1 S1); auto; try lra. intros t Ht. rewrite <- En' by lra. replace (Kq (vt (f1 t))+Kq (vt (f1 t))) with (2*Kq (vt (f1 t))) by ring. apply DS'. lra. }
   destruct (Mi_ex z1 Th n (dl/2) R1 Hs Hn ltac:(lra)) as [f2 [A2 [B2 [T2 [S2 HM2]]]]]. assert (U2: -(S2 T2-S2 0)<=s) by (apply Us; exists (dl/2),f2,A2,B2,T2,S2; split; [lra|auto]). pose proof HM2 as [_ [_ [_ [_ [_ [_ Mn2]]]]]].
   assert (U3: S2 T2-S2 0<=(S T-/2*E T)-(S 0-/2*E 0)). { apply Mn2. apply (Self dl (dl/2) f A B T S (fun t => S t-/2*E t)); auto; try lra. intros t Ht. evar_last. apply (is_derive_minus S (fun t => /2*E t)). apply DS. lra. apply (is_derive_scal E). now apply DE. unfold minus,plus,opp; simpl. eqR. pose proof (En t ltac:(lra)) as e. rewrite W_UD in e. rewrite W_UD. assert (Hh: Dl (dl/2) (f t) = /2*Dl dl (f t)) by (unfold Dl,tr; field; repeat split; apply Rgt_not_eq; apply (mv_n m1 m2 m3 dl f A B t _ Hm); lra || lia). rewrite Hh. lra. } lra. Qed.
End C.
