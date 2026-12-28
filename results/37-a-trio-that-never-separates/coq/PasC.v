(* Un pas de Newton complet : l'erreur xi devient Y^87 xi^2. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List ClassicalChoice. From Coquelicot Require Import Coquelicot. Require Import Serie Alg Four Four2 Deriv Div Div2 Subst Subst2 Ordre Appli Etat PasA PasB. Import ListNotations. Open Scope R_scope.
Section C.
Context {L:Type} {cb:(L->R)->R->Prop}. Hypothesis C : calg cb.
Variables (om:L->R*R)(Gm:R)(tau:nat)(Y s xi:R).
Hypotheses (Ht:(1<=tau)%nat)(G0:0<=Gm)(HsD:forall k l, k<>(0,0)%Z -> sin (ph k (om l)/2)<>0)(Hc:forall k, k<>(0,0)%Z -> cb (ct om k) (Gm*nf k^tau)).
Hypotheses (HY:4<=Y)(Hs:0<s<=1)(Hx:0<=xi<=1).
Notation mo := (mo Y s xi). Notation bd := (@bd L cb).
Variables (Ps:nat->nat->list mot)(rho a e:R)(W:nat->R).
Hypotheses (HW:forall j, ser (fun n => wps rho (Ps j n)) (W j))(e0:0<e)(ap:0<=a)(ar:a+2*e<=rho)(C1:forall j, /e*W j<=Y)(C2:forall j, 2*(/e*/e)*W j<=Y*s).
Variables (r d B a0:R)(S:stt L).
Hypotheses (Hd:0<d)(Hr:5*d<=r)(d1:d<=1)(dY:/d<=Y)(KY:Kd Gm tau d*(s*s)<=Y)(BY:0<=B<=Y)(aa:0<=a0)(ab:a0+mo 12 1 1<=a)(G:good (cb:=cb) Ps om s r B a0 xi S)(petit:mo 12 1 1<=e).
Notation F := (L*(R*R)->R).
Theorem pas : exists S':stt L, good (cb:=cb) Ps om s (r-5*d) (B+mo 45 0 1) (a0+mo 12 1 1) (mo 87 0 2) S' /\ forall i, (i<4)%nat -> bd (r-5*d) (fun p => K0 S' i p-K0 S i p) (mo 12 1 1) /\ bd (r-5*d) (fun p => K1 S' i p-K1 S i p) (mo 12 1 1).
Proof. assert (M12: 0<=mo 12 1 1) by now apply mo0. assert (aa': 0<=a0<=a) by lra.
 destruct (pasA C om Gm tau Y s xi Ht G0 HsD Hc HY Hs Hx Ps rho a e W HW e0 ap ar C2 r d B a0 S Hd Hr d1 dY KY BY aa' G petit) as [D0 [D1 [H0 HE]]].
 destruct (derD C om tau Y s xi Ht HY Hs Hx r d Hd Hr dY D0 D1 H0) as [E0 [E1 HD]].
 destruct (corrB C om Gm tau Y s xi Ht G0 HsD Hc HY Hs Hx Ps rho a e W HW e0 ap ar C2 r d B a0 S Hd Hr d1 KY BY ab G petit D0 D1 H0 E0 E1 HD) as [q0 [q1 [p0 [p1 [H HB]]]]].
 pose proof (Zb C om tau Y s xi Ht HY Hs Hx Ps r d B a0 S Hd Hr BY G D0 D1 E0 E1 HD q0 q1 p0 p1 H HB) as BZ. pose proof (Np om tau Y s xi Ht Ps r d B a0 S G D0 D1 H0 E0 E1 HD q0 q1 p0 p1 H HB) as PN.
 pose proof (eNn C om tau Y s xi Ht HY Hs Hx Ps rho a e W HW e0 ap ar C2 r d B a0 S Hd Hr dY BY ab G petit D0 D1 H0 HE E0 E1 HD q0 q1 p0 p1 H HB) as EN.
 pose proof (CAk C r d Hd Hr 5 ltac:(lra)) as CB. set (Un1 := U1' S E1). set (Nn1 := N1' S E1 q1 p1).
 set (Mn := fun (i h:nat) => match h with 0%nat => Un1 i 0%nat | 1%nat => Un1 i 1%nat | 2%nat => Nn1 i 0%nat | _ => Nn1 i 1%nat end).
 set (eq' := fun (i j:nat) (p:L*(R*R)) => dl i j-s4 (fun h p => Mn i h p*Q S h j p) p). set (et' := fun (c c':nat) (l:L) => dl c c'-s2 (fun e l => T' S H c e l*Ti S e c' l) l).
 set (Qn := fun (h j:nat) (p:L*(R*R)) => Q S h j p+s4 (fun i p => Q S h i p*eq' i j p) p). set (Tn := fun (c c':nat) (l:L) => Ti S c c' l+s2 (fun e l => Ti S c e l*et' e c' l) l).
 assert (w12: forall f, bd (r-2*d) f (mo 12 1 1) -> bd (r-5*d) f (mo 12 1 1)) by (intros f Hf; apply (bdr C r d Hd Hr 2 5); auto; lra).
 (* ecart entre les deux reperes *)
 assert (BM: forall i h, (i<4)%nat -> (h<4)%nat -> bd (r-5*d) (fun p => Mn i h p-M1 S i h p) (mo 40 0 1)).
 { assert (BU: forall i c, (i<4)%nat -> (c<2)%nat -> bd (r-5*d) (fun p => Un1 i c p-U1 S i c p) (mo 40 0 1)). { intros i c Hi Hc'. apply (b_eq CB (E1 i c)). intro p. unfold Un1,U1'. ring. apply (O_w Y s xi HY Hs Hx CB _ 13 1 1); try lia. apply (bdr C r d Hd Hr 3 5); try lra. now apply HD. }
   assert (BN: forall i c, (i<4)%nat -> (c<2)%nat -> bd (r-5*d) (fun p => Nn1 i c p-N1 S i c p) (mo 40 0 1)). { intros i c Hi Hc'. apply (b_eq CB (Z1 S E1 q1 p1 i c)). intro p. unfold Nn1,N1'. ring. now apply BZ. }
   intros i [|[|[|[|h]]]] Hi Hh; try lia; cbn [Mn M1]; [apply BU|apply BU|apply BN|apply BN]; auto. }
 assert (Q5: forall h j, (h<4)%nat -> (j<4)%nat -> bd (r-5*d) (Q S h j) (mo 1 0 0)). { intros h j Hh Hj. apply (bB Y s xi B BY). apply (bdr0 C r d Hd Hr 5); try lra. now apply (g_Q _ _ _ _ _ _ _ _ G). }
 assert (Beq: forall i j, (i<4)%nat -> (j<4)%nat -> bd (r-5*d) (eq' i j) (mo 43 0 1)).
 { intros i j Hi Hj. apply (b_eq CB (fun p => eQ S i j p-s4 (fun h p => (Mn i h p-M1 S i h p)*Q S h j p) p)). intro p. unfold eQ,eq',s4. ring. apply (O_n Y s xi HY Hs Hx CB _ _ 42). apply (O_w Y s xi HY Hs Hx CB _ 0 0 1); try lia. apply (bdr0 C r d Hd Hr 5); try lra. rewrite <- m001. now apply (g_eQ _ _ _ _ _ _ _ _ G). apply (O_4 Y s xi HY Hs Hx CB _ 41). intros h Hh. apply (O_m Y s xi CB _ _ 40 0 1 1 0 0). now apply BM. now apply Q5. }
 assert (Bet: forall c c', (c<2)%nat -> (c'<2)%nat -> cb (et' c c') (mo 26 0 1)).
 { intros c c' Hc' Hc''. apply (b_eq C (fun l => eT S c c' l-s2 (fun e l => Ti S e c' l*H c e l) l)). intro l. unfold eT,et',T',s2. ring. apply (O_n Y s xi HY Hs Hx C _ _ 25). apply (O_w Y s xi HY Hs Hx C _ 0 0 1); try lia. rewrite <- m001. now apply (g_eT _ _ _ _ _ _ _ _ G). apply (O_2 Y s xi HY Hs Hx C _ 24). intros e' He'. apply (TiO C om Y s xi HY Hs Hx Ps r B a0 S BY G); auto. now apply HB. }
 assert (sm: forall k m j k', (k<=k')%nat -> mo k m j<=mo k' 0 j) by (intros; apply (mo_le Y s xi HY Hs Hx); lia).
 exists (ST (K0' S D0) (K1' S D1) (U0' S E0) Un1 (N0' S E0 q0 p0) Nn1 Qn (T' S H) Tn). split.
 - constructor; cbn [K0 K1 U0 U1 N0 N1 Q T Ti].
   + intros i Hi. apply (bdr C r d Hd Hr 2 5); try lra. now apply (K0'b C om Y s xi Ps r d B a0 S Hd Hr G D0 D1 H0).
   + intros i c Hi Hc'. apply (b_le_ _ _ (B+mo 13 1 1)). pose proof (sm 13%nat 1%nat 1%nat 45%nat ltac:(lia)). lra. apply (bdr C r d Hd Hr 3 5); try lra. now apply (U0'b C om Y s xi Ps r d B a0 S Hd Hr G D0 D1 E0 E1 HD).
   + intros i c Hi Hc'. apply (b_le_ _ _ (B+mo 13 1 1)). pose proof (sm 13%nat 1%nat 1%nat 45%nat ltac:(lia)). lra. apply (bdr C r d Hd Hr 3 5); try lra. now apply (U1'b C om Y s xi Ps r d B a0 S Hd Hr G D0 D1 E0 E1 HD).
   + intros i c Hi Hc'. apply (b_le_ _ _ (B+mo 40 0 1)). pose proof (sm 40%nat 0%nat 1%nat 45%nat ltac:(lia)). lra. apply (ca_add _ CB (N0 S i c) (Z0 S E0 q0 p0 i c)). apply (bdr0 C r d Hd Hr 5); try lra. now apply (g_N0 _ _ _ _ _ _ _ _ G). now apply BZ.
   + intros i c Hi Hc'. apply (b_le_ _ _ (B+mo 40 0 1)). pose proof (sm 40%nat 0%nat 1%nat 45%nat ltac:(lia)). lra. apply (ca_add _ CB (N1 S i c) (Z1 S E1 q1 p1 i c)). apply (bdr0 C r d Hd Hr 5); try lra. now apply (g_N1 _ _ _ _ _ _ _ _ G). now apply BZ.
   + intros h j Hh Hj. apply (ca_add _ CB (Q S h j) (s4 (fun i p => Q S h i p*eq' i j p))). apply (bdr0 C r d Hd Hr 5); try lra. now apply (g_Q _ _ _ _ _ _ _ _ G). apply (O_4 Y s xi HY Hs Hx CB _ 44). intros i Hi. apply (O_m Y s xi CB _ _ 1 0 0 43 0 1). now apply Q5. now apply Beq.
   + intros c c' Hc' Hc''. apply (b_le C _ (B*(s*s)+mo 23 2 1)). replace (mo 23 2 1) with (mo 23 0 1*(s*s)) by (unfold Ordre.mo; cbn [pow]; ring). rewrite <- Rmult_plus_distr_r. apply Rmult_le_compat_r. nra. pose proof (sm 23%nat 0%nat 1%nat 45%nat ltac:(lia)). lra. apply (ca_add _ C (T S c c') (H c c')). now apply (g_T _ _ _ _ _ _ _ _ G). now apply HB.
   + intros c c' Hc' Hc''. apply (b_le C _ (B+mo 28 0 1)). pose proof (sm 28%nat 0%nat 1%nat 45%nat ltac:(lia)). lra. apply (b_eq C (fun l => s*s*Ti S c c' l+s2 (fun e l => (s*s*Ti S c e l)*et' e c' l) l)). intro l. unfold Tn,s2. ring. apply (ca_add _ C (fun l => s*s*Ti S c c' l) (s2 (fun e l => (s*s*Ti S c e l)*et' e c' l))). now apply (g_Ti _ _ _ _ _ _ _ _ G). apply (O_2 Y s xi HY Hs Hx C _ 27). intros e' He'. apply (O_m Y s xi C _ _ 1 0 0 26 0 1). apply (b_le C _ B). apply (BO Y s xi B BY). now apply (g_Ti _ _ _ _ _ _ _ _ G). now apply Bet.
   + intros i c Hi Hc'. now apply (U0'd om Y s xi Ps r d B a0 S G D0 D1 E0 E1 HD).
   + intros i c Hi Hc'. now apply (U1'd om Y s xi Ps r d B a0 S G D0 D1 E0 E1 HD).
   + intros i l x Hi. rewrite <- ref0. now apply (K0'p om Y s xi Ps r d B a0 S G D0 D1 H0).
   + intros i l x Hi. now apply (K1'p om Y s xi Ps r d B a0 S G D0 D1 H0).
   + intros i c l x Hi Hc'. rewrite <- ref0. now apply PN.
   + intros i c l x Hi Hc'. now apply PN.
   + intros j Hj. apply (b_le_ _ _ (mo 30 3 2)). replace (s*s*s*mo 87 0 2) with (mo 87 3 2) by (unfold Ordre.mo; cbn [pow]; ring). apply (mo_le Y s xi HY Hs Hx); lia. apply (bdr C r d Hd Hr 2 5); try lra. now apply HE.
   + intros j c Hj Hc'. apply (b_le_ _ _ (mo 58 2 2)). replace (s*s*mo 87 0 2) with (mo 87 2 2) by (unfold Ordre.mo; cbn [pow]; ring). apply (mo_le Y s xi HY Hs Hx); lia. now apply EN.
   + intros i j Hi Hj. apply (b_eq CB (s4 (fun k p => eq' i k p*eq' k j p))).
     2:{ apply (O_w Y s xi HY Hs Hx CB _ 87 0 2); try lia. apply (O_4 Y s xi HY Hs Hx CB _ 86). intros k Hk. apply (O_m Y s xi CB _ _ 43 0 1 43 0 1); now apply Beq. }
     intro p. unfold eQ.
     symmetry. change (dl i j-s4 (fun h p => Mn i h p*Qn h j p) p = s4 (fun k p => eq' i k p*eq' k j p) p).
     assert (Key: forall f:nat->R, dl i j-(Mn i 0%nat p*(Q S 0 j p+(Q S 0 0 p*f 0%nat+Q S 0 1 p*f 1%nat+Q S 0 2 p*f 2%nat+Q S 0 3 p*f 3%nat))+Mn i 1%nat p*(Q S 1 j p+(Q S 1 0 p*f 0%nat+Q S 1 1 p*f 1%nat+Q S 1 2 p*f 2%nat+Q S 1 3 p*f 3%nat))+Mn i 2%nat p*(Q S 2 j p+(Q S 2 0 p*f 0%nat+Q S 2 1 p*f 1%nat+Q S 2 2 p*f 2%nat+Q S 2 3 p*f 3%nat))+Mn i 3%nat p*(Q S 3 j p+(Q S 3 0 p*f 0%nat+Q S 3 1 p*f 1%nat+Q S 3 2 p*f 2%nat+Q S 3 3 p*f 3%nat)))
       = eq' i j p-((dl i 0-eq' i 0%nat p)*f 0%nat+(dl i 1-eq' i 1%nat p)*f 1%nat+(dl i 2-eq' i 2%nat p)*f 2%nat+(dl i 3-eq' i 3%nat p)*f 3%nat)) by (intro f; unfold eq',s4; ring).
     specialize (Key (fun k => eq' k j p)). cbv beta in Key. unfold Qn,s4. cbv beta. eapply eq_trans; [exact Key|].
     destruct i as [|[|[|[|i]]]]; try lia; unfold dl; cbn [Nat.eqb]; ring.
   + intros c c' Hc' Hc''. apply (b_eq C (s2 (fun k l => et' c k l*et' k c' l))).
     2:{ apply (O_w Y s xi HY Hs Hx C _ 53 0 2); try lia. apply (O_2 Y s xi HY Hs Hx C _ 52). intros k Hk. apply (O_m Y s xi C _ _ 26 0 1 26 0 1); now apply Bet. }
     intro l. unfold eT. cbn [T Ti].
     assert (Key: forall f:nat->R, dl c c'-(T' S H c 0 l*(Ti S 0 c' l+(Ti S 0 0 l*f 0%nat+Ti S 0 1 l*f 1%nat))+T' S H c 1 l*(Ti S 1 c' l+(Ti S 1 0 l*f 0%nat+Ti S 1 1 l*f 1%nat))) = et' c c' l-((dl c 0-et' c 0%nat l)*f 0%nat+(dl c 1-et' c 1%nat l)*f 1%nat)) by (intro f; unfold et',s2; ring).
     specialize (Key (fun k => et' k c' l)). cbv beta in Key. unfold Tn,s2. cbv beta. symmetry. eapply eq_trans; [exact Key|]. destruct c as [|[|c]]; try lia; unfold dl; cbn [Nat.eqb]; ring.
 - intros i Hi. split. apply (b_eq CB (D0 i)). intro p. cbn [K0]. unfold K0'. ring. apply w12. now apply H0. apply (b_eq CB (D1 i)). intro p. cbn [K1]. unfold K1'. ring. apply w12. now apply H0.
Qed.
End C.
