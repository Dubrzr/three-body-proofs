(* Le point equilateral exact LL, tous les angles, les trois changements de signes ; puis tout triangle equilateral. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool Classical. From Coquelicot Require Import Coquelicot. Require Import Outil26 Gen5 Base30 Chaine30 Conc30 Lisse30 Exis30 Euler30 Etat30 Rot30 Triple30 Spin31 Exis31 Conc31 Rel31 Relie31 Coupe31 Deck31 RotS31 Seg31 Tour31 Cert31 Iso31 Hopf31 Data31 Lagr31 Angle31. Open Scope R_scope.
Notation aS := (atteintS 1 1 1).
Definition qL := 112/156*(1+sqrt 3)/2.
Definition LL : vec := ptw (112/156) 0 qL (-qL).
Lemma w3 : sqrt 3*sqrt 3 = 3 /\ 1.73205<=sqrt 3<=1.73206.
Proof. assert (E: sqrt 3*sqrt 3 = 3) by (apply sqrt_sqrt; lra). split; auto. pose proof (sqrt_pos 3) as P. split; apply Rnot_lt_le; intro N. assert (sqrt 3*sqrt 3<1.73205*1.73205) by (apply Rmult_le_0_lt_compat; lra). lra. assert (1.73206*1.73206<sqrt 3*sqrt 3) by (apply Rmult_le_0_lt_compat; lra). lra. Qed.
Lemma qL2 : 0<qL /\ 0.96184<=qL*qL<=0.96185. Proof. destruct w3 as [E B]. split. unfold qL. lra. unfold qL. replace (112/156*(1+sqrt 3)/2*(112/156*(1+sqrt 3)/2)) with (112/156*(112/156)/4*(1+2*sqrt 3+sqrt 3*sqrt 3)) by field. rewrite E. lra. Qed.
Lemma pq_l p q : let z := ptw p 0 q (-q) in l1 0 z = p*p/2 /\ l2 0 z = -(q*q) /\ l1 1 z = p*p/2 /\ l2 1 z = q*q /\ l1 2 z = p*q /\ l2 2 z = -(p*q).
Proof. intro z. unfold z. destruct (ptw_l p 0 q (-q)) as [-> [-> [-> [-> [-> ->]]]]]. repeat split; field. Qed.
Lemma pq_s p q : let z := ptw p 0 q (-q) in s1 0 z = p*p*(p*p)/4-q*q*(q*q) /\ s2 0 z = -(p*p*(q*q)) /\ s1 1 z = p*p*(p*p)/4-q*q*(q*q) /\ s2 1 z = p*p*(q*q) /\ s1 2 z = 0 /\ s2 2 z = -(2*(p*p)*(q*q)).
Proof. intro z. unfold z,ptw. cbn [s1 s2]. repeat split; field. Qed.
Lemma pq_relS p q : 0<p -> 0<q -> relS (ptw p 0 q (-q)).
Proof. intros Hp Hq. apply ptw_relS. unfold nzw. assert (0<p*p) by now apply Rmult_lt_0_compat. assert (0<q*q) by now apply Rmult_lt_0_compat. repeat split.
 - replace ((p^2-0^2+q^2-(-q)^2)^2+(2*(p*0+q*-q))^2) with (p*p*(p*p)+4*(q*q*(q*q))) by ring. assert (0<p*p*(p*p)) by now apply Rmult_lt_0_compat. assert (0<q*q*(q*q)) by now apply Rmult_lt_0_compat. lra.
 - replace ((p^2-0^2-q^2+(-q)^2)^2+(2*(p*0-q*-q))^2) with (p*p*(p*p)+4*(q*q*(q*q))) by ring. assert (0<p*p*(p*p)) by now apply Rmult_lt_0_compat. assert (0<q*q*(q*q)) by now apply Rmult_lt_0_compat. lra.
 - replace ((p*q-0*-q)^2+(p*-q+0*q)^2) with (2*(p*p*(q*q))) by ring. assert (0<p*p*(q*q)) by now apply Rmult_lt_0_compat. lra. Qed.
Lemma LL_relS : relS LL. Proof. apply pq_relS. lra. exact (proj1 qL2). Qed.
Lemma EE_e : EE = ptw (112/156) (0/156) (153/156) (-153/156). Proof. reflexivity. Qed.
Definition E' : vec := ptw (112/156) 0 (153/156) (-(153/156)).
Lemma EE' : exS E' EE. Proof. rewrite EE_e. replace (0/156) with 0 by field. replace (-153/156) with (-(153/156)) by field. apply exS_r. Qed.
Lemma conn : exists Mc, 0<=Mc /\ forall dl h, 0<=dl -> 0<=h -> aS dl h LL EE (0.0005+Mc*(dl+h)).
Proof. destruct qL2 as [q0 Hq]. set (Q := qL*qL) in *. pose proof LL_relS as RL. assert (RE: relS E') by (apply pq_relS; lra).
 destruct (pq_s (112/156) qL) as [a0 [b0 [a1 [b1 [a2 b2]]]]]. destruct (pq_s (112/156) (153/156)) as [a0' [b0' [a1' [b1' [a2' b2']]]]]. fold LL in a0,b0,a1,b1,a2,b2. fold E' in a0',b0',a1',b1',a2',b2'. fold Q in a0,b0,a1,b1,a2,b2.
 destruct (pq_l (112/156) qL) as [c0 [d0 [c1 [d1 [c2 d2]]]]]. destruct (pq_l (112/156) (153/156)) as [c0' [d0' [c1' [d1' [c2' d2']]]]]. fold LL in c0,d0,c1,d1,c2,d2. fold E' in c0',d0',c1',d1',c2',d2'. fold Q in d0,d1.
 set (D := 153/156*(153/156)-Q). assert (HD: 0<=D<=0.00007) by (unfold D; lra).
 assert (N0: nd 0 LL E' = D^2*((153/156*(153/156)+Q)^2+(112/156*(112/156)*(112/156*(112/156))))). { unfold nd. destruct (dfr_s 0 LL E') as [-> ->]. rewrite a0,b0,a0',b0'. unfold D. field. }
 assert (N1: nd 1 LL E' = D^2*((153/156*(153/156)+Q)^2+(112/156*(112/156)*(112/156*(112/156))))). { unfold nd. destruct (dfr_s 1 LL E') as [-> ->]. rewrite a1,b1,a1',b1'. unfold D. field. }
 assert (N2: nd 2 LL E' = D^2*(4*(112/156*(112/156)*(112/156*(112/156))))). { unfold nd. destruct (dfr_s 2 LL E') as [-> ->]. rewrite a2,b2,a2',b2'. unfold D. field. }
 assert (HD2: 0<=D^2<=0.0000000049). { split. apply pow2_ge_0. replace (0.0000000049) with ((0.00007)*(0.00007)) by lra. replace (D^2) with (D*D) by ring. apply Rmult_le_compat; lra. }
 assert (HQ2: (153/156*(153/156)+Q)^2<=4). { replace 4 with (2*2) by ring. replace ((153/156*(153/156)+Q)^2) with ((153/156*(153/156)+Q)*(153/156*(153/156)+Q)) by ring. apply Rmult_le_compat; lra. }
 assert (B: forall e, (e<3)%nat -> 0<=nd e LL E'<=0.000000025).
 { assert (P0: 0<=(153/156*(153/156)+Q)^2) by apply pow2_ge_0. assert (G: forall k, 0<=k<=5 -> 0<=D^2*k<=0.000000025). { intros k Hk. split. apply Rmult_le_pos; lra. apply Rle_trans with (0.0000000049*5). apply Rmult_le_compat; lra. lra. }
   intros [|[|[|e]]] He; [rewrite N0|rewrite N1|rewrite N2|lia]; apply G; split; try lra. }
 assert (S: forall e, (e<3)%nat -> 0.98<=ns e LL^2 /\ 0.98<=ns e E'^2).
 { assert (q4: 0.92513<=Q*Q). { replace 0.92513 with (0.92513/0.96184*0.96184) by lra. apply Rmult_le_compat; lra. }
   intros [|[|[|e]]] He; [rewrite !nsq,a0,b0,a0',b0'|rewrite !nsq,a1,b1,a1',b1'|rewrite !nsq,a2,b2,a2',b2'|lia]; split; try lra.
   - replace ((112/156*(112/156)*(112/156*(112/156))/4-Q*Q)^2+(-(112/156*(112/156)*Q))^2) with ((112/156*(112/156)*(112/156*(112/156))/4+Q*Q)^2) by field. replace 0.98 with (0.98/0.991*0.991) by lra. replace ((112/156*(112/156)*(112/156*(112/156))/4+Q*Q)^2) with ((112/156*(112/156)*(112/156*(112/156))/4+Q*Q)*(112/156*(112/156)*(112/156*(112/156))/4+Q*Q)) by ring. apply Rmult_le_compat; lra.
   - replace ((112/156*(112/156)*(112/156*(112/156))/4-Q*Q)^2+(112/156*(112/156)*Q)^2) with ((112/156*(112/156)*(112/156*(112/156))/4+Q*Q)^2) by field. replace 0.98 with (0.98/0.991*0.991) by lra. replace ((112/156*(112/156)*(112/156*(112/156))/4+Q*Q)^2) with ((112/156*(112/156)*(112/156*(112/156))/4+Q*Q)*(112/156*(112/156)*(112/156*(112/156))/4+Q*Q)) by ring. apply Rmult_le_compat; lra. }
 exists (0.0006). split. lra. intros dl h dl0 h0. apply (aS_ext 1 1 1 dl h (rotS 0 LL) (rotS (0+0) E')). apply rotS_0. replace (0+0) with 0 by ring. eapply exS_t. apply rotS_0. apply EE'.
 eapply aS_le; [|apply (segR dl h LL E' 0 0 (0.0001) (fun _ => 11/10) (fun _ => 0) (fun _ => 2)); auto].
 - rewrite K1_nd. unfold t3. pose proof (B 0%nat ltac:(lia)). pose proof (B 1%nat ltac:(lia)). pose proof (B 2%nat ltac:(lia)). rewrite N0 in H. rewrite N1 in H0. rewrite N2 in H1. rewrite N0,N1,N2.
   assert (Z0: D^2*((153/156*(153/156)+Q)^2+(112/156*(112/156)*(112/156*(112/156))))<=0.0000000049*(4+0.27)) by (apply Rmult_le_compat; try lra; apply Rplus_le_le_0_compat; [apply pow2_ge_0|lra]). assert (Z2: D^2*(4*(112/156*(112/156)*(112/156*(112/156))))<=0.0000000049*(4*0.27)) by (apply Rmult_le_compat; lra). lra.
 - intros [|[|[|e]]] He; unfold dt; [rewrite c0,d0,c0',d0'|rewrite c1,d1,c1',d1'|rewrite c2,d2,c2',d2'|lia]; lra.
 - unfold xi,LL,E',wa,wb,wc,wd,ptw. lra.
 - lra.
 - intros e He t Ht. pose proof (nl e LL E' t) as Nl. destruct (S e He) as [s_ s_']. pose proof (B e He) as Bn. pose proof (entre (ns e LL^2) (ns e E'^2) (nd e LL E') t (proj1 Bn) Ht) as [En _]. rewrite <- Nl in En. assert (L9: 0.9<=ns e (ligne LL E' t)^2). { eapply Rle_trans; [|exact En]. unfold Rmin. destruct (Rle_dec (ns e LL^2) (ns e E'^2)); lra. }
   set (r := ns e (ligne LL E' t)) in *. assert (r1: 0<=r) by apply sqrt_pos. assert (r2: 0.94<=r). { apply Rnot_lt_le. intro N. assert (r*r<0.94*0.94) by (apply Rmult_le_0_lt_compat; lra). lra. } split.
   + rewrite Rmult_0_l,Rminus_0_r. apply (Rmult_le_reg_r r). lra. rewrite Rinv_l by lra. lra.
   + apply (Rmult_le_reg_r (r^2)). lra. rewrite Rinv_l by lra. lra. Qed.
