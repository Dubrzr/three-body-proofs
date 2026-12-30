(* Resultat XLI. Enonce final : une configuration centrale dont tous les corps sont sur un cercle centre au centre de masse
   est un polygone regulier a masses egales, quel que soit le nombre n de corps (question d'Alain Chenciner). *)
From Coq Require Import Reals Lra Lia Psatz ZArith Arith. From Coquelicot Require Import Coquelicot. Require Import Expo41 Ecarts41 Images41 Fractions41 Coeur41 Densite41 Miroir41 Tri41 Plan41. Open Scope R_scope.
(* som u n = u 0 + ... + u (n-1), definie dans Ecarts41.v *)
Definition distance (x y:nat->R) i k := sqrt ((x k-x i)^2+(y k-y i)^2).
(* attraction de Newton subie par le corps i : somme des m_k (q_k-q_i)/|q_k-q_i|^3 pour k different de i *)
Definition attraction_x n (m x y:nat->R) i := som (fun k=>if Nat.eq_dec k i then 0 else m k*((x k-x i)/distance x y i k^3)) n.
Definition attraction_y n (m x y:nat->R) i := som (fun k=>if Nat.eq_dec k i then 0 else m k*((y k-y i)/distance x y i k^3)) n.
Section G.
Variables (n:nat)(m x y:nat->R)(cx cy r la:R).
Hypothesis n2 : (2<=n)%nat. Hypothesis r0 : 0<=r. Hypothesis mp : forall i, (i<n)%nat -> 0<m i.
Hypothesis Dis : forall i k, (i<n)%nat -> (k<n)%nat -> i<>k -> (x i,y i)<>(x k,y k).
Hypothesis Cer : forall i, (i<n)%nat -> (x i-cx)^2+(y i-cy)^2 = r^2.
Hypothesis Cen : forall i, (i<n)%nat -> attraction_x n m x y i = -la*(x i-cx) /\ attraction_y n m x y i = -la*(y i-cy).
Lemma rp : 0<r.
Proof. destruct r0 as [h|e]; auto. exfalso. pose proof (Cer 0%nat ltac:(lia)) as a. pose proof (Cer 1%nat ltac:(lia)) as b. rewrite <-e in a, b. assert (Z: forall u v, u^2+v^2 = 0^2 -> u = 0 /\ v = 0) by (intros u v h; split; nra). apply Z in a, b. apply (Dis 0%nat 1%nat); try lia. f_equal; lra. Qed.
Definition th i := ang r (x i-cx) (y i-cy).
Lemma th_ok i : (i<n)%nat -> 0<=th i<2*PI /\ x i-cx = r*cos (th i) /\ y i-cy = r*sin (th i). Proof. intro H. apply ang_ok. apply rp. auto. Qed.
Lemma th_dis i k : (i<n)%nat -> (k<n)%nat -> i<>k -> th i<>th k.
Proof. intros a b N e. destruct (th_ok i a) as [_ [u v]]. destruct (th_ok k b) as [_ [u' v']]. rewrite <-e in u', v'. apply (Dis i k a b N). f_equal; lra. Qed.
Definition ligne (h:R->R) i := som (fun k=>if Nat.eq_dec k i then 0 else m k*h (dp (th i) (th k))) n.
Lemma terme i k : (i<n)%nat -> (k<n)%nat -> k<>i -> let d := distance x y i k in
 (x k-x i)/d^3*cos (th i)+(y k-y i)/d^3*sin (th i) = -ff (dp (th i) (th k))/(2*r^2) /\ (y k-y i)/d^3*cos (th i)-(x k-x i)/d^3*sin (th i) = -fd (dp (th i) (th k))/r^2.
Proof. intros a b N d. destruct (th_ok i a) as [A [u v]]. destruct (th_ok k b) as [B [u' v']]. pose proof (composantes r (th i) (th k) rp A B (th_dis i k a b (not_eq_sym N))) as C. cbv zeta in C. rewrite <-u, <-v, <-u', <-v' in C. unfold d, distance. replace (x k-cx-(x i-cx)) with (x k-x i) in C by ring. replace (y k-cy-(y i-cy)) with (y k-y i) in C by ring. exact C. Qed.
Lemma ligne_R i : (i<n)%nat -> ligne ff i = 2*la*r^3.
Proof. intro a. destruct (Cen i a) as [X Y]. destruct (th_ok i a) as [_ [u v]]. rewrite u in X. rewrite v in Y. pose proof rp as rp. assert (E: attraction_x n m x y i*cos (th i)+attraction_y n m x y i*sin (th i) = -la*r). { rewrite X, Y. pose proof (sin2_cos2 (th i)) as q. unfold Rsqr in q. transitivity (-la*r*(sin (th i)*sin (th i)+cos (th i)*cos (th i))). ring. rewrite q. ring. }
 assert (F: attraction_x n m x y i*cos (th i)+attraction_y n m x y i*sin (th i) = -/(2*r^2)*ligne ff i).
 { unfold attraction_x, attraction_y, ligne. rewrite (Rmult_comm _ (cos (th i))), (Rmult_comm _ (sin (th i))), <-!som_scal, <-som_plus. apply som_ext. intros k Hk. destruct (Nat.eq_dec k i) as [e|e]. ring. destruct (terme i k a Hk e) as [t _]. cbv zeta in t. transitivity (m k*((x k-x i)/distance x y i k^3*cos (th i)+(y k-y i)/distance x y i k^3*sin (th i))). ring. rewrite t. unfold Rdiv. ring. }
 rewrite F in E. apply Rmult_eq_reg_l with (-/(2*r^2)). rewrite E. field. lra. apply Ropp_neq_0_compat, Rinv_neq_0_compat. apply Rgt_not_eq. apply Rmult_lt_0_compat. lra. now apply pow_lt. Qed.
Lemma ligne_T i : (i<n)%nat -> ligne fd i = 0.
Proof. intro a. destruct (Cen i a) as [X Y]. destruct (th_ok i a) as [_ [u v]]. rewrite u in X. rewrite v in Y. pose proof rp as rp. assert (E: attraction_y n m x y i*cos (th i)-attraction_x n m x y i*sin (th i) = 0) by (rewrite X, Y; ring).
 assert (F: attraction_y n m x y i*cos (th i)-attraction_x n m x y i*sin (th i) = -/r^2*ligne fd i).
 { unfold attraction_x, attraction_y, ligne, Rminus. rewrite <-Ropp_mult_distr_r_reverse. rewrite (Rmult_comm _ (cos (th i))), (Rmult_comm _ (-sin (th i))), <-!som_scal, <-som_plus. apply som_ext. intros k Hk. destruct (Nat.eq_dec k i) as [e|e]. ring. destruct (terme i k a Hk e) as [_ t]. cbv zeta in t. transitivity (m k*((y k-y i)/distance x y i k^3*cos (th i)-(x k-x i)/distance x y i k^3*sin (th i))). unfold Rminus. ring. rewrite t. unfold Rdiv. ring. }
 rewrite F in E. apply Rmult_eq_reg_l with (-/r^2). rewrite E. ring. apply Ropp_neq_0_compat, Rinv_neq_0_compat, pow_nonzero. lra. Qed.
Section O.
Variable s:nat->nat. Hypothesis s1 : forall k, (k<n)%nat -> (s k<n)%nat. Hypothesis s2 : forall k q, (k<n)%nat -> (q<n)%nat -> s k = s q -> k = q. Hypothesis s3 : forall a b, (a<b)%nat -> (b<n)%nat -> th (s a)<th (s b).
Let j := (n-2)%nat. Let N := (#j+2)%Z.
Lemma Nn : N = #n. Proof. unfold N, j. lia. Qed.
Definition rg k := Z.to_nat (k mod #n)%Z.
Definition t k := th (s (rg k))+2*PI*IZR (k/#n)%Z.
Definition w k := m (s (rg k)).
Lemma rg_b k : (rg k<n)%nat. Proof. unfold rg. pose proof (Z.mod_pos_bound k (#n) ltac:(lia)). lia. Qed.
Lemma decomp a z : (a<n)%nat -> rg (#a+z*#n)%Z = a /\ ((#a+z*#n)/#n)%Z = z.
Proof. intro H. unfold rg. rewrite Z.mod_add, Z.mod_small by lia. split. lia. rewrite Z.div_add, Z.div_small by lia. lia. Qed.
Lemma ecrit k : k = (#(rg k)+(k/#n)*#n)%Z. Proof. unfold rg. pose proof (Z.mod_pos_bound k (#n) ltac:(lia)). rewrite Z2Nat.id by lia. pose proof (Z.div_mod k (#n) ltac:(lia)). lia. Qed.
Lemma t_dec a z : (a<n)%nat -> t (#a+z*#n)%Z = th (s a)+2*PI*IZR z. Proof. intro H. unfold t. destruct (decomp a z H) as [-> ->]. reflexivity. Qed.
Lemma w_dec a z : (a<n)%nat -> w (#a+z*#n)%Z = m (s a). Proof. intro H. unfold w. destruct (decomp a z H) as [-> _]. reflexivity. Qed.
Lemma T1 k : t k<t (k+1)%Z.
Proof. pose proof (rg_b k) as B. rewrite (ecrit k). set (a:=rg k) in *. set (z:=(k/#n)%Z). rewrite t_dec by auto. destruct (Nat.eq_dec (S a) n) as [e|e].
 replace (#a+z*#n+1)%Z with (#0+(z+1)*#n)%Z by lia. rewrite t_dec, plus_IZR by lia. destruct (th_ok (s a) (s1 a B)) as [b1 _]. destruct (th_ok (s 0%nat) (s1 0%nat ltac:(lia))) as [b2 _]. lra.
 replace (#a+z*#n+1)%Z with (#(S a)+z*#n)%Z by lia. rewrite t_dec by lia. pose proof (s3 a (S a) ltac:(lia) ltac:(lia)). lra. Qed.
Lemma T2 k : t (k+N)%Z = t k+2*PI.
Proof. rewrite Nn. pose proof (rg_b k) as B. rewrite (ecrit k). set (a:=rg k) in *. set (z:=(k/#n)%Z). replace (#a+z*#n+#n)%Z with (#a+(z+1)*#n)%Z by ring. rewrite !t_dec, plus_IZR by auto. ring. Qed.
Lemma T3 k : 0<w k. Proof. apply mp, s1, rg_b. Qed.
Lemma T4 k : w (k+N)%Z = w k. Proof. rewrite Nn. pose proof (rg_b k) as B. rewrite (ecrit k). set (a:=rg k) in *. set (z:=(k/#n)%Z). replace (#a+z*#n+#n)%Z with (#a+(z+1)*#n)%Z by ring. now rewrite !w_dec. Qed.
Lemma reindex (h:R->R) i : som (fun k=>w (i+1+#k)%Z*h (t (i+1+#k)%Z-t i)) (S j) = ligne h (s (rg i)).
Proof. pose proof (rg_b i) as B. set (a:=rg i) in *. set (z:=(i/#n)%Z). assert (Ei: i = (#a+z*#n)%Z) by apply ecrit.
 set (G:=fun b:nat=>m (s b)*h (dp (th (s a)) (th (s b)))).
 assert (L: som (fun k=>w (i+1+#k)%Z*h (t (i+1+#k)%Z-t i)) (S j) = som (fun k=>G (a+1+k)%nat) (n-1-a)+som G a).
 { replace (S j) with ((n-1-a)+a)%nat by (unfold j; lia). rewrite som_plage. f_equal; apply som_ext; intros k Hk; unfold G.
   replace (i+1+#k)%Z with (#(a+1+k)+z*#n)%Z by lia. rewrite w_dec, t_dec by lia. rewrite Ei, t_dec by auto. do 2 f_equal. unfold dp. pose proof (s3 a (a+1+k) ltac:(lia) ltac:(lia)). destruct (Rlt_dec (th (s a)) (th (s (a+1+k)%nat))); [ring|lra].
   replace (i+1+#(n-1-a+k))%Z with (#k+(z+1)*#n)%Z by lia. rewrite w_dec, t_dec by lia. rewrite Ei, t_dec, plus_IZR by auto. do 2 f_equal. unfold dp. pose proof (s3 k a ltac:(lia) ltac:(lia)). destruct (Rlt_dec (th (s a)) (th (s k))); [lra|ring]. }
 rewrite L. unfold ligne. rewrite <-(som_perm (fun k=>if Nat.eq_dec k (s a) then 0 else m k*h (dp (th (s a)) (th k))) s n s1 s2). cbv beta.
 rewrite (som_ext (fun k=>if Nat.eq_dec (s k) (s a) then 0 else m (s k)*h (dp (th (s a)) (th (s k)))) (fun k=>if Nat.eq_dec k a then 0 else G k) n). 2:{ intros k Hk. destruct (Nat.eq_dec (s k) (s a)) as [e|e]; destruct (Nat.eq_dec k a) as [f|f]; auto. exfalso. apply f. auto. exfalso. apply e. now rewrite f. }
 assert (Zn: som (fun k=>if Nat.eq_dec k a then 0 else G k) n = som G a+som (fun k=>G (a+1+k)%nat) (n-1-a)).
 { transitivity (som (fun k=>if Nat.eq_dec k a then 0 else G k) (a+(1+(n-1-a)))). f_equal. lia. rewrite !som_plage. cbn [som]. rewrite Nat.add_0_r. destruct (Nat.eq_dec a a) as [_|F]; [|contradiction].
   rewrite (som_ext (fun k=>if Nat.eq_dec k a then 0 else G k) G a) by (intros k Hk; destruct (Nat.eq_dec k a); [lia|reflexivity]).
   rewrite (som_ext (fun k=>if Nat.eq_dec (a+(1+k)) a then 0 else G (a+(1+k))%nat) (fun k=>G (a+1+k)%nat)) by (intros k Hk; destruct (Nat.eq_dec (a+(1+k)) a); [lia|f_equal; lia]). ring. }
 rewrite Zn. ring. Qed.
Theorem range : (forall i k, (i<n)%nat -> (k<n)%nat -> m i = m k) /\ forall k, (k<n)%nat -> th (s k) = th (s 0%nat)+2*PI*INR k/INR n.
Proof. destruct (cyclique j t w (2*la*r^3) T1 T2 T3 T4) as [R W]. intro i. rewrite reindex. apply ligne_R, s1, rg_b. intro i. rewrite reindex. apply ligne_T, s1, rg_b. fold N in R. rewrite Nn, <-INR_IZR_INZ in R.
 assert (wk: forall k, (k<n)%nat -> w (#k) = m (s k)) by (intros k Hk; replace (#k) with (#k+0*#n)%Z by lia; now rewrite w_dec). assert (tk: forall k, (k<n)%nat -> t (#k) = th (s k)) by (intros k Hk; replace (#k) with (#k+0*#n)%Z by lia; rewrite t_dec by auto; ring).
 split. intros i k Hi Hk. destruct (surj s n s1 s2 i Hi) as [a [Ha <-]]. destruct (surj s n s1 s2 k Hk) as [b [Hb <-]]. rewrite <-!wk by auto. apply W.
 intros k Hk. assert (n0: 0<INR n) by (apply lt_0_INR; lia). assert (A: forall q, t (#q) = t 0%Z+2*PI*INR q/INR n). { induction q as [|q IH]. simpl. field. lra. replace (#(S q)) with (#q+1)%Z by lia. pose proof (R (#q)). rewrite S_INR. replace (2*PI*(INR q+1)/INR n) with (2*PI*INR q/INR n+2*PI/INR n) by (field; lra). lra. }
 rewrite <-(tk k Hk), <-(tk 0%nat ltac:(lia)). apply A. Qed.
End O.
Theorem general : (forall i k, (i<n)%nat -> (k<n)%nat -> m i = m k) /\ exists (a:R)(s:nat->nat), (forall k, (k<n)%nat -> (s k<n)%nat) /\ (forall k q, (k<n)%nat -> (q<n)%nat -> s k = s q -> k = q) /\
 forall k, (k<n)%nat -> x (s k) = cx+r*cos (a+2*PI*INR k/INR n) /\ y (s k) = cy+r*sin (a+2*PI*INR k/INR n).
Proof. destruct (ranger th n th_dis) as [s [s1 [s2 s3]]]. destruct (range s s1 s2 s3) as [M A]. split; auto. exists (th (s 0%nat)), s. repeat split; auto; destruct (th_ok (s k) (s1 k H)) as [_ [u v]]; rewrite <-A by auto; lra. Qed.
End G.
(* La reponse a la question de Chenciner, pour tout n *)
Theorem chenciner (n:nat)(m x y:nat->R)(r la:R) :
 (2<=n)%nat -> 0<=r -> (forall i, (i<n)%nat -> 0<m i) ->
 (forall i k, (i<n)%nat -> (k<n)%nat -> i<>k -> (x i,y i)<>(x k,y k)) ->
 let M := som m n in let cx := som (fun k=>m k*x k) n/M in let cy := som (fun k=>m k*y k) n/M in              (* centre de masse *)
 (forall i, (i<n)%nat -> (x i-cx)^2+(y i-cy)^2 = r^2) ->                                                        (* sur un cercle centre au centre de masse *)
 (forall i, (i<n)%nat -> attraction_x n m x y i = -la*(x i-cx) /\ attraction_y n m x y i = -la*(y i-cy)) ->      (* configuration centrale *)
 (forall i k, (i<n)%nat -> (k<n)%nat -> m i = m k) /\                                                           (* masses egales *)
 exists (a:R)(s:nat->nat), (forall k, (k<n)%nat -> (s k<n)%nat) /\ (forall k q, (k<n)%nat -> (q<n)%nat -> s k = s q -> k = q) /\
  forall k, (k<n)%nat -> x (s k) = cx+r*cos (a+2*PI*INR k/INR n) /\ y (s k) = cy+r*sin (a+2*PI*INR k/INR n).    (* polygone regulier *)
Proof. intros n2 r0 mp D M cx cy C E. exact (general n m x y cx cy r la n2 r0 mp D C E). Qed.
