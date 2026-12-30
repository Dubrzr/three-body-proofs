(* Resultat XLI. L'inegalite integree : une fonction croissante sur s>0, nulle a l'infini, est negative en 0. *)
From Coq Require Import Reals Lra Lia Psatz. From Coquelicot Require Import Coquelicot. Require Import Expo41 Ecarts41 Images41. Open Scope R_scope.
Lemma croit (G D:R->R) a b : 0<a -> a<=b -> (forall s, 0<s -> is_derive G s (D s)) -> (forall s, a<=s<=b -> 0<=D s) -> G a<=G b.
Proof. intros A [L|<-] H P; [|lra]. destruct (MVT_gen G a b D) as [x [Hx E]]. rewrite Rmin_left, Rmax_right by lra. intros t Ht. apply H. lra. rewrite Rmin_left, Rmax_right by lra. intros t Ht. apply derivable_continuous_pt. exists (D t). apply is_derive_Reals, H. lra.
 rewrite Rmin_left, Rmax_right in Hx by lra. pose proof (P x Hx). assert (0<=D x*(b-a)) by (apply Rmult_le_pos; lra). lra. Qed.
Lemma bilan (G D HA:R->R) c de : (forall s, 0<s -> is_derive G s (D s)) -> (forall s, 0<s -> 0<=D s) -> (forall s, 1<=s<=2 -> de<=D s) -> 0<=c ->
 (forall s, 0<s -> HA s-c*s<=G s<=HA s) -> pet HA -> continuity_pt HA 0 -> HA 0<=-de.
Proof. intros H P Q C0 B [C HC] K.
 assert (G12: G 1+de<=G 2). { destruct (MVT_gen G 1 2 D) as [x [Hx E]]. rewrite Rmin_left, Rmax_right by lra. intros t Ht. apply H. lra. rewrite Rmin_left, Rmax_right by lra. intros t Ht. apply derivable_continuous_pt. exists (D t). apply is_derive_Reals, H. lra. rewrite Rmin_left, Rmax_right in Hx by lra. pose proof (Q x Hx). lra. }
 assert (G2: G 2<=0). { destruct (Rle_dec (G 2) 0) as [L|L]; auto. exfalso. set (e:=G 2) in *. assert (e0: 0<e) by lra. set (C1:=Rmax C 0). assert (C1p: 0<=C1) by apply Rmax_r. set (s:=2+C1/e). assert (0<=C1/e) by (apply Rmult_le_pos; [auto|left; now apply Rinv_0_lt_compat]).
   assert (S2: 2<=s) by (unfold s; lra). pose proof (croit G D 2 s ltac:(lra) S2 H ltac:(intros; apply P; lra)) as M. fold e in M. pose proof (B s ltac:(lra)) as [_ B2]. pose proof (HC s ltac:(lra)) as B3. pose proof (Rle_abs (HA s)). pose proof (Rmax_l C 0) as mc. fold C1 in mc.
   assert (e<=C1/s). { apply Rle_trans with (C/s). lra. unfold Rdiv. apply Rmult_le_compat_r. left. apply Rinv_0_lt_compat. lra. auto. }
   assert (e*s<=C1). { apply Rmult_le_reg_r with (/s). apply Rinv_0_lt_compat; lra. rewrite Rmult_assoc, Rinv_r by lra. unfold Rdiv in *. lra. }
   assert (e*s = 2*e+C1) by (unfold s; field; lra). lra. }
 assert (Hs: forall s, 0<s<=1 -> HA s<=-de+c*s). { intros s Hs. pose proof (B s ltac:(lra)) as [B1 _]. pose proof (croit G D s 1 ltac:(lra) ltac:(lra) H ltac:(intros; apply P; lra)). lra. }
 destruct (Rle_dec (HA 0) (-de)) as [L|L]; auto. exfalso. set (e:=HA 0+de). assert (e0: 0<e) by (unfold e; lra).
 destruct (K (e/2) ltac:(lra)) as [r [r0 Hr]]. set (s:=Rmin (Rmin (r/2) 1) (e/(4*(c+1)))). assert (c1: 0<4*(c+1)) by lra. assert (e4: 0<e/(4*(c+1))) by (apply Rdiv_lt_0_compat; auto).
 assert (s0: 0<s) by (unfold s; repeat apply Rmin_glb_lt; lra). assert (s1: s<=1) by (unfold s; eapply Rle_trans; [apply Rmin_l|apply Rmin_r]). assert (s2: s<=r/2) by (unfold s; eapply Rle_trans; [apply Rmin_l|apply Rmin_l]). assert (s3: s<=e/(4*(c+1))) by apply Rmin_r.
 assert (c*s<=e/4). { apply Rle_trans with ((c+1)*(e/(4*(c+1)))). apply Rmult_le_compat; lra. right. field. lra. }
 assert (F: Rabs (HA s-HA 0)<e/2). { apply Hr. split. split. exact I. lra. simpl. unfold R_dist. rewrite Rminus_0_r, Rabs_pos_eq; lra. }
 apply Rabs_def2 in F. pose proof (Hs s ltac:(lra)). unfold e in *. lra. Qed.
Definition Fm x := x^2/(exp x-1).
Lemma Fm_bornes x : 0<x -> 0<=Fm x<=x.
Proof. intro H. unfold Fm. pose proof (exM x H). pose proof (ex1 x). split. apply Rmult_le_pos. nra. left. now apply Rinv_0_lt_compat. apply Rmult_le_reg_r with (exp x-1). auto. replace (x^2/(exp x-1)*(exp x-1)) with (x*x) by (field; lra). apply Rmult_le_compat_l; lra. Qed.
Section B.
Variables (P m:nat->R)(j:nat)(l:R). Let d k := P (S k)-P k.
Hypothesis P0 : P O = 0. Hypothesis Hd : forall k, (k<=j)%nat -> P k<P (S k).
Hypothesis Hm : forall k, (k<j)%nat -> P (S k)-P k<=m (S k) /\ P (S (S k))-P (S k)<=m (S k).
Hypothesis l0 : 0<l. Hypothesis Tot : l+P (S j) = 2*PI. Hypothesis al' : d j<=l.
Variable c:R. Hypothesis Hc : d O<=l /\ c=0 \/ l<d O /\ c=d O-l.
Lemma l2 : l<2*PI. Proof. assert (T: forall i, (i<=S j)%nat -> 0<=P i). { induction i; intro h. lra. pose proof (IHi ltac:(lia)). pose proof (Hd i ltac:(lia)). lra. } pose proof (T j ltac:(lia)). pose proof (Hd j ltac:(lia)). lra. Qed.
Lemma Pb k : (k<j)%nat -> 0<P (S k)<2*PI-l.
Proof. intro H. assert (M: forall i k, (i+k<=S j)%nat -> P k<=P (i+k)%nat). { induction i; intros q h; simpl. lra. pose proof (IHi q ltac:(lia)). pose proof (Hd (i+q)%nat ltac:(lia)). lra. }
 pose proof (M k O ltac:(lia)) as a. rewrite Nat.add_0_r in a. pose proof (Hd k ltac:(lia)). pose proof (M (j-S k)%nat (S k) ltac:(lia)) as b. replace (j-S k+S k)%nat with j in b by lia. pose proof (Hd j ltac:(lia)). lra. Qed.
Definition HA M s := som (fun k=>m (S k)*((AA M (P (S k)+l) s-AA M (P (S k)) s)+l*BB M (P (S k)) s)) j-l^2*BB M l s+c*AA M l s.
Definition DH M s := nu M s*PP P m j l s-l^2*(nu M s*(s*(exp (-(s*l))-exp (-(s*(2*PI-l))))))+c*(nu M s*(exp (-(s*l))+exp (-(s*(2*PI-l))))).
Lemma der_HA M s : is_derive (HA M) s (DH M s).
Proof. pose proof l2 as L. unfold HA, DH. apply (is_derive_plus (V:=R_NormedModule) (fun t=>som (fun k=>m (S k)*((AA M (P (S k)+l) t-AA M (P (S k)) t)+l*BB M (P (S k)) t)) j-l^2*BB M l t) (fun t=>c*AA M l t)); [apply (is_derive_minus (V:=R_NormedModule) (fun t=>som (fun k=>m (S k)*((AA M (P (S k)+l) t-AA M (P (S k)) t)+l*BB M (P (S k)) t)) j) (fun t=>l^2*BB M l t))|].
 - unfold PP. rewrite <-som_scal. apply (der_som (fun k t=>m (S k)*((AA M (P (S k)+l) t-AA M (P (S k)) t)+l*BB M (P (S k)) t)) (fun k s=>nu M s*(m (S k)*(alp l s*exp (-(s*P (S k)))+bet l s*exp (-(s*(P (S j)-P (S k)))))))). intros k Hk. pose proof (Pb k Hk) as B.
   replace (nu M s*(m (S k)*(alp l s*exp (-(s*P (S k)))+bet l s*exp (-(s*(P (S j)-P (S k))))))) with (m (S k)*((nu M s*(exp (-(s*(P (S k)+l)))+exp (-(s*(2*PI-(P (S k)+l)))))-nu M s*(exp (-(s*P (S k)))+exp (-(s*(2*PI-P (S k))))))+l*(nu M s*(s*(exp (-(s*P (S k)))-exp (-(s*(2*PI-P (S k))))))))).
   apply (is_derive_scal (fun t=>(AA M (P (S k)+l) t-AA M (P (S k)) t)+l*BB M (P (S k)) t)). apply (is_derive_plus (V:=R_NormedModule) (fun t=>AA M (P (S k)+l) t-AA M (P (S k)) t) (fun t=>l*BB M (P (S k)) t)). apply (is_derive_minus (V:=R_NormedModule) (AA M (P (S k)+l)) (AA M (P (S k)))); apply der_AA; lra. apply (is_derive_scal (BB M (P (S k)))). apply der_BB; lra.
   replace (exp (-(s*(P (S k)+l)))) with (exp (-(s*l))*exp (-(s*P (S k)))) by (rewrite <-exp_plus; f_equal; ring). replace (exp (-(s*(2*PI-(P (S k)+l))))) with (exp (-(s*(P (S j)-P (S k))))) by (f_equal; rewrite <-Tot; ring). replace (exp (-(s*(2*PI-P (S k))))) with (exp (-(s*l))*exp (-(s*(P (S j)-P (S k))))) by (rewrite <-exp_plus; f_equal; rewrite <-Tot; ring). unfold alp, bet. ring.
 - apply (is_derive_scal (BB M l)). apply der_BB; lra.
 - apply (is_derive_scal (AA M l)). apply der_AA; lra. Qed.
Definition uu s := alp l s/(1-exp (-(s*l))).
Lemma der_Fm s : 0<s -> is_derive (fun t=>Fm (t*l)/l) s (exp (-(s*l))*(1-uu s^2)).
Proof. intro H. assert (X: 0<s*l) by (apply Rmult_lt_0_compat; auto). pose proof (exM _ X) as h. pose proof (exm _ X) as h'. unfold Fm, uu, alp. rewrite exp_Ropp in *. pose proof (exp_pos (s*l)) as ep. auto_derive. lra. field. repeat split; try lra. Qed.
(* le crochet du raisonnement : strictement positif *)
Lemma crochet i s : 0<s -> let p := exp (-(s*l)) in let E := exp (-(s*P (S j))) in let n := nu (S (2*i)) s in
 p*(1-uu s^2)+qq s*(s*l)/2<=n*((alp l s-bet l s*E)*dphi (s*l)-bet l s*E+(p+E)).
Proof. intros H p E n. assert (X: 0<s*l) by (apply Rmult_lt_0_compat; auto). destruct (nu_impair i s H) as [r [Hr En]]. fold n in En. pose proof (qq_pos s) as q0. pose proof (qq_1 s H) as q1. pose proof (alp_pos l l0 s H) as A0. pose proof (bet_pos l l0 s H) as B0. pose proof (exm _ X) as h'. fold p in h'. assert (p0: 0<p) by apply exp_pos. assert (E0: 0<E) by apply exp_pos.
 assert (qE: qq s = p*E). { unfold qq, p, E. rewrite <-exp_plus. f_equal. rewrite <-Tot. ring. }
 assert (Dp: dphi (s*l) = -(alp l s*p/(1-p)^2)). { unfold dphi, alp, p. rewrite exp_Ropp in *. pose proof (exM _ X). pose proof (exp_pos (s*l)). field. split; lra. }
 rewrite Dp. set (al:=alp l s) in *. set (be:=bet l s) in *. set (x:=s*l) in *. assert (Ebe: E*(1-be) = qq s*(1+x)) by (rewrite qE; unfold be, bet; fold x; fold p; ring).
 set (w:=(al/(1-p))^2). assert (w0: 0<=w) by apply pow2_ge_0. assert (Uw: uu s^2 = w) by reflexivity. rewrite Uw.
 assert (id: n*((al-be*E)*-(al*p/(1-p)^2)-be*E+(p+E)) = n*p*(1-w)+n*(E*(1-be))+n*E*(al*be*p/(1-p)^2)) by (unfold w; field; lra). rewrite id, Ebe.
 assert (n1: 0<n) by (apply Rmult_lt_reg_l with (1+qq s); [lra|]; rewrite Rmult_0_r, En; lra). assert (z0: 0<=n*E*(al*be*p/(1-p)^2)). { apply Rmult_le_pos. apply Rmult_le_pos; lra. apply Rmult_le_pos. apply Rmult_le_pos; [apply Rmult_le_pos|]; lra. left. apply Rinv_0_lt_compat. apply pow_lt. auto. }
 assert (nle: n<=1). { apply Rmult_le_reg_l with (1+qq s). lra. rewrite En. lra. }
 assert (k1: -(1-n)*p<=(n-1)*p*(1-w)). { assert (0<=(1-n)*p*w) by (apply Rmult_le_pos; [apply Rmult_le_pos; lra|exact w0]). replace ((n-1)*p*(1-w)) with (-(1-n)*p+(1-n)*p*w) by ring. lra. }
 assert (k2: qq s*x/2<=n*(qq s*(1+x))-(1-n)*p). { apply Rmult_le_reg_l with (1+qq s). lra. replace ((1+qq s)*(n*(qq s*(1+x))-(1-n)*p)) with ((1+qq s)*n*(qq s*(1+x))-(1+qq s-(1+qq s)*n)*p) by ring. rewrite En.
   assert (0<=qq s*x) by (apply Rmult_le_pos; lra). assert (0<=r*(qq s*(1+x))) by (apply Rmult_le_pos; [lra|apply Rmult_le_pos; lra]). assert ((1+qq s-(1+r))*p<=qq s*1) by (apply Rmult_le_compat; lra). assert ((1+qq s)*(qq s*x/2)<=2*(qq s*x/2)) by (apply Rmult_le_compat_r; lra). lra. }
 replace (n*p*(1-w)) with (p*(1-w)+(n-1)*p*(1-w)) by ring. lra. Qed.
Definition DG M s := DH M s-c*(exp (-(s*l))*(1-uu s^2)).
Lemma cpos : 0<=c. Proof. destruct Hc as [[_ ->]|[h ->]]; lra. Qed.
(* deux cas : polygone regulier, ou marge strictement positive, la meme pour tous les M impairs *)
Definition De s := PP P m j l s-l^2*(s*(exp (-(s*l))-exp (-(s*P (S j))))).
Lemma De_ok s : 0<s -> d O<=l -> 0<De s \/ (forall k, (k<=j)%nat -> d k = l).
Proof. intros H L. destruct (petit P m j P0 Hd Hm l l0 al' s H L) as [K|K]; [left|now right]. cbv zeta in K. unfold De. apply Rmult_lt_reg_l with s; auto. rewrite Rmult_0_r. replace (s*(PP P m j l s-l^2*(s*(exp (-(s*l))-exp (-(s*P (S j))))))) with (s*PP P m j l s-(s*l)^2*(exp (-(s*l))-exp (-(s*P (S j))))) by ring. lra. Qed.
Lemma nu_demi i s : 0<s -> /2<=nu (S (2*i)) s.
Proof. intro H. destruct (nu_impair i s H) as [r [Hr En]]. pose proof (qq_1 s H). pose proof (qq_pos s). apply Rmult_le_reg_l with (1+qq s). lra. rewrite En. lra. Qed.
Lemma cont_De s : continuity_pt De s.
Proof. apply derivable_continuous_pt. unfold De, PP. eexists. apply is_derive_Reals. apply (is_derive_minus (V:=R_NormedModule) (fun s=>som (fun k=>m (S k)*(alp l s*exp (-(s*P (S k)))+bet l s*exp (-(s*(P (S j)-P (S k)))))) j) (fun s=>l^2*(s*(exp (-(s*l))-exp (-(s*P (S j))))))).
 apply (der_som (fun k s=>m (S k)*(alp l s*exp (-(s*P (S k)))+bet l s*exp (-(s*(P (S j)-P (S k)))))) (fun k t=>Derive (fun s=>m (S k)*(alp l s*exp (-(s*P (S k)))+bet l s*exp (-(s*(P (S j)-P (S k)))))) t)). intros k _. apply Derive_correct. unfold alp, bet. auto_derive. auto. apply Derive_correct. auto_derive. auto. Qed.
Lemma egal_dec : (forall k, (k<=j)%nat -> d k = l) \/ exists k, (k<=j)%nat /\ d k<>l.
Proof. assert (G: forall n, (forall k, (k<n)%nat -> d k = l) \/ exists k, (k<n)%nat /\ d k<>l). { induction n as [|n [H|[k [H K]]]]. left; intros; lia. destruct (Req_dec (d n) l) as [e|e]. left. intros k Hk. destruct (Nat.eq_dec k n) as [->|N]; auto. apply H; lia. right. exists n. split; auto. right. exists k. split; auto. }
 destruct (G (S j)) as [H|[k [H K]]]. left. intros; apply H; lia. right. exists k. split; auto. lia. Qed.
Theorem marge : (forall k, (k<=j)%nat -> d k = l) \/ exists de, 0<de /\ forall i, HA (S (2*i)) 0<=-de.
Proof. destruct egal_dec as [R|[k [Hk Nk]]]; [now left|right]. pose proof cpos as c0. pose proof l2 as L2. assert (La: P (S j) = 2*PI-l) by lra.
 assert (Main: exists de, 0<de /\ forall i s, 0<s -> 0<=DG (S (2*i)) s /\ (1<=s<=2 -> de<=DG (S (2*i)) s)).
 { destruct Hc as [[Hb c'0]|[Hb cE]].
   - assert (Dp: forall s, 0<s -> 0<De s) by (intros s Hs; destruct (De_ok s Hs Hb) as [h|h]; auto; exfalso; apply Nk; auto).
     destruct (continuity_ab_min De 1 2 ltac:(lra) ltac:(intros; apply cont_De)) as [x [Mx Hx]]. exists (De x/2). split. pose proof (Dp x ltac:(lra)). lra.
     intros i s Hs. assert (E: DG (S (2*i)) s = nu (S (2*i)) s*De s) by (unfold DG, DH, De; rewrite c'0, La; ring). rewrite E. pose proof (nu_demi i s Hs) as n2. pose proof (Dp s Hs) as D0. split. apply Rmult_le_pos; lra. intro S12. pose proof (Mx s S12). pose proof (Dp x ltac:(lra)). apply Rle_trans with (/2*De x). lra. apply Rmult_le_compat; lra.
   - assert (c1: 0<c) by lra. exists (c*(exp (-(4*PI))*l/2)). split. apply Rmult_lt_0_compat; auto. pose proof (exp_pos (-(4*PI))). apply Rdiv_lt_0_compat. apply Rmult_lt_0_compat; auto. lra.
     intros i s Hs. pose proof (grand P m j P0 Hd Hm l l0 al' s Hs ltac:(unfold d in Hb; lra)) as G. cbv zeta in G. pose proof (crochet i s Hs) as C. cbv zeta in C. set (n:=nu (S (2*i)) s) in *. set (p:=exp (-(s*l))) in *. set (E:=exp (-(s*P (S j)))) in *.
     assert (G': l^2*(s*(p-E))+c*((alp l s-bet l s*E)*dphi (s*l)-bet l s*E)<=PP P m j l s). { apply Rmult_le_reg_l with s; auto. replace (s*(l^2*(s*(p-E))+c*((alp l s-bet l s*E)*dphi (s*l)-bet l s*E))) with ((s*l)^2*(p-E)+s*(d O-l)*((alp l s-bet l s*E)*dphi (s*l)-bet l s*E)) by (rewrite cE; ring). exact G. }
     pose proof (nu_demi i s Hs) as n2. fold n in n2. assert (E1: DG (S (2*i)) s = n*PP P m j l s-l^2*(n*(s*(p-E)))+c*(n*(p+E))-c*(p*(1-uu s^2))) by (unfold DG, DH; rewrite <-La; reflexivity). rewrite E1.
     assert (n*(l^2*(s*(p-E))+c*((alp l s-bet l s*E)*dphi (s*l)-bet l s*E))<=n*PP P m j l s) by (apply Rmult_le_compat_l; lra).
     assert (c*(p*(1-uu s^2)+qq s*(s*l)/2)<=c*(n*((alp l s-bet l s*E)*dphi (s*l)-bet l s*E+(p+E)))) by (apply Rmult_le_compat_l; lra).
     assert (Low: c*(qq s*(s*l)/2)<=n*PP P m j l s-l^2*(n*(s*(p-E)))+c*(n*(p+E))-c*(p*(1-uu s^2))) by lra. pose proof (qq_pos s) as q0. split.
     eapply Rle_trans; [|exact Low]. apply Rmult_le_pos. lra. apply Rmult_le_pos. apply Rmult_le_pos. lra. apply Rmult_le_pos; lra. lra.
     intro S12. eapply Rle_trans; [|exact Low]. apply Rmult_le_compat_l. lra. unfold Rdiv. apply Rmult_le_compat_r. lra. apply Rmult_le_compat. left; apply exp_pos. lra. unfold qq. destruct (Req_dec s 2) as [->|N]. right. f_equal. ring. left. apply exp_increasing. pose proof PI_RGT_0. assert (2*PI*s<2*PI*2) by (apply Rmult_lt_compat_l; lra). lra. rewrite <-(Rmult_1_l l) at 1. apply Rmult_le_compat_r; lra. }
 destruct Main as [de [de0 HM]]. exists de. split; auto. intro i. set (M:=S (2*i)) in *. apply (bilan (fun s=>HA M s-c*(Fm (s*l)/l)) (DG M) (HA M) c de).
 - intros s Hs. unfold DG. apply (is_derive_minus (V:=R_NormedModule) (HA M) (fun s=>c*(Fm (s*l)/l))). apply der_HA. apply (is_derive_scal (fun s=>Fm (s*l)/l)). now apply der_Fm.
 - intros s Hs. apply (proj1 (HM i s Hs)).
 - intros s Hs. apply (proj2 (HM i s ltac:(lra)) Hs).
 - auto.
 - intros s Hs. assert (X: 0<s*l) by (apply Rmult_lt_0_compat; auto). destruct (Fm_bornes _ X) as [f1 f2]. assert (0<=Fm (s*l)/l<=s). { split. apply Rmult_le_pos; auto. left. now apply Rinv_0_lt_compat. apply Rmult_le_reg_r with l; auto. replace (Fm (s*l)/l*l) with (Fm (s*l)) by (field; lra). auto. }
   assert (0<=c*(Fm (s*l)/l)) by (apply Rmult_le_pos; lra). assert (c*(Fm (s*l)/l)<=c*s) by (apply Rmult_le_compat_l; lra). lra.
 - unfold HA. apply pet_ext with (fun s=>(som (fun k=>m (S k)*((AA M (P (S k)+l) s-AA M (P (S k)) s)+l*BB M (P (S k)) s)) j+(-l^2)*BB M l s)+c*AA M l s). intro s. ring.
   apply pet_plus. apply pet_plus. apply (pet_som (fun k s=>m (S k)*((AA M (P (S k)+l) s-AA M (P (S k)) s)+l*BB M (P (S k)) s))). intros q Hq. pose proof (Pb q Hq). apply pet_scal. apply pet_ext with (fun s=>(AA M (P (S q)+l) s+(-1)*AA M (P (S q)) s)+l*BB M (P (S q)) s). intro s. ring.
   apply pet_plus. apply pet_plus. apply pet_AA; lra. apply pet_scal, pet_AA; lra. apply pet_scal, pet_BB; lra. apply pet_scal, pet_BB; lra. apply pet_scal, pet_AA; lra.
 - apply derivable_continuous_pt. exists (DH M 0). apply is_derive_Reals, der_HA. Qed.
(* en 0 : les sommes de fractions *)
Lemma HA_0 M : HA M 0 = -(som (fun k=>m (S k)*(fM M (P (S k)+l)-fM M (P (S k))-l*gM M (P (S k)))) j+l^2*gM M l+c*fM M l).
Proof. unfold HA. rewrite BB_0, AA_0. rewrite (som_ext _ (fun k=>(-1)*(m (S k)*(fM M (P (S k)+l)-fM M (P (S k))-l*gM M (P (S k)))))). rewrite som_scal. ring. intros k _. rewrite !AA_0, BB_0. ring. Qed.
End B.
