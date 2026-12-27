(* Le chemin choisi, pour toutes les masses : ses constantes conviennent, et chaque rectangle accepte par le calcul dit vrai. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Bool Classical. From Bignums Require Import BigN BigZ. From Coquelicot Require Import Coquelicot.
Require Import Num Gen1 Gen2 Gen3 Gen4 Gen5 ModRing Pol3 Pol3P Pol3Q ProgD Pas25 Pas25P Flot Outils Topo1 Vis Conti Mouv Asy Fin25 Fuite25 Depart25 Cellule. Import ListNotations. Open Scope R_scope.
Definition B_ (m:R) := (2994+1185*m+1047*m^2)/1024. Definition p_ (m:R) := (731+341*m)/1024. Definition g__ (m:R) := (80+191*m)/1024. Definition w__ (m:R) := (3994+1521*m)/1024. Definition P__ := -922/1024.
Section M.
Variables m eps : R. Hypotheses (Hm : 0<m<=1) (Hp_ : 0<eps<=1/256).
Lemma Hp8 : 0<eps<=1/128. Proof. lra. Qed.
Lemma mm2 : 0<=m^2<=m. Proof. nra. Qed.
Lemma cB : 5/2<=B_ m<=16. Proof. unfold B_. pose proof mm2. lra. Qed.
Lemma cP : -1<P__<=0. Proof. unfold P__. lra. Qed.
Lemma cp : 0<=p_ m. Proof. unfold p_. lra. Qed.
Lemma cg : -1<=g__ m<=1. Proof. unfold g__. lra. Qed.
Lemma cV_ : 9/100<=1-p_ m^2+m*g__ m. Proof. unfold p_,g__. pose proof mm2. nra. Qed.
Lemma cV' : p_ m^2<1+m*g__ m. Proof. pose proof cV_. lra. Qed.
Lemma cw : 0<w__ m. Proof. unfold w__. lra. Qed.
Lemma cs : 3/10<=sqrt (1-p_ m^2+m*g__ m). Proof. rewrite <- (sqrt_square (3/10)) by lra. apply sqrt_le_1_alt. pose proof cV_. lra. Qed.
Lemma cK_ : g__ m+w__ m^2/(2+m)<8*(1+sqrt (1-p_ m^2+m*g__ m))+2*eps.
Proof. pose proof cs. assert (g__ m+w__ m^2/(2+m)<=104/10); [|lra]. apply Rmult_le_reg_r with (2+m). lra. replace ((g__ m+w__ m^2/(2+m))*(2+m)) with (g__ m*(2+m)+w__ m^2) by (field; lra). unfold g__,w__. pose proof mm2. nra. Qed.
Lemma ck : 5<=g__ m+w__ m^2/(2+m).
Proof. apply Rmult_le_reg_r with (2+m). lra. replace ((g__ m+w__ m^2/(2+m))*(2+m)) with (g__ m*(2+m)+w__ m^2) by (field; lra). unfold g__,w__. pose proof mm2. nra. Qed.
Lemma cL : 5/2<=g__ m+9/5*w__ m. Proof. unfold g__,w__. lra. Qed.
Definition dep (pr:bool) (s:R) : vec := if pr then Etat m eps 1 (p_ m*s) (gA (B_ m) (g__ m) s) (-(w__ m*s)) else Etat m eps 1 (p_ m*s) (gC (g__ m) P__ s) (-w2 m eps (p_ m) (g__ m) (w__ m) P__ s).
Lemma dep_ok1 s : 0<=s<=1 -> 0<1-(p_ m*s)^2+m*gA (B_ m) (g__ m) s /\ 0<K m eps (gA (B_ m) (g__ m) s) (-(w__ m*s)) /\ 0</K m eps (gA (B_ m) (g__ m) s) (-(w__ m*s))^2-/(1+V m (p_ m*s) (gA (B_ m) (g__ m) s))^2.
Proof. intro Hs. destruct (part1 m eps Hm Hp8 (B_ m) (p_ m) (g__ m) (w__ m) P__ cB cP cV' cK_ cL s Hs) as [Q1 [Q2 Q3]]. rewrite F_K in Q2 by auto. rewrite K_op. pose proof cw. assert (0<=w__ m*s) by (apply Rmult_le_pos; lra). pose proof (Kpos m eps Hm Hp8 _ _ H0 Q3) as K0. split; auto. split; auto.
 set (k := K m eps (gA (B_ m) (g__ m) s) (w__ m*s)) in *. set (v := V m (p_ m*s) (gA (B_ m) (g__ m) s)) in *. assert (/(1+v)^2</k^2); [|lra]. apply Rinv_lt_contravar. apply Rmult_lt_0_compat; apply pow_lt; lra. nra. Qed.
Lemma dep_okN : 0<K m eps (g__ m) (w__ m) /\ 0</K m eps (g__ m) (w__ m)^2-/(1+V m (p_ m) (g__ m))^2.
Proof. pose proof (dep_ok1 1 ltac:(lra)) as [_ [Q1 Q2]]. rewrite K_op in Q1,Q2. unfold gA in Q1,Q2. replace (B_ m+(g__ m-B_ m)*1) with (g__ m) in Q1,Q2 by ring. rewrite !Rmult_1_r in Q2. rewrite Rmult_1_r in Q1. auto. Qed.
Lemma dep_bon pr s : 0<=s<=1 -> Mouv.Inv (en_ m eps) 1 (dep pr s).
Proof. intro Hs. destruct pr; cbn [dep]; apply Etat_I; auto; try ring.
 - destruct (part1 m eps Hm Hp8 (B_ m) (p_ m) (g__ m) (w__ m) P__ cB cP cV' cK_ cL s Hs) as [Q1 [Q2 _]]. rewrite F_K in Q2 by auto. destruct (dep_ok1 s Hs) as [_ [Q3 _]]. split. lra. rewrite K_op in *. split; auto. lra.
 - destruct (part2 m eps Hm Hp8 (p_ m) (g__ m) (w__ m) P__ cP cg cV' cw cK_ ck cL s Hs) as [Q1 [_ [Q2 _]]]. destruct (part2w m eps Hm Hp8 (B_ m) (p_ m) (g__ m) (w__ m) P__ cB cP cg cV' cw cK_ ck cL s Hs) as [_ [_ [Q4 _]]]. split. lra. rewrite K_op,Q4. exact Q2. Qed.
End M.
Lemma entre lo hi x : lo<=x<=hi -> exists t, Rabs t<=1 /\ x = (lo+hi)/2+t*((hi-lo)/2).
Proof. intro H. destruct (Req_dec lo hi) as [E|N]. exists 0. rewrite Rabs_R0. split; lra. exists ((x-(lo+hi)/2)/((hi-lo)/2)). split. unfold Rdiv at 1. rewrite Rabs_mult,(Rabs_right (/((hi-lo)/2))) by (apply Rle_ge,Rlt_le,Rinv_0_lt_compat; lra). apply Rmult_le_reg_r with ((hi-lo)/2). lra. rewrite Rmult_assoc,Rinv_l by lra. rewrite Rmult_1_r,Rmult_1_l. apply Rabs_le. lra. field. lra. Qed.
Definition q20 (x:BigZ.t) := iz x/1048576.
Lemma u55 : u1 = 36028797018963968. Proof. unfold Num.un. change (zz P) with 55%Z. reflexivity. Qed.
Lemma ish x n k : (0<=zz n)%Z -> k = IZR (2^zz n) -> iz (BigZ.shiftl x n) = iz x*k. Proof. intros H ->. rewrite BigZ.spec_shiftl,Z.shiftl_mul_pow2,mult_IZR by auto. reflexivity. Qed.
Section ABC.
Variables a b c : R. Hypotheses (Ha:Rabs a<=1)(Hb:Rabs b<=1)(Hc:Rabs c<=1). Variable L:nat.
Notation inm := (in3 P a b c).
Lemma lin3_ok x0 xa xb xc : inm (iz x0/u1+a*(iz xa/u1)+b*(iz xb/u1)+c*(iz xc/u1)) (lin3 x0 xa xb xc).
Proof. unfold lin3. apply m_mk. pose proof (u10 P P0) as U. cbn [Pol3P.er3 ModRing.er2 ModRing.er1]. match goal with |- Rabs ?v <= _ => replace v with 0 by (field; lra) end. rewrite Rabs_R0. apply Rle_refl. Qed.
Lemma d45_ok k : inm (iz k/1024) (d45 k).
Proof. unfold d45. replace (iz k/1024) with (iz (BigZ.shiftl k 45)/u1). apply (m_cst P P0). rewrite (ish k 45 35184372088832) by (vm_compute; congruence || reflexivity). rewrite u55. field. Qed.
Lemma mil_ok x y : iz (milieu x y)/u1 = (q20 x+q20 y)/2 /\ iz (demi x y)/u1 = (q20 y-q20 x)/2.
Proof. unfold milieu,demi,q20. rewrite !(ish _ 34 17179869184) by (vm_compute; congruence || reflexivity). rewrite iza,BigZ.spec_sub,minus_IZR,u55. split; field. Qed.
Section Mods.
Variables (x y c' d':BigZ.t) (s m eps:R).
Hypotheses (Hs : s = (q20 x+q20 y)/2+a*((q20 y-q20 x)/2)) (Hma : m = (q20 c'+q20 d')/2+c*((q20 d'-q20 c')/2)) (Hep : eps = 1/512+b*(1/512)).
Lemma mpl_ok : inm s (mpl x y).
Proof. pose proof (lin3_ok (milieu x y) (demi x y) 0 0) as Q. destruct (mil_ok x y) as [E1 E2]. rewrite E1,E2 in Q. change (iz 0%bigZ) with 0 in Q. unfold mpl. rewrite Hs. match goal with H : in3 _ _ _ _ ?v _ |- in3 _ _ _ _ ?w _ => replace w with v by (unfold Rdiv; ring) end. exact Q. Qed.
Lemma mma_ok : inm m (mma c' d').
Proof. pose proof (lin3_ok (milieu c' d') 0 0 (demi c' d')) as Q. destruct (mil_ok c' d') as [E1 E2]. rewrite E1,E2 in Q. change (iz 0%bigZ) with 0 in Q. unfold mma. rewrite Hma. match goal with H : in3 _ _ _ _ ?v _ |- in3 _ _ _ _ ?w _ => replace w with v by (unfold Rdiv; ring) end. exact Q. Qed.
Lemma mep_ok : inm eps mep.
Proof. pose proof (lin3_ok (BigZ.shiftl 1 46) 0 (BigZ.shiftl 1 46) 0) as Q. rewrite !(ish _ 46 70368744177664) in Q by (vm_compute; congruence || reflexivity). change (iz 0%bigZ) with 0 in Q. change (iz 1%bigZ) with 1 in Q. rewrite u55 in Q. unfold mep. rewrite Hep. match goal with H : in3 _ _ _ _ ?v _ |- in3 _ _ _ _ ?w _ => replace w with v by field end. exact Q. Qed.
Let Mu := fun x y m n => m_mul P L P0 a b c Ha Hb Hc x y m n. Let Ad := fun x y m n => m_ad P a b c x y m n. Let Su := fun x y m n => m_su P a b c x y m n. Let Fa_ := fun k x m => m_fa P a b c k x m.
Lemma aff_ok q : inm (iz (fst q)/1024+iz (snd q)/1024*m) (aff L q (mma c' d')). Proof. unfold aff. apply Ad. apply d45_ok. apply Mu. apply d45_ok. exact mma_ok. Qed.
Lemma m_p_ok : inm (p_ m) (m_p L c' d'). Proof. pose proof (aff_ok ch_p) as Q. cbn [fst snd ch_p] in Q. change (iz 731%bigZ) with 731 in Q. change (iz 341%bigZ) with 341 in Q. unfold m_p,p_. replace ((731+341*m)/1024) with (731/1024+341/1024*m) by field. exact Q. Qed.
Lemma m_g_ok : inm (g__ m) (m_g L c' d'). Proof. pose proof (aff_ok ch_g) as Q. cbn [fst snd ch_g] in Q. change (iz 80%bigZ) with 80 in Q. change (iz 191%bigZ) with 191 in Q. unfold m_g,g__. replace ((80+191*m)/1024) with (80/1024+191/1024*m) by field. exact Q. Qed.
Lemma m_w_ok : inm (w__ m) (m_w L c' d'). Proof. pose proof (aff_ok ch_w) as Q. cbn [fst snd ch_w] in Q. change (iz 3994%bigZ) with 3994 in Q. change (iz 1521%bigZ) with 1521 in Q. unfold m_w,w__. replace ((3994+1521*m)/1024) with (3994/1024+1521/1024*m) by field. exact Q. Qed.
Lemma m_P_ok : inm P__ m_P. Proof. pose proof (d45_ok ch_P) as Q. change (iz ch_P) with (-922) in Q. exact Q. Qed.
Lemma mB_ok : inm (B_ m) (mB L c' d').
Proof. pose proof (Ad _ _ _ _ (d45_ok (fst (fst ch_B))) (Ad _ _ _ _ (Mu _ _ _ _ (d45_ok (snd (fst ch_B))) mma_ok) (Mu _ _ _ _ (d45_ok (snd ch_B)) (Mu _ _ _ _ mma_ok mma_ok)))) as Q. cbn [fst snd ch_B] in Q. change (iz 2994%bigZ) with 2994 in Q. change (iz 1185%bigZ) with 1185 in Q. change (iz 1047%bigZ) with 1047 in Q. unfold mB,B_. replace ((2994+1185*m+1047*m^2)/1024) with (2994/1024+(1185/1024*m+1047/1024*(m*m))) by field. exact Q. Qed.
Hypotheses (Hm : 0<m<=1) (Hp_ : 0<eps<=1/256) (Hs1 : 0<=s<=1).
Theorem depart_ok pr X : depart L x y c' d' pr = Some X -> dansX a b c (dep m eps pr s) X.
Proof. pose proof mpl_ok as Is. pose proof mma_ok as Im. pose proof mep_ok as Ie. pose proof (Mu _ _ _ _ m_p_ok Is) as Ip. intro E. unfold depart in E. cbv zeta in E. destruct pr; cbn [dep].
 - destruct (dep_ok1 m eps Hm Hp_ s Hs1) as [Q1 [Q2 Q3]]. eapply (depZ_ok a b c Ha Hb Hc L); [exact Ie|exact Im|apply Hm|exact Ip| | |exact Q1|exact Q2|exact Q3|exact E].
   unfold gA. apply Ad. exact mB_ok. apply Mu; [|exact Is]. apply Su. exact m_g_ok. exact mB_ok.
   replace (-(w__ m*s)) with (IZR (-1)*(w__ m*s)) by ring. apply (Fa_ (-1)%Z). apply Mu; [exact m_w_ok|exact Is].
 - destruct (dep_okN m eps Hm Hp_) as [K1 K2]. pose proof (Hp8 eps Hp_) as H8. destruct (part2 m eps Hm H8 (p_ m) (g__ m) (w__ m) P__ cP ltac:(eapply cg; eassumption) ltac:(eapply cV'; eassumption) ltac:(eapply cw; eassumption) ltac:(eapply cK_; eassumption) ltac:(eapply ck; eassumption) ltac:(eapply cL; eassumption) s Hs1) as [R1 [_ [[R2 _] [_ R4]]]].
   destruct (part2w m eps Hm H8 (B_ m) (p_ m) (g__ m) (w__ m) P__ ltac:(eapply cB; eassumption) cP ltac:(eapply cg; eassumption) ltac:(eapply cV'; eassumption) ltac:(eapply cw; eassumption) ltac:(eapply cK_; eassumption) ltac:(eapply ck; eassumption) ltac:(eapply cL; eassumption) s Hs1) as [R5 [_ [R6 _]]].
   eapply (depW_ok a b c Ha Hb Hc L); [exact Ie|exact Im|apply Hm|apply Hs1|exact m_p_ok|exact m_g_ok| |exact Is|exact Ip| | |exact K1|exact K2|exact R1|exact R2|exact R4|exact R5|exact R6|exact E].
   replace (-w__ m) with (IZR (-1)*w__ m) by ring. apply (Fa_ (-1)%Z). exact m_w_ok.
   unfold gC. apply Ad. exact m_P_ok. apply Mu; [|exact Is]. apply Su. exact m_g_ok. exact m_P_ok.
   assert (Q9: 9/100<=1-p_ m^2+m*g__ m) by (eapply cV_; eassumption). lra. Qed.
Lemma pos_ch N Kk l : forall X Y, chaine L N Kk l X = Some Y -> forall h, In h l -> 0<TT h.
Proof. induction l as [|h l IH]; intros X Y E k Hk. destruct Hk. cbn [chaine] in E. destruct (pas L N Kk X h) as [Z|] eqn:E1; [|discriminate]. destruct Hk as [<-|Hk]; [|now apply (IH Z Y E)]. unfold pas in E1. destruct (BigZ.ltb 0 h) eqn:E2; [|discriminate]. rewrite BigZ.spec_ltb in E2. apply Z.ltb_lt in E2. now apply TT0. Qed.
Lemma dur0 l : (forall h, In h l -> 0<TT h) -> 0<=duree l.
Proof. induction l as [|h l IH]; intro H; cbn [duree]. lra. pose proof (H h (or_introl eq_refl)). specialize (IH (fun k Hk => H k (or_intror Hk))). lra. Qed.
Theorem cellule N Kk pr l W : 0<=W -> W^2/2 = eps*(2+m) -> controle L x y c' d' N Kk pr l = true -> om (dep m eps pr s) < -W.
Proof. intros W0 EW E. unfold controle in E. destruct (depart L x y c' d' pr) as [X|] eqn:E1; [|discriminate]. destruct (chaine L N Kk l X) as [Y|] eqn:E2; [|discriminate]. pose proof (depart_ok pr X E1) as D. set (z := dep m eps pr s) in *. pose proof (dep_bon m eps Hm Hp_ pr s Hs1) as J. fold z in J.
 pose proof (En m eps Hm (Hp8 eps Hp_)) as He. pose proof (pos_ch N Kk l X Y E2) as Pl. pose proof (dur0 l Pl) as T0. assert (D0: dansX a b c (mv z 0) X). { destruct D as [D1 D2]. split; auto. intros i Hi. rewrite (mv_0 (en_ m eps) 1 He mm1 z J) by lia. now apply D2. }
 pose proof (chaine_ok a b c Ha Hb Hc L N Kk l X Y (mv z) (-1) (duree l+1) 0 (mv_mas _ 1 He mm1 z _ _ J) (fun t _ => ltac:(eapply relk_; first [exact (mv_I _ 1 He mm1 z t J)|exact He|exact mm1])) ltac:(lra) E2 ltac:(lra) Pl D0) as F. rewrite Rplus_0_l in F. assert (M6: mv z (duree l) 6%nat = m). { rewrite (m6 _ 1 He mm1 z _ J). unfold z. destruct pr; reflexivity. }
 destruct (fini_ok a b c Ha Hb Hc L mep (mma c' d') eps m mep_ok mma_ok _ Y F M6 E) as [G1 [G2 G3]]. apply (critere (en_ m eps) 1 z (duree l) W He mm1 J G1 G2 W0). rewrite EW. replace (z 6%nat) with m by (unfold z; destruct pr; reflexivity). exact G3. Qed.
End Mods.
End ABC.
(* un rectangle entier *)
Theorem rectangle L N Kk pr t : forall x y c' d', verif L N Kk pr x y c' d' t = true -> forall s m eps W, q20 x<=s<=q20 y -> q20 c'<=m<=q20 d' -> 0<=s<=1 -> 0<m<=1 -> 0<eps<=1/256 -> 0<=W -> W^2/2 = eps*(2+m) -> om (dep m eps pr s) < -W.
Proof. induction t as [l|z g IHg e IHe|z g IHg e IHe]; intros x y c' d' H s m eps W Hs Hm Hs1 Hm1 He W0 EW; cbn [verif] in H.
 - destruct (entre _ _ _ Hs) as [a [Ha Ea]]. destruct (entre _ _ _ Hm) as [c [Hc Ec]]. assert (Eb: exists b, Rabs b<=1 /\ eps = 1/512+b*(1/512)) by (exists (512*eps-1); split; [apply Rabs_le; lra|field]). destruct Eb as [b [Hb Eb]]. exact (cellule a b c Ha Hb Hc L x y c' d' s m eps Ea Ec Eb Hm1 He Hs1 N Kk pr l W W0 EW H).
 - destruct (verif L N Kk pr x z c' d' g) eqn:H1; [|discriminate]. destruct (Rle_dec s (q20 z)) as [G|G]. apply (IHg _ _ _ _ H1 s m eps W); auto. lra. apply (IHe _ _ _ _ H s m eps W); auto. lra.
 - destruct (verif L N Kk pr x y c' z g) eqn:H1; [|discriminate]. destruct (Rle_dec m (q20 z)) as [G|G]. apply (IHg _ _ _ _ H1 s m eps W); auto. lra. apply (IHe _ _ _ _ H s m eps W); auto. lra. Qed.
