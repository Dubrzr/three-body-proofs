(* Un arc de departs, dont les dix-huit nombres sont des fractions rationnelles du parametre s. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Classical. From Coquelicot Require Import Coquelicot.
Require Import Outils Topo1 Phy Loin Orb Depart Passage Fen Chemin Chemin3 Suites Horloge Fates Final20 Rat Machine Arbre. Import ListNotations. Open Scope R_scope.
Definition r0 := rc-dl.
Definition Cw := 4*/sqrt (r0^2+142^2)-((/r0)^2/2-/r0+1/8).
Lemma Hw_C p : Hw r0 p = Cw-p^2/2. Proof. unfold Hw,Cw. ring. Qed.
Lemma dl0 : 0<dl. Proof. unfold dl. lra. Qed. Lemma Pp0 : 0<Pp. Proof. unfold Pp. lra. Qed.
Lemma box0 p : p0-Pp<=p<=p0+Pp -> Box r0 p.
Proof. intro H. pose proof dl0. split. unfold r0. replace (rc-dl-rc) with (-dl) by ring. rewrite Rabs_Ropp,Rabs_right; lra. apply Rabs_le. lra. Qed.
Lemma Cw_b : 27/1000<=Cw<=292/10000.
Proof. pose proof Pp0 as P. pose proof (Hw_b r0 p0 (box0 p0 ltac:(lra))) as H. rewrite Hw_C in H. unfold p0 in *. lra. Qed.
Definition Aw := sqrt (2*Cw).
Lemma Aw2 : Aw*Aw = 2*Cw. Proof. apply sqrt_sqrt. pose proof Cw_b. lra. Qed.
Lemma Aw_b : 23/100<=Aw<=25/100.
Proof. pose proof Cw_b as C. pose proof Aw2 as E. assert (0<=Aw) by apply sqrt_pos. split; nra. Qed.
(* le cercle, parametre par des fractions *)
Definition qa t := 2*Aw*t*/(1+t*t).
Lemma d1 t : 0<1+t*t. Proof. pose proof (Rle_0_sqr t). unfold Rsqr in H. lra. Qed.
Lemma qa_inc t u : 0<=t -> t<u -> u<1 -> qa t<qa u.
Proof. intros T0 L U1. pose proof (d1 t) as D1. pose proof (d1 u) as D2. pose proof Aw_b as Ab. assert (E: qa u-qa t = 2*Aw*((u-t)*(1-t*u))*(/(1+t*t)*/(1+u*u))) by (unfold qa; field; lra). assert (0</(1+t*t)*/(1+u*u)) by (apply Rmult_lt_0_compat; now apply Rinv_0_lt_compat). assert (0<(u-t)*(1-t*u)) by (apply Rmult_lt_0_compat; nra). assert (0<qa u-qa t) by (rewrite E; apply Rmult_lt_0_compat; auto; apply Rmult_lt_0_compat; lra). lra. Qed.
Definition ti p := p/(Aw+sqrt (Aw*Aw-p*p)).
Lemma ti_ok p : 0<=p<=2/10 -> 0<=ti p<1 /\ qa (ti p) = p.
Proof. intro Hp. pose proof Aw_b as Ab. set (q := sqrt (Aw*Aw-p*p)). assert (Q2: q*q = Aw*Aw-p*p) by (apply sqrt_sqrt; nra). assert (Q0: 0<=q) by apply sqrt_pos. assert (D: 0<Aw+q) by lra. unfold ti. fold q. split. split. apply Rmult_le_pos. lra. apply Rlt_le,Rinv_0_lt_compat; auto. apply Rmult_lt_reg_r with (Aw+q); auto. unfold Rdiv. rewrite Rmult_assoc,Rinv_l; lra.
 unfold qa. assert (E: 1+p/(Aw+q)*(p/(Aw+q)) = 2*Aw/(Aw+q)). { apply Rmult_eq_reg_r with ((Aw+q)*(Aw+q)); [|nra]. replace ((1+p/(Aw+q)*(p/(Aw+q)))*((Aw+q)*(Aw+q))) with ((Aw+q)*(Aw+q)+p*p) by (field; lra). replace (2*Aw/(Aw+q)*((Aw+q)*(Aw+q))) with (2*Aw*(Aw+q)) by (field; lra). nra. } rewrite E. field. lra. Qed.
Definition t1 := ti (p0-Pp). Definition t2 := ti (p0+Pp).
Lemma t1_ok : 0<=t1<1 /\ qa t1 = p0-Pp. Proof. apply ti_ok. unfold p0,Pp. lra. Qed.
Lemma t2_ok : 0<=t2<1 /\ qa t2 = p0+Pp. Proof. apply ti_ok. unfold p0,Pp. lra. Qed.
Lemma t12 : t1<t2.
Proof. destruct t1_ok as [T1a T1b],t2_ok as [T2a T2b]. pose proof Pp0. apply Rnot_le_lt. intro L. destruct (Req_dec t1 t2) as [E|N]. rewrite E in T1b. lra. pose proof (qa_inc t2 t1 ltac:(lra) ltac:(lra) ltac:(lra)). lra. Qed.
Definition ts s := t1+(t2-t1)*cl s. Definition gp1 s := qa (ts s).
Lemma ts_b s : t1<=ts s<=t2. Proof. pose proof t12. pose proof (cl_b s). unfold ts. split; nra. Qed.
Lemma gp1_b s : p0-Pp<=gp1 s<=p0+Pp.
Proof. destruct t1_ok as [T1a T1b],t2_ok as [T2a T2b]. pose proof (ts_b s) as H. unfold gp1. split. destruct (Req_dec t1 (ts s)) as [<-|N]. lra. pose proof (qa_inc t1 (ts s) ltac:(lra) ltac:(lra) ltac:(lra)). lra. destruct (Req_dec t2 (ts s)) as [<-|N]. lra. pose proof (qa_inc (ts s) t2 ltac:(lra) ltac:(lra) ltac:(lra)). lra. Qed.
Lemma qa_c t : continuous qa t.
Proof. apply (ex_derive_continuous qa). unfold qa. auto_derive. pose proof (d1 t). lra. Qed.
Lemma chem1 : Chem (fun _ => r0) gp1.
Proof. split. intro. apply continuous_const. split. { intro s. apply (continuous_comp ts qa); [|apply qa_c]. unfold ts. apply (continuous_ext (fun s => (t2-t1)*cl s+t1)). intro u. match goal with |- ?a = ?b => change (@eq R a b) end. ring. apply (cont_lin cl). apply cl_c. } split. intro s. apply box0,gp1_b. unfold gp1,ts. rewrite cl_0,cl_1. split. replace (t1+(t2-t1)*0) with t1 by ring. apply t1_ok. replace (t1+(t2-t1)*1) with t2 by ring. apply t2_ok. Qed.
(* la vitesse de l'astre 3 *)
Definition wa t := sqrt 3*Aw*((1-t*t)*/(1+t*t)).
Lemma wa_ok t : 0<=t<=1 -> sqrt (6*Hw r0 (qa t)) = wa t.
Proof. intro Ht. pose proof (d1 t) as D. pose proof Aw_b as Ab. assert (P: 0<=wa t). { unfold wa. apply Rmult_le_pos. apply Rmult_le_pos. apply sqrt_pos. lra. apply Rmult_le_pos. nra. now apply Rlt_le,Rinv_0_lt_compat. } rewrite <- (sqrt_square (wa t) P). f_equal. rewrite Hw_C. replace (6*(Cw-qa t^2/2)) with (3*(2*Cw-qa t*qa t)) by field. rewrite <- Aw2. unfold wa. replace (sqrt 3*Aw*((1-t*t)*/(1+t*t))*(sqrt 3*Aw*((1-t*t)*/(1+t*t)))) with ((sqrt 3*sqrt 3)*(Aw*Aw)*((1-t*t)*/(1+t*t)*((1-t*t)*/(1+t*t)))) by ring. rewrite sqrt_sqrt by lra. unfold qa. field. lra. Qed.
(* les dix-huit nombres du depart *)
Definition d18 (r p w:R) : nat -> R := fun k => nth k [r;0;142/3;-r;0;142/3;0;0;-284/3;p/2;/r/2;-w/6;-(p/2);-(/r/2);-w/6;0;0;w/3] 0.
Lemma start18 r p : Box r p -> starts (d18 r p (sqrt (6*Hw r p))) (mo_ (Dep r p)).
Proof. intro B. pose proof (Inv_Dep r p B) as I. assert (X7: Dep r p 7%nat = 0) by reflexivity. split. exact (newton_ _ I X7). split. exact (nc_ _ I). split.
 - assert (V: forall i, (i<8)%nat -> mv (Dep r p) 0 i = Dep r p i) by (intros i Hi; now apply mv_0). assert (V0: cr (Dep r p) 0 = r) by exact (V 0%nat ltac:(lia)). assert (V1: cp_ (Dep r p) 0 = p) by exact (V 1%nat ltac:(lia)). assert (V2: cz (Dep r p) 0 = -142) by exact (V 2%nat ltac:(lia)). assert (V3: cw (Dep r p) 0 = sqrt (6*Hw r p)) by exact (V 3%nat ltac:(lia)). assert (V4: cu (Dep r p) 0 = /r) by exact (V 4%nat ltac:(lia)). assert (V6: cth (Dep r p) 0 = 0) by exact (V 6%nat ltac:(lia)).
   intros i j Hi Hj. cbn [mo_ pos vel]. rewrite (ec_0 _ I X7). destruct i as [|[|[|i]]]; [| | |lia]; (destruct j as [|[|[|j]]]; [| | |lia]); cbn [Nat.mul Nat.add pE vE d18 nth]; rewrite ?V0,?V1,?V2,?V3,?V4,?V6,?cos_0,?sin_0; split; unfold Rdiv; ring.
 - intros k Hk. unfold d18. apply nth_overflow. simpl. lia. Qed.
Definition arc (s:R) : nat -> R := d18 r0 (gp1 s) (sqrt (6*Hw r0 (gp1 s))).
Definition mvt (s:R) : motion := mo_ (Dep r0 (gp1 s)).
Lemma arc_start s : starts (arc s) (mvt s). Proof. apply start18. apply chem1. Qed.
Lemma cl_id t : 0<=t<=1 -> cl t = t. Proof. intro H'. unfold cl. rewrite (Rabs_right t),Rabs_left1 by lra. field. Qed.
Lemma rat_ts : Rat ts 0 1.
Proof. apply (rat_ext (fun s => t1+(t2-t1)*s)). intros s Hs. unfold ts. now rewrite cl_id. apply (rat_p (fun _ => t1) (fun s => (t2-t1)*s)). apply rat_c. apply (rat_m (fun _ => t2-t1) (fun s => s)). apply rat_c. apply rat_id. Qed.
Lemma rat_d : Rat (fun s => /(1+ts s*ts s)) 0 1.
Proof. apply rat_i. apply (rat_p (fun _ => 1) (fun s => ts s*ts s)). apply rat_c. apply rat_m; apply rat_ts. intros s _. pose proof (d1 (ts s)). lra. Qed.
Lemma rat_gp : Rat gp1 0 1.
Proof. apply (rat_ext (fun s => (2*Aw*ts s)*/(1+ts s*ts s))). reflexivity. apply (rat_m (fun s => 2*Aw*ts s)). apply (rat_m (fun _ => 2*Aw) ts). apply rat_c. apply rat_ts. apply rat_d. Qed.
Lemma rat_w : Rat (fun s => sqrt (6*Hw r0 (gp1 s))) 0 1.
Proof. apply (rat_ext (fun s => sqrt 3*Aw*((1-ts s*ts s)*/(1+ts s*ts s)))). intros s _. unfold gp1. rewrite wa_ok. reflexivity. pose proof (ts_b s). destruct t1_ok as [A _],t2_ok as [B _]. lra. apply (rat_m (fun _ => sqrt 3*Aw)). apply rat_c. apply (rat_m (fun s => 1-ts s*ts s)). apply (rat_o (fun _ => 1) (fun s => ts s*ts s)). apply rat_c. apply rat_m; apply rat_ts. apply rat_d. Qed.
Lemma arc_rat k : Rat (fun s => arc s k) 0 1.
Proof. assert (S: forall c f, Rat f 0 1 -> Rat (fun s => c*f s) 0 1) by (intros c f H; apply (rat_m (fun _ => c) f); auto; apply rat_c). unfold arc,d18.
 do 18 (destruct k as [|k]; [cbn [nth]; first [apply rat_c | apply (rat_ext (fun s => /2*gp1 s)); [intros; field | apply S,rat_gp] | apply (rat_ext (fun s => -/2*gp1 s)); [intros; field | apply S,rat_gp] | apply (rat_ext (fun s => -/6*sqrt (6*Hw r0 (gp1 s)))); [intros; field | apply S,rat_w] | apply (rat_ext (fun s => /3*sqrt (6*Hw r0 (gp1 s)))); [intros; field | apply S,rat_w]]|]). apply (rat_ext (fun _ => 0)). intros s _. cbn [nth]. now destruct k. apply rat_c. Qed.
Lemma arc_inj s s' : 0<=s<=1 -> 0<=s'<=1 -> (forall k, arc s k = arc s' k) -> s = s'.
Proof. assert (Q: forall s s', 0<=s -> s<s' -> s'<=1 -> gp1 s<gp1 s'). { clear s s'. intros s s' H1 H2 H3. pose proof t12. destruct t1_ok as [A _],t2_ok as [B _]. unfold gp1. pose proof (ts_b s). pose proof (ts_b s'). apply qa_inc; try lra. unfold ts. rewrite !cl_id by lra. nra. }
 intros Hs Hs' E. specialize (E 9%nat). unfold arc,d18 in E. cbn [nth] in E. destruct (Rtotal_order s s') as [L|[E'|L]]; auto. pose proof (Q s s' ltac:(lra) L ltac:(lra)). lra. pose proof (Q s' s ltac:(lra) L ltac:(lra)). lra. Qed.
