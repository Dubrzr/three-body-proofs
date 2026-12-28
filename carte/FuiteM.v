(* L'evasion : la partie dynamique. Trois corps de masse 1, noms generiques : a et b forment le couple, c s'en va. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List. From Coquelicot Require Import Coquelicot.
Require Import FuiteL. Open Scope R_scope.
Section M.
Variables (xa ya xb yb xc yc ua va ub vb uc vc:R->R)(A t0:R).
Definition dq (x y x' y':R->R) (t:R) := sqrt ((x' t-x t)^2+(y' t-y t)^2).
Notation dab := (dq xa ya xb yb). Notation dac := (dq xa ya xc yc). Notation dbc := (dq xb yb xc yc).
Hypothesis At : A<t0.
Hypothesis N : forall t, A<t -> 0<dab t /\ 0<dac t /\ 0<dbc t /\ is_derive xa t (ua t) /\ is_derive ya t (va t) /\ is_derive xb t (ub t) /\ is_derive yb t (vb t) /\ is_derive xc t (uc t) /\ is_derive yc t (vc t) /\
 is_derive ua t ((xb t-xa t)/dab t^3+(xc t-xa t)/dac t^3) /\ is_derive va t ((yb t-ya t)/dab t^3+(yc t-ya t)/dac t^3) /\
 is_derive ub t ((xa t-xb t)/dab t^3+(xc t-xb t)/dbc t^3) /\ is_derive vb t ((ya t-yb t)/dab t^3+(yc t-yb t)/dbc t^3) /\
 is_derive uc t ((xa t-xc t)/dac t^3+(xb t-xc t)/dbc t^3) /\ is_derive vc t ((ya t-yc t)/dac t^3+(yb t-yc t)/dbc t^3).
Variable h : R. Hypothesis h0 : 0<h.
Hypothesis En : forall t, A<t -> (ua t^2+va t^2+ub t^2+vb t^2+uc t^2+vc t^2)/2-/dab t-/dac t-/dbc t = -h.
Definition px t := xc t-(xa t+xb t)/2. Definition py t := yc t-(ya t+yb t)/2.
Definition wx t := uc t-(ua t+ub t)/2. Definition wy t := vc t-(va t+vb t)/2.
Definition rx t := (xb t-xa t)/2. Definition ry t := (yb t-ya t)/2.
Definition XX t := px t*px t+py t*py t. Definition GG t := px t*wx t+py t*wy t. Definition SS t := rx t*rx t+ry t*ry t.
Definition c := /(2*h).
Lemma c0 : 0<c. Proof. unfold c. apply Rinv_0_lt_compat. lra. Qed.
Lemma dq2 x y x' y' t : 0<dq x y x' y' t -> dq x y x' y' t*dq x y x' y' t = (x' t-x t)^2+(y' t-y t)^2.
Proof. intro H. unfold dq in *. apply sqrt_sqrt. pose proof (pow2_ge_0 (x' t-x t)). pose proof (pow2_ge_0 (y' t-y t)). lra. Qed.
Lemma dists t : A<t -> dab t*dab t = 4*SS t /\ dac t*dac t = (px t+rx t)*(px t+rx t)+(py t+ry t)*(py t+ry t) /\ dbc t*dbc t = (px t-rx t)*(px t-rx t)+(py t-ry t)*(py t-ry t).
Proof. intro Ht. destruct (N t Ht) as [p1 [p2 [p3 _]]]. rewrite !dq2 by auto. unfold SS,px,py,rx,ry. repeat split; field. Qed.
Definition ax t := -(3/2)*((px t+rx t)/dac t^3+(px t-rx t)/dbc t^3). Definition ay t := -(3/2)*((py t+ry t)/dac t^3+(py t-ry t)/dbc t^3).
Lemma dp t : A<t -> is_derive px t (wx t) /\ is_derive py t (wy t) /\ is_derive wx t (ax t) /\ is_derive wy t (ay t) /\ is_derive rx t ((ub t-ua t)/2) /\ is_derive ry t ((vb t-va t)/2).
Proof. intro Ht. destruct (N t Ht) as [p1 [p2 [p3 [d1 [d2 [d3 [d4 [d5 [d6 [e1 [e2 [e3 [e4 [e5 e6]]]]]]]]]]]]]].
 assert (P: forall (f g k:R->R) a b c', is_derive f t a -> is_derive g t b -> is_derive k t c' -> is_derive (fun t => k t-(f t+g t)/2) t (c'-(a+b)/2)).
 { intros f g k a b c' Hf Hg Hk. auto_derive. repeat split; eexists; eassumption. rewrite (UD f t a Hf),(UD g t b Hg),(UD k t c' Hk). field. }
 assert (Q: forall (f g:R->R) a b, is_derive f t a -> is_derive g t b -> is_derive (fun t => (g t-f t)/2) t ((b-a)/2)).
 { intros f g a b Hf Hg. auto_derive. repeat split; eexists; eassumption. rewrite (UD f t a Hf),(UD g t b Hg). field. }
 split; [exact (P xa xb xc _ _ _ d1 d3 d5)|]. split; [exact (P ya yb yc _ _ _ d2 d4 d6)|]. split; [|split; [|split]].
 - pose proof (P ua ub uc _ _ _ e1 e3 e5) as K. replace (ax t) with ((xa t-xc t)/dac t^3+(xb t-xc t)/dbc t^3-((xb t-xa t)/dab t^3+(xc t-xa t)/dac t^3+((xa t-xb t)/dab t^3+(xc t-xb t)/dbc t^3))/2). exact K. unfold ax,px,rx. field. repeat split; apply Rgt_not_eq; assumption.
 - pose proof (P va vb vc _ _ _ e2 e4 e6) as K. replace (ay t) with ((ya t-yc t)/dac t^3+(yb t-yc t)/dbc t^3-((yb t-ya t)/dab t^3+(yc t-ya t)/dac t^3+((ya t-yb t)/dab t^3+(yc t-yb t)/dbc t^3))/2). exact K. unfold ay,py,ry. field. repeat split; apply Rgt_not_eq; assumption.
 - exact (Q xa xb _ _ d1 d3). - exact (Q ya yb _ _ d2 d4). Qed.
Lemma dXX t : A<t -> is_derive XX t (2*GG t).
Proof. intro Ht. destruct (dp t Ht) as [d1 [d2 _]]. unfold XX. auto_derive. repeat split; eexists; eassumption. rewrite (UD px t _ d1),(UD py t _ d2). unfold GG. ring. Qed.
Lemma dGG t : A<t -> is_derive GG t (wx t*wx t+wy t*wy t+(px t*ax t+py t*ay t)).
Proof. intro Ht. destruct (dp t Ht) as [d1 [d2 [d3 [d4 _]]]]. unfold GG. auto_derive. repeat split; eexists; eassumption. rewrite (UD px t _ d1),(UD py t _ d2),(UD wx t _ d3),(UD wy t _ d4). ring. Qed.
Lemma cSS t : A<t -> continuous SS t.
Proof. intro Ht. destruct (dp t Ht) as [_ [_ [_ [_ [d1 d2]]]]]. eapply cder. unfold SS. auto_derive. repeat split; eexists; eassumption. reflexivity. Qed.
Definition Rr t := sqrt (XX t).
Definition HH t := GG t*GG t/(2*XX t)-3*Rr t/(XX t-c*c).
Lemma dRr t : A<t -> 0<XX t -> is_derive Rr t (GG t/Rr t).
Proof. intros Ht X0. assert (R0: 0<Rr t) by (unfold Rr; now apply sqrt_lt_R0). pose proof (dXX t Ht) as D. unfold Rr. auto_derive. split. now exists (2*GG t). auto. rewrite (UD XX t _ D). fold (Rr t). field. lra. Qed.
Definition dHH t := GG t/Rr t*((wx t*wx t+wy t*wy t+(px t*ax t+py t*ay t))/Rr t-GG t*GG t/(Rr t*Rr t*Rr t)+3*(XX t+c*c)/((XX t-c*c)*(XX t-c*c))).
Lemma dH t : A<t -> c*c<XX t -> is_derive HH t (dHH t).
Proof. intros Ht Xc. pose proof c0 as C0. assert (X0: 0<XX t) by nra. assert (R0: 0<Rr t) by (unfold Rr; now apply sqrt_lt_R0). assert (R2: Rr t*Rr t = XX t) by (apply sqrt_sqrt; lra). pose proof (dXX t Ht) as D1. pose proof (dGG t Ht) as D2. pose proof (dRr t Ht X0) as D3. unfold HH.
 auto_derive. repeat split; try (eexists; eassumption); lra. rewrite (UD XX t _ D1),(UD GG t _ D2),(UD Rr t _ D3). unfold dHH. rewrite <- R2. field. repeat split; try lra; rewrite R2; lra. Qed.
Lemma R2t t : 0<XX t -> 0<Rr t /\ Rr t*Rr t = XX t. Proof. intro X0. split. unfold Rr. now apply sqrt_lt_R0. apply sqrt_sqrt. lra. Qed.
Lemma Gw t : GG t*GG t<=XX t*(wx t*wx t+wy t*wy t). Proof. unfold GG,XX. apply csb. Qed.
Lemma minor t : A<t -> c*c<XX t -> SS t<=c*c -> 0<=GG t -> 0<=dHH t.
Proof. intros Ht Xc Sc G0. pose proof c0 as C0. assert (X0: 0<XX t) by nra. destruct (R2t t X0) as [R0 R2]. destruct (N t Ht) as [p1 [p2 [p3 _]]]. destruct (dists t Ht) as [_ [D1 D2]].
 assert (K: px t*ax t+py t*ay t>=-(3*Rr t*((XX t+c*c)/((XX t-c*c)*(XX t-c*c))))).
 { pose proof (attr2 (px t) (py t) (rx t) (ry t) (Rr t) c (dac t) (dbc t) R0 R2 Sc ltac:(rewrite R2; exact Xc) p2 p3 D1 D2) as Q. rewrite R2 in Q. unfold ax,ay. replace (px t*(-(3/2)*((px t+rx t)/dac t^3+(px t-rx t)/dbc t^3))+py t*(-(3/2)*((py t+ry t)/dac t^3+(py t-ry t)/dbc t^3))) with (-(3/2)*((px t*(px t+rx t)+py t*(py t+ry t))/dac t^3+(px t*(px t-rx t)+py t*(py t-ry t))/dbc t^3)) by (field; split; apply Rgt_not_eq; assumption).
   replace (Rr t*(2*(XX t+c*c)/((XX t-c*c)*(XX t-c*c)))) with (2*(Rr t*((XX t+c*c)/((XX t-c*c)*(XX t-c*c))))) in Q by (field; lra). lra. }
 pose proof (Gw t) as W. unfold dHH. apply Rmult_le_pos. unfold Rdiv. apply Rmult_le_pos; auto. apply Rlt_le,Rinv_0_lt_compat; auto. set (Z := (XX t+c*c)/((XX t-c*c)*(XX t-c*c))) in *. replace (3*(XX t+c*c)/((XX t-c*c)*(XX t-c*c))) with (3*Z) by (unfold Z; field; lra).
 set (w2 := wx t*wx t+wy t*wy t) in *. set (pa := px t*ax t+py t*ay t) in *. set (R := Rr t) in *. set (G := GG t) in *. rewrite <- R2 in W. replace ((w2+pa)/R-G*G/(R*R*R)+3*Z) with ((R*R*w2-G*G)*/(R*R*R)+(pa+3*R*Z)*/R) by (field; lra).
 assert (0<R*R*R) by (repeat apply Rmult_lt_0_compat; lra). apply Rplus_le_le_0_compat; apply Rmult_le_pos; try lra; apply Rlt_le,Rinv_0_lt_compat; lra. Qed.
Lemma serre t : A<t -> c*c<XX t -> SS t<=c*c -> 0<HH t -> SS t<c*c.
Proof. intros Ht Xc Sc H0. pose proof c0 as C0. assert (X0: 0<XX t) by nra. destruct (R2t t X0) as [R0 R2]. destruct (N t Ht) as [p1 [p2 [p3 _]]]. destruct (dists t Ht) as [D0 [D1 D2]]. pose proof (En t Ht) as E.
 pose proof (pot2 (px t) (py t) (rx t) (ry t) (Rr t) c (dac t) (dbc t) R0 R2 Sc ltac:(rewrite R2; exact Xc) p2 p3 D1 D2) as Q. rewrite R2 in Q. pose proof (Gw t) as W.
 assert (Kin: (ua t^2+va t^2+ub t^2+vb t^2+uc t^2+vc t^2)/2>=(wx t*wx t+wy t*wy t)/3). { unfold wx,wy. pose proof (pow2_ge_0 (ub t-ua t)). pose proof (pow2_ge_0 (vb t-va t)). pose proof (pow2_ge_0 (ua t+ub t+uc t)). pose proof (pow2_ge_0 (va t+vb t+vc t)). nra. }
 assert (W2: GG t*GG t/XX t<=wx t*wx t+wy t*wy t). { apply Rmult_le_reg_r with (XX t); auto. unfold Rdiv. rewrite Rmult_assoc,Rinv_l by lra. lra. }
 assert (H1: HH t = GG t*GG t/XX t/2-3*(Rr t/(XX t-c*c))) by (unfold HH; field; lra). replace (2*Rr t/(XX t-c*c)) with (2*(Rr t/(XX t-c*c))) in Q by (field; lra).
 assert (I: h</dab t) by lra. assert (D: dab t</h). { rewrite <- (Rinv_inv (dab t)). apply Rinv_lt_contravar; auto. apply Rmult_lt_0_compat; auto. now apply Rinv_0_lt_compat. }
 assert (c2: 2*c = /h) by (unfold c; field; lra). assert (dab t*dab t<2*c*(2*c)) by (rewrite c2; apply Rmult_le_0_lt_compat; lra). lra. Qed.
Hypotheses (S0:SS t0<c*c)(X0:c*c<XX t0)(G0:0<GG t0)(H0:0<HH t0).
Definition PP (s:R) := SS (t0+s)<c*c /\ XX t0<=XX (t0+s) /\ 0<GG (t0+s) /\ HH t0<=HH (t0+s).
Lemma cGG t : A<t -> continuous GG t. Proof. intro Ht. eapply cder. now apply dGG. Qed.
Lemma cXX t : A<t -> continuous XX t. Proof. intro Ht. eapply cder. now apply dXX. Qed.
Lemma decale (f:R->R) s : continuous f (t0+s) -> continuous (fun s => f (t0+s)) s.
Proof. intro H. apply (continuous_comp (fun s => t0+s) f). apply (continuous_plus (fun _ => t0) (fun s => s)). apply continuous_const. apply continuous_id. exact H. Qed.
Theorem toujours : forall s, 0<=s -> PP s.
Proof. intros s Hs. pose proof c0 as C0. apply (ind_reelle PP (s+1)); try lra.
 - intro t. unfold PP. destruct (Rlt_dec (SS (t0+t)) (c*c)); [|right; tauto]. destruct (Rle_dec (XX t0) (XX (t0+t))); [|right; tauto]. destruct (Rlt_dec 0 (GG (t0+t))); [|right; tauto]. destruct (Rle_dec (HH t0) (HH (t0+t))); [left|right]; tauto.
 - unfold PP. rewrite Rplus_0_r. repeat split; lra.
 - intros t Ht [P1 [P2 [P3 P4]]]. destruct (cont_ouv (fun s => -SS s) (t0+t) (-(c*c))) as [d1 [d1p H1]]. apply (continuous_opp SS). apply cSS. lra. lra. destruct (cont_ouv GG (t0+t) 0) as [d2 [d2p H2]]. apply cGG. lra. exact P3.
   exists (Rmin d1 d2). split. now apply Rmin_pos. intros u Hu. pose proof (Rmin_l d1 d2) as m1. pose proof (Rmin_r d1 d2) as m2.
   assert (B: forall z, t0+t<=z<=t0+u -> SS z<c*c /\ 0<GG z). { intros z Hz. split. specialize (H1 z). rewrite Rabs_right in H1 by lra. specialize (H1 ltac:(lra)). lra. apply H2. rewrite Rabs_right; lra. }
   assert (M: forall z, t0+t<=z<=t0+u -> XX (t0+t)<=XX z). { intros z Hz. apply (croit XX (fun t => 2*GG t)). lra. intros y Hy. apply dXX. lra. intros y Hy. destruct (B y ltac:(lra)). lra. }
   destruct (B (t0+u) ltac:(lra)) as [b1 b2]. pose proof (M (t0+u) ltac:(lra)) as b3. repeat split; auto. lra. apply Rle_trans with (HH (t0+t)); auto. apply (croit HH dHH). lra. intros y Hy. apply dH. lra. pose proof (M y Hy). lra. intros y Hy. destruct (B y ltac:(lra)). pose proof (M y ltac:(lra)). apply minor; lra.
 - intros t Ht Q. assert (At': A<t0+t) by lra. assert (x1: XX t0<=XX (t0+t)). { apply (cont_ferme (fun s => XX (t0+s)) t (XX t0)); try lra. apply decale,cXX. lra. intros z Hz. apply (Q z Hz). }
   assert (s1: SS (t0+t)<=c*c). { assert (-(c*c)<=-SS (t0+t)); [|lra]. apply (cont_ferme (fun s => -SS (t0+s)) t (-(c*c))); try lra. apply (continuous_opp (fun s => SS (t0+s))). apply decale,cSS. lra. intros z Hz. destruct (Q z Hz). lra. }
   assert (g1: 0<=GG (t0+t)). { apply (cont_ferme (fun s => GG (t0+s)) t 0); try lra. apply decale,cGG. lra. intros z Hz. destruct (Q z Hz) as [_ [_ [g _]]]. lra. }
   assert (h1: HH t0<=HH (t0+t)). { apply (cont_ferme (fun s => HH (t0+s)) t (HH t0)); try lra. apply decale. eapply cder. apply dH; lra. intros z Hz. apply (Q z Hz). }
   repeat split; auto. apply serre; lra. destruct (Req_dec (GG (t0+t)) 0) as [e|n]; [exfalso|lra]. assert (Xp: 0<XX (t0+t)) by nra. destruct (R2t _ Xp) as [r0 r2]. unfold HH in h1. rewrite e in h1. assert (0<=3*Rr (t0+t)/(XX (t0+t)-c*c)). { unfold Rdiv. apply Rmult_le_pos. lra. apply Rlt_le,Rinv_0_lt_compat. lra. } replace (0*0/(2*XX (t0+t))) with 0 in h1 by (field; lra). unfold HH in H0. lra. Qed.
Theorem evasion : exists v, 0<v /\ forall t, t0<=t -> dab t</h /\ v*(t-t0)<dac t /\ v*(t-t0)<dbc t.
Proof. pose proof c0 as C0. set (v := sqrt (2*HH t0)). assert (v0: 0<v) by (apply sqrt_lt_R0; lra). assert (v2: v*v = 2*HH t0) by (apply sqrt_sqrt; lra). exists v. split; auto.
 assert (V: forall t, t0<=t -> v<=GG t/Rr t /\ 0<Rr t /\ Rr t*Rr t = XX t /\ SS t<c*c /\ c*c<XX t). { intros t Ht. destruct (toujours (t-t0) ltac:(lra)) as [P1 [P2 [P3 P4]]]. replace (t0+(t-t0)) with t in * by ring. assert (Xp: 0<XX t) by nra. destruct (R2t t Xp) as [r0 r2]. repeat split; auto; try lra.
   assert (K: 2*HH t0<=GG t*GG t/XX t). { assert (0<=3*Rr t/(XX t-c*c)). { unfold Rdiv. apply Rmult_le_pos. lra. apply Rlt_le,Rinv_0_lt_compat. lra. } assert (E: HH t = GG t*GG t/XX t/2-3*Rr t/(XX t-c*c)) by (unfold HH; field; lra). lra. }
   rewrite <- r2 in K. replace (GG t*GG t/(Rr t*Rr t)) with ((GG t/Rr t)*(GG t/Rr t)) in K by (field; lra). assert (0<GG t/Rr t) by now apply Rdiv_lt_0_compat. nra. }
 assert (Q0: c<Rr t0). { destruct (V t0 ltac:(lra)) as [_ [r0 [r2 [_ x]]]]. nra. }
 assert (L: forall t, t0<=t -> Rr t0+v*(t-t0)<=Rr t). { intros t Ht. assert (Rr t0-v*t0<=Rr t-v*t); [|lra]. apply (croit (fun t => Rr t-v*t) (fun t => GG t/Rr t-v)); auto. intros y Hy. destruct (V y ltac:(lra)) as [_ [r0 [r2 _]]]. assert (D: is_derive Rr y (GG y/Rr y)) by (apply dRr; nra). auto_derive. repeat split; eexists; eassumption. rewrite (UD Rr y _ D). ring. intros y Hy. destruct (V y ltac:(lra)) as [k _]. lra. }
 intros t Ht. destruct (V t Ht) as [_ [r0 [r2 [s1 x1]]]]. specialize (L t Ht). destruct (N t ltac:(lra)) as [p1 [p2 [p3 _]]]. destruct (dists t ltac:(lra)) as [D0 [D1 D2]]. assert (c2: 2*c = /h) by (unfold c; field; lra). split.
 - rewrite <- c2. nra.
 - assert (sp: 0<=SS t) by (unfold SS; pose proof (Rle_0_sqr (rx t)); pose proof (Rle_0_sqr (ry t)); unfold Rsqr in *; lra). pose proof (csb (px t) (py t) (rx t) (ry t)) as K. fold (XX t) (SS t) in K. set (q := px t*rx t+py t*ry t) in *.
   assert (K1: q*q<=(Rr t*c)*(Rr t*c)). { apply Rle_trans with (XX t*SS t); auto. rewrite <- r2. replace (Rr t*c*(Rr t*c)) with (Rr t*Rr t*(c*c)) by ring. apply Rmult_le_compat_l; nra. } assert (rc: 0<Rr t*c) by now apply Rmult_lt_0_compat. assert (K2: -(Rr t*c)<=q<=Rr t*c) by (split; nra).
   assert (E1: dac t*dac t = XX t+SS t+2*q) by (rewrite D1; unfold XX,SS,q; ring). assert (E2: dbc t*dbc t = XX t+SS t-2*q) by (rewrite D2; unfold XX,SS,q; ring).
   assert (sq: exists u, 0<=u /\ u*u = SS t) by (exists (sqrt (SS t)); split; [apply sqrt_pos|now apply sqrt_sqrt]). destruct sq as [u [u0 u2]]. assert (uc_: u<c) by nra.
   assert (K3: -(Rr t*u)<=q<=Rr t*u). { assert (K4: q*q<=(Rr t*u)*(Rr t*u)) by (replace (Rr t*u*(Rr t*u)) with (Rr t*Rr t*(u*u)) by ring; rewrite r2,u2; exact K). assert (0<=Rr t*u) by nra. split; nra. }
   assert (Z: forall d, 0<d -> (Rr t-u)*(Rr t-u)<=d*d -> v*(t-t0)<d). { intros d Hd Hq. assert (Rr t-u<=d) by nra. nra. }
   split; apply Z; auto; nra. Qed.
End M.
