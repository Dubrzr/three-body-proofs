(* Les rayons dont les frequences ne sont pas diophantiennes forment un ensemble petit. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List ClassicalChoice. From Coquelicot Require Import Coquelicot. Require Import Serie Alg Four Four2 Deriv Div Div2 Init Init4 Dioph Couv Petit Etat. Import ListNotations. Open Scope R_scope.
Lemma pi_maj : PI<=31416/10000.
Proof. destruct (PI_2_3_7_ineq 2) as [_ H]. cbn [Nat.mul Nat.add] in H. unfold sum_f_R0,tg_alt,PI_2_3_7_tg,Ratan_seq in H. simpl in H. lra. Qed.
Lemma jordan y : Rabs y<=PI/2 -> Rabs y<=2*Rabs (sin y).
Proof. assert (P: forall y, 0<=y<=PI/2 -> y<=2*sin y).
 { intros z Hz. pose proof PI_RGT_0 as pi0. pose proof PI_4 as p4. destruct (Rle_dec z (PI/3)) as [h|h].
   - destruct (Req_dec z 0) as [->|N]. rewrite sin_0. lra. destruct (MVT_gen (fun x => 2*sin x-x) 0 z (fun x => 2*cos x-1)) as [c [Hc E]]. intros x _. auto_derive; [auto|ring]. intros x _. apply derivable_continuous_pt. exists (2*cos x-1). apply is_derive_Reals. auto_derive; [auto|ring]. rewrite Rmin_left,Rmax_right in Hc by lra. rewrite sin_0 in E. assert (1/2<=cos c). { rewrite <- cos_PI3. apply cos_decr_1; lra. } assert (0<=(2*cos c-1)*(z-0)) by (apply Rmult_le_pos; lra). lra.
   - assert (sin (PI/3)<=sin z) by (apply sin_incr_1; lra). rewrite sin_PI3 in H. assert (17/10<=sqrt 3) by (rewrite <- (sqrt_square (17/10)) by lra; apply sqrt_le_1; lra). pose proof pi_maj. lra. }
 intro H. destruct (Rle_dec 0 y) as [h|h]. rewrite Rabs_right in H |- * by lra. eapply Rle_trans. apply P. lra. apply Rmult_le_compat_l. lra. apply Rle_abs. rewrite Rabs_left in H |- * by lra. eapply Rle_trans. apply P. lra. rewrite sin_neg. apply Rmult_le_compat_l. lra. rewrite <- Rabs_Ropp. apply Rle_abs. Qed.
Lemma sin_npi n x : Rabs (sin (x+INR n*PI)) = Rabs (sin x).
Proof. induction n as [|n IH]. cbn. f_equal. f_equal. ring. rewrite S_INR. replace (x+(INR n+1)*PI) with ((x+INR n*PI)+PI) by ring. rewrite neg_sin,Rabs_Ropp. exact IH. Qed.
Lemma sin_zpi n x : Rabs (sin (x-IZR n*PI)) = Rabs (sin x).
Proof. destruct (Z_le_dec 0 n) as [h|h]. rewrite <- (sin_npi (Z.to_nat n) (x-IZR n*PI)). rewrite INR_IZR_INZ,Z2Nat.id by lia. do 2 f_equal. ring. rewrite <- (sin_npi (Z.to_nat (-n)) x). rewrite INR_IZR_INZ,Z2Nat.id by lia. rewrite opp_IZR. do 2 f_equal. ring. Qed.
Lemma proche x : exists n:Z, Rabs (x-IZR n*PI)<=PI/2 /\ Rabs (x-IZR n*PI)<=2*Rabs (sin x).
Proof. pose proof PI_RGT_0 as p0. destruct (archimed (x/PI-1/2)) as [h1 h2]. set (n := up (x/PI-1/2)) in *. assert (E: x = x/PI*PI) by (field; lra). assert (H: Rabs (x-IZR n*PI)<=PI/2). { rewrite E at 1. replace (x/PI*PI-IZR n*PI) with ((x/PI-IZR n)*PI) by ring. rewrite Rabs_mult,(Rabs_right PI) by lra. replace (PI/2) with (/2*PI) by field. apply Rmult_le_compat_r. lra. apply Rabs_le. lra. } exists n. split; auto. rewrite <- (sin_zpi n x). now apply jordan. Qed.
Lemma petit_swap A e : petit A e -> petit (fun z => A (snd z,fst z)) e.
Proof. intros [f [Hf [W [HW E]]]]. exists (fun n => map (fun r:rect => let '(x1,x2,y1,y2) := r in (y1,y2,x1,x2)) (f n)). split.
 - intros [x y] Hz. destruct (Hf _ Hz) as [n [[[[x1 x2] y1] y2] [Hr Ir]]]. exists n,(y1,y2,x1,x2). split. apply (in_map (fun r:rect => let '(x1,x2,y1,y2) := r in (y1,y2,x1,x2)) (f n) (x1,x2,y1,y2) Hr). cbn in Ir |- *. tauto.
 - exists W. split; auto. apply (ser_ext (fun n => arl (f n))); auto. intro n. induction (f n) as [|[[[x1 x2] y1] y2] l IH]. reflexivity. cbn [map arl fold_right]. fold (arl l). fold (arl (map (fun r:rect => let '(x1,x2,y1,y2) := r in (y1,y2,x1,x2)) l)). rewrite IH. cbn [ar]. ring. Qed.
Lemma tele : ser (fun n => /(INR (S n)*INR (S (S n)))) 1.
Proof. assert (P: forall n, sum_f_R0 (fun n => /(INR (S n)*INR (S (S n)))) n = 1-/INR (S (S n))). { induction n as [|n IH]. cbn. field. cbn [sum_f_R0]. rewrite IH. pose proof (pos_INR n) as q. rewrite (S_INR (S (S n))),(S_INR (S n)),(S_INR n). field. repeat split; lra. }
 rewrite ser_eps. intros e He. destruct (INR_unbounded (/e)) as [N HN]. exists N. intros n Hn. rewrite P. replace (1-/INR (S (S n))-1) with (-/INR (S (S n))) by ring. rewrite Rabs_Ropp. assert (Q: INR N<=INR (S (S n))) by (apply le_INR; lia). assert (0</e) by now apply Rinv_0_lt_compat. rewrite Rabs_right by (apply Rle_ge,Rlt_le,Rinv_0_lt_compat; lra). apply Rmult_lt_reg_l with (/e); auto. rewrite Rinv_l by lra. apply Rmult_lt_reg_r with (INR (S (S n))). lra. rewrite Rmult_assoc,Rinv_l by lra. lra. Qed.
Section M.
Variables (al:R*R)(b bi:nat->nat->R)(s gam:R).
Hypotheses (Hs:0<s<=1)(Hg:0<gam)(Hbi:forall c c', (c<2)%nat -> (c'<2)%nat -> b c 0%nat*bi 0%nat c'+b c 1%nat*bi 1%nat c' = dl c c').
Definition carre (z:R*R) := 1<=fst z<=2 /\ 1<=snd z<=2.
Definition uu (k:Z*Z) := IZR (fst k)*b 0%nat 0%nat+IZR (snd k)*b 1%nat 0%nat. Definition vv (k:Z*Z) := IZR (fst k)*b 0%nat 1%nat+IZR (snd k)*b 1%nat 1%nat.
Lemma nfR k : nf k = Rabs (IZR (fst k))+Rabs (IZR (snd k)). Proof. unfold nf. now rewrite plus_IZR,!abs_IZR. Qed.
Lemma uv_maj k : Rabs (uu k)+Rabs (vv k)<=Bb b*nf k.
Proof. unfold uu,vv,Bb. rewrite nfR. pose proof (Rabs_triang (IZR (fst k)*b 0%nat 0%nat) (IZR (snd k)*b 1%nat 0%nat)) as T1. pose proof (Rabs_triang (IZR (fst k)*b 0%nat 1%nat) (IZR (snd k)*b 1%nat 1%nat)) as T2. rewrite !Rabs_mult in T1,T2. pose proof (Rabs_pos (IZR (fst k))) as p1. pose proof (Rabs_pos (IZR (snd k))) as p2. set (x := Rabs (IZR (fst k))) in *. set (y := Rabs (IZR (snd k))) in *. pose proof (Rabs_pos (b 0%nat 0%nat)). pose proof (Rabs_pos (b 0%nat 1%nat)). pose proof (Rabs_pos (b 1%nat 0%nat)). pose proof (Rabs_pos (b 1%nat 1%nat)). nra. Qed.
Lemma uv_min k : nf k<=Bi bi*Rmax (Rabs (uu k)) (Rabs (vv k)).
Proof. assert (E: forall c', (c'<2)%nat -> (match c' with O => IZR (fst k) | _ => IZR (snd k) end) = uu k*bi 0%nat c'+vv k*bi 1%nat c'). { intros c' Hc'. pose proof (Hbi 0 c' ltac:(lia) Hc') as h0. pose proof (Hbi 1 c' ltac:(lia) Hc') as h1. unfold uu,vv. replace ((IZR (fst k)*b 0%nat 0%nat+IZR (snd k)*b 1%nat 0%nat)*bi 0%nat c'+(IZR (fst k)*b 0%nat 1%nat+IZR (snd k)*b 1%nat 1%nat)*bi 1%nat c') with (IZR (fst k)*(b 0%nat 0%nat*bi 0%nat c'+b 0%nat 1%nat*bi 1%nat c')+IZR (snd k)*(b 1%nat 0%nat*bi 0%nat c'+b 1%nat 1%nat*bi 1%nat c')) by ring. rewrite h0,h1. destruct c' as [|[|c']]; try lia; unfold dl; cbn [Nat.eqb]; ring. }
 pose proof (E 0%nat ltac:(lia)) as e0. pose proof (E 1%nat ltac:(lia)) as e1. rewrite nfR,e0,e1. set (m := Rmax (Rabs (uu k)) (Rabs (vv k))). pose proof (Rmax_l (Rabs (uu k)) (Rabs (vv k))) as m1. pose proof (Rmax_r (Rabs (uu k)) (Rabs (vv k))) as m2. fold m in m1,m2. pose proof (Rabs_pos (uu k)) as u0. pose proof (Rabs_pos (vv k)) as v0.
 assert (G: forall x y, Rabs (uu k*x+vv k*y)<=m*(Rabs x+Rabs y)). { intros. eapply Rle_trans. apply Rabs_triang. rewrite !Rabs_mult,Rmult_plus_distr_l. apply Rplus_le_compat; apply Rmult_le_compat_r; auto; apply Rabs_pos. } pose proof (G (bi 0%nat 0%nat) (bi 1%nat 0%nat)). pose proof (G (bi 0%nat 1%nat) (bi 1%nat 1%nat)). unfold Bi. lra. Qed.
Lemma phom k z : ph k (om al b s z) = ph k al+s*s*(uu k*(fst z*fst z)+vv k*(snd z*snd z)). Proof. unfold ph,om,uu,vv. cbn [fst snd]. ring. Qed.
End M.
