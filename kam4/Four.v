(* Fonctions de deux angles, sommes absolument convergentes d'ondes a cos(k.x) + b sin(k.x), dont les coefficients dependent d'un parametre. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List ClassicalChoice. From Coquelicot Require Import Coquelicot. Require Import Serie Alg. Import ListNotations. Open Scope R_scope.
Definition freq := (Z*Z)%type.
Definition nf (k:freq) : R := IZR (Z.abs (fst k)+Z.abs (snd k)).
Definition ph (k:freq) (x:R*R) : R := IZR (fst k)*fst x+IZR (snd k)*snd x.
Definition kad (k k':freq) : freq := (fst k+fst k',snd k+snd k')%Z. Definition ksu (k k':freq) : freq := (fst k-fst k',snd k-snd k')%Z.
Lemma nf0 k : 0<=nf k. Proof. unfold nf. apply IZR_le. lia. Qed.
Lemma nf_ad k k' : nf (kad k k')<=nf k+nf k'. Proof. unfold nf,kad. cbn [fst snd]. rewrite <- plus_IZR. apply IZR_le. lia. Qed.
Lemma nf_su k k' : nf (ksu k k')<=nf k+nf k'. Proof. unfold nf,ksu. cbn [fst snd]. rewrite <- plus_IZR. apply IZR_le. lia. Qed.
Lemma ph_ad k k' x : ph (kad k k') x = ph k x+ph k' x. Proof. unfold ph,kad. cbn [fst snd]. rewrite !plus_IZR. ring. Qed.
Lemma ph_su k k' x : ph (ksu k k') x = ph k x-ph k' x. Proof. unfold ph,ksu. cbn [fst snd]. rewrite !minus_IZR. ring. Qed.
Section F.
Context {L:Type} {cb:(L->R)->R->Prop}. Hypothesis C : calg cb.
Record term := Tm { tk:freq; ta:L->R; tb:L->R; tm:R }.
Definition okt t := exists m n, cb (ta t) m /\ cb (tb t) n /\ m+n<=tm t.
Definition ev (t:term) (p:L*(R*R)) := ta t (fst p)*cos (ph (tk t) (snd p))+tb t (fst p)*sin (ph (tk t) (snd p)).
Definition evl (s:list term) p := fold_right (fun t a => ev t p+a) 0 s.
Definition wl (r:R) (s:list term) := fold_right (fun t a => tm t*exp (r*nf (tk t))+a) 0 s.
Definition okl s := forall t, In t s -> okt t.
Definition bd (r:R) (F:L*(R*R)->R) (M:R) := exists s:nat->list term, (forall n, okl (s n)) /\ (forall p, ser (fun n => evl (s n) p) (F p)) /\ exists W, ser (fun n => wl r (s n)) W /\ W<=M.
Lemma okt0 t : okt t -> 0<=tm t. Proof. intros [m [n [H [K E]]]]. pose proof (ca_pos _ C _ _ H). pose proof (ca_pos _ C _ _ K). lra. Qed.
Lemma evl_app s s' p : evl (s++s') p = evl s p+evl s' p. Proof. induction s as [|t s IH]; cbn [app evl fold_right]. unfold evl. cbn. ring. fold (evl (s++s') p). fold (evl s p). rewrite IH. ring. Qed.
Lemma wl_app r s s' : wl r (s++s') = wl r s+wl r s'. Proof. induction s as [|t s IH]; cbn [app wl fold_right]. unfold wl. cbn. ring. fold (wl r (s++s')). fold (wl r s). rewrite IH. ring. Qed.
Lemma okl_app s s' : okl s -> okl s' -> okl (s++s'). Proof. intros H K t Ht. apply in_app_or in Ht as [Ht|Ht]; auto. Qed.
Lemma okl_c t s : okt t -> okl s -> okl (t::s). Proof. intros H K u [<-|Hu]; auto. Qed. Lemma okl_n : okl []. Proof. intros t []. Qed.
Lemma wl0 r s : okl s -> 0<=wl r s. Proof. induction s as [|t s IH]; intro H; cbn [wl fold_right]. lra. fold (wl r s). apply Rplus_le_le_0_compat. apply Rmult_le_pos. apply okt0,H. now left. apply Rlt_le,exp_pos. apply IH. intros u Hu. apply H. now right. Qed.
Lemma ev_tm t p : okt t -> Rabs (ev t p)<=tm t.
Proof. intros [m [n [H [K E]]]]. unfold ev. pose proof (ca_abs _ C _ _ (fst p) H) as h. pose proof (ca_abs _ C _ _ (fst p) K) as k. set (y := ph (tk t) (snd p)). assert (c1: Rabs (cos y)<=1) by (apply Rabs_le; apply COS_bound). assert (s1: Rabs (sin y)<=1) by (apply Rabs_le; apply SIN_bound).
 eapply Rle_trans. apply Rabs_triang. rewrite !Rabs_mult. pose proof (Rabs_pos (ta t (fst p))). pose proof (Rabs_pos (tb t (fst p))). assert (Rabs (ta t (fst p))*Rabs (cos y)<=Rabs (ta t (fst p))*1) by (apply Rmult_le_compat_l; auto). assert (Rabs (tb t (fst p))*Rabs (sin y)<=Rabs (tb t (fst p))*1) by (apply Rmult_le_compat_l; auto). lra. Qed.
Lemma exp1 x : 0<=x -> 1<=exp x. Proof. intro H. pose proof (exp_ineq1_le x). lra. Qed.
Lemma evl_wl r s p : 0<=r -> okl s -> Rabs (evl s p)<=wl r s.
Proof. intros r0. induction s as [|t s IH]; intro H; cbn [evl wl fold_right]. rewrite Rabs_R0. lra. fold (evl s p) (wl r s). eapply Rle_trans. apply Rabs_triang. apply Rplus_le_compat. eapply Rle_trans. apply ev_tm,H. now left. rewrite <- (Rmult_1_r (tm t)) at 1. apply Rmult_le_compat_l. apply okt0,H. now left. apply exp1. apply Rmult_le_pos; auto. apply nf0. apply IH. intros u Hu. apply H. now right. Qed.
(* produit de deux ondes *)
Definition pr (t u:term) : list term := [Tm (kad (tk t) (tk u)) (fun l => /2*(ta t l*ta u l-tb t l*tb u l)) (fun l => /2*(ta t l*tb u l+tb t l*ta u l)) (/2*(tm t*tm u)); Tm (ksu (tk t) (tk u)) (fun l => /2*(ta t l*ta u l+tb t l*tb u l)) (fun l => /2*(tb t l*ta u l-ta t l*tb u l)) (/2*(tm t*tm u))].
Lemma pr_ok t u : okt t -> okt u -> okl (pr t u).
Proof. intros [m [n [H [K E]]]] [m' [n' [H' [K' E']]]]. pose proof (ca_pos _ C _ _ H) as p1. pose proof (ca_pos _ C _ _ K) as p2. pose proof (ca_pos _ C _ _ H') as p3. pose proof (ca_pos _ C _ _ K') as p4.
 assert (h: Rabs (/2) = /2) by (apply Rabs_right; lra). assert (Q: (m+n)*(m'+n')<=tm t*tm u) by (apply Rmult_le_compat; lra).
 assert (G: forall f M g N, cb f M -> cb g N -> cb (fun l => /2*(f l+g l)) (/2*(M+N))). { intros. replace (/2*(M+N)) with (Rabs (/2)*(M+N)) by (rewrite h; reflexivity). apply (b_scal C). now apply (ca_add _ C). } assert (G': forall f M g N, cb f M -> cb g N -> cb (fun l => /2*(f l-g l)) (/2*(M+N))). { intros. replace (/2*(M+N)) with (Rabs (/2)*(M+N)) by (rewrite h; reflexivity). apply (b_scal C). now apply (b_sub C). }
 apply okl_c; [|apply okl_c; [|apply okl_n]]; (eexists; eexists; split; [first [apply G'|apply G]; apply (ca_mul _ C); eassumption|split; [first [apply G'|apply G]; apply (ca_mul _ C); eassumption|cbn [tm]; lra]]). Qed.
Lemma pr_ev t u p : evl (pr t u) p = ev t p*ev u p.
Proof. unfold pr,evl,ev. cbn [fold_right tk ta tb]. rewrite ph_ad,ph_su. set (a := ph (tk t) (snd p)). set (b := ph (tk u) (snd p)). rewrite cos_plus,sin_plus,cos_minus,sin_minus. field. Qed.
Lemma pr_wl r t u : 0<=r -> okt t -> okt u -> wl r (pr t u)<=(tm t*exp (r*nf (tk t)))*(tm u*exp (r*nf (tk u))).
Proof. intros r0 Ht Hu. pose proof (okt0 _ Ht) as p1. pose proof (okt0 _ Hu) as p2. unfold pr,wl. cbn [fold_right tk tm]. set (a := nf (tk t)). set (b := nf (tk u)). replace (tm t*exp (r*a)*(tm u*exp (r*b))) with (tm t*tm u*exp (r*(a+b))) by (rewrite Rmult_plus_distr_l,exp_plus; ring).
 assert (E: forall z, z<=a+b -> exp (r*z)<=exp (r*(a+b))). { intros z Hz. destruct (Req_dec z (a+b)) as [->|N]. lra. destruct (Req_dec r 0) as [->|N']. rewrite !Rmult_0_l. lra. apply Rlt_le,exp_increasing. apply Rmult_lt_compat_l; lra. }
 pose proof (E _ (nf_ad (tk t) (tk u))) as e1. pose proof (E _ (nf_su (tk t) (tk u))) as e2. assert (P: 0<=tm t*tm u) by now apply Rmult_le_pos. assert (tm t*tm u*exp (r*nf (kad (tk t) (tk u)))<=tm t*tm u*exp (r*(a+b))) by now apply Rmult_le_compat_l. assert (tm t*tm u*exp (r*nf (ksu (tk t) (tk u)))<=tm t*tm u*exp (r*(a+b))) by now apply Rmult_le_compat_l. lra. Qed.
Definition prl (s s':list term) := flat_map (fun t => flat_map (pr t) s') s.
Lemma pr1_ok t s : okt t -> okl s -> okl (flat_map (pr t) s). Proof. intros H K v Hv. apply in_flat_map in Hv as [u [Hu Hv]]. now apply (pr_ok t u H (K u Hu)). Qed.
Lemma prl_ok s s' : okl s -> okl s' -> okl (prl s s'). Proof. intros H K v Hv. apply in_flat_map in Hv as [u [Hu Hv]]. now apply (pr1_ok u s' (H u Hu) K). Qed.
Lemma pr1_ev t s p : evl (flat_map (pr t) s) p = ev t p*evl s p. Proof. induction s as [|u s IH]; cbn [flat_map]. unfold evl. cbn. ring. rewrite evl_app,pr_ev,IH. unfold evl at 2. cbn [fold_right]. fold (evl s p). ring. Qed.
Lemma prl_ev s s' p : evl (prl s s') p = evl s p*evl s' p. Proof. unfold prl. induction s as [|u s IH]; cbn [flat_map]. unfold evl at 1 2. cbn. ring. rewrite evl_app,pr1_ev,IH. unfold evl at 4. cbn [fold_right]. fold (evl s p). ring. Qed.
Lemma pr1_wl r t s : 0<=r -> okt t -> okl s -> wl r (flat_map (pr t) s)<=tm t*exp (r*nf (tk t))*wl r s.
Proof. intros r0 H. induction s as [|u s IH]; intro K; cbn [flat_map]. unfold wl. cbn. lra. rewrite wl_app. unfold wl at 3. cbn [fold_right]. fold (wl r s). rewrite Rmult_plus_distr_l. apply Rplus_le_compat. apply pr_wl; auto. apply K. now left. apply IH. intros v Hv. apply K. now right. Qed.
Lemma prl_wl r s s' : 0<=r -> okl s -> okl s' -> wl r (prl s s')<=wl r s*wl r s'.
Proof. intros r0 H K. unfold prl. induction s as [|u s IH]; cbn [flat_map]. unfold wl at 1 2. cbn. lra. rewrite wl_app. unfold wl at 3. cbn [fold_right]. fold (wl r s). rewrite Rmult_plus_distr_r. apply Rplus_le_compat. apply pr1_wl; auto. apply H. now left. apply IH. intros v Hv. apply H. now right. Qed.
(* juxtaposition des diagonales *)
Definition conc (f:nat->list term) (n:nat) := flat_map f (seq 0 (S n)).
Lemma conc_S f n : conc f (S n) = conc f n++f (S n). Proof. unfold conc. rewrite seq_S,flat_map_app. cbn [flat_map Nat.add]. now rewrite app_nil_r. Qed.
Lemma conc_ev f n p : evl (conc f n) p = sum_f_R0 (fun j => evl (f j) p) n. Proof. induction n as [|n IH]. unfold conc. cbn. now rewrite app_nil_r. rewrite conc_S,evl_app,IH. reflexivity. Qed.
Lemma conc_wl r f n : wl r (conc f n) = sum_f_R0 (fun j => wl r (f j)) n. Proof. induction n as [|n IH]. unfold conc. cbn. now rewrite app_nil_r. rewrite conc_S,wl_app,IH. reflexivity. Qed.
Lemma conc_ok f n : (forall j, okl (f j)) -> okl (conc f n). Proof. intros H t Ht. apply in_flat_map in Ht as [j [_ Ht]]. now apply (H j). Qed.
End F.
