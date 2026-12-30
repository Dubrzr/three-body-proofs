(* Equations z' = h p(z) ou p est donne par une suite d'operations (sommes et produits) : suites de Taylor, majorants, solution, pentes. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List. From Coquelicot Require Import Coquelicot. Require Import Suite Reste.
Import ListNotations. Open Scope R_scope.
(* un environnement est lu a partir de la derniere valeur calculee *)
Inductive op := Mu (i j:nat) | Li (m:nat) (c:Z) (l:list (Z*nat)).
Fixpoint lc (l:list (Z*nat)) (e:list R) : R := match l with [] => 0 | (c,i)::l => IZR c*nth i e 0+lc l e end.
Definition vo (o:op) (e:list R) : R := match o with Mu i j => nth i e 0*nth j e 0 | Li m c l => (IZR c+lc l e)/2^m end.
Fixpoint run (Q:list op) (e:list R) : list R := match Q with [] => e | o::Q => run Q (vo o e::e) end.
Definition z_ : nat->R := fun _ => 0.
Definition cst (c:R) (k:nat) : R := match k with O => c | _ => 0 end.
Fixpoint lcs (l:list (Z*nat)) (e:list (nat->R)) (k:nat) : R := match l with [] => 0 | (c,i)::l => IZR c*nth i e z_ k+lcs l e k end.
Definition so (o:op) (e:list (nat->R)) : nat->R := match o with Mu i j => PS_mult (nth i e z_) (nth j e z_) | Li m c l => fun k => /2^m*(cst (IZR c) k+lcs l e k) end.
Fixpoint runs (Q:list op) (e:list (nat->R)) : list (nat->R) := match Q with [] => e | o::Q => runs Q (so o e::e) end.
Fixpoint lcm (l:list (Z*nat)) (e:list R) : R := match l with [] => 0 | (c,i)::l => Rabs (IZR c)*nth i e 0+lcm l e end.
Definition mo (o:op) (e:list R) : R := match o with Mu i j => nth i e 0*nth j e 0 | Li m c l => /2^m*(Rabs (IZR c)+lcm l e) end.
Fixpoint runm (Q:list op) (e:list R) : list R := match Q with [] => e | o::Q => runm Q (mo o e::e) end.
Lemma p2p m : 0</2^m. Proof. apply Rinv_0_lt_compat,pow_lt. lra. Qed.
(* chaque ordre ne depend que des ordres inferieurs *)
Definition eqn n (e e':list (nat->R)) := forall i k, (k<=n)%nat -> nth i e z_ k = nth i e' z_ k.
Lemma lcs_loc l e e' k : (forall i, nth i e z_ k = nth i e' z_ k) -> lcs l e k = lcs l e' k.
Proof. intro H. induction l as [|[c i] l IH]; simpl; auto. now rewrite IH,H. Qed.
Lemma so_loc o e e' n : eqn n e e' -> eqn n (so o e::e) (so o e'::e').
Proof. intros H [|i] k Hk; cbn [nth]; [|now apply H]. destruct o as [i j|m c l]; cbn [so]. - apply PSm_ext; intros q Hq; apply H; lia. - do 2 f_equal. apply lcs_loc. intro i. now apply H. Qed.
Lemma runs_loc Q : forall e e' n, eqn n e e' -> eqn n (runs Q e) (runs Q e'). Proof. induction Q as [|o Q IH]; intros e e' n H; simpl; auto. apply IH. now apply so_loc. Qed.
(* normes *)
Definition majn n (e:list (nat->R)) (m:list R) := forall i, Nf (nth i e z_) n<=nth i m 0.
Lemma Nf_cst c n : Nf (cst c) n = Rabs c. Proof. induction n. unfold Nf. simpl. ring. unfold Nf in *. rewrite tech5,IHn. simpl. rewrite Rabs_R0. ring. Qed.
Lemma Nf_z n : Nf z_ n = 0. Proof. induction n. unfold Nf,z_. simpl. rewrite Rabs_R0. ring. unfold Nf in *. rewrite tech5,IHn. unfold z_. rewrite Rabs_R0. ring. Qed.
Lemma lcs_maj l e m n : majn n e m -> Nf (lcs l e) n<=lcm l m.
Proof. intro H. induction l as [|[c i] l IH]; simpl. - change (fun _ => 0) with z_. rewrite Nf_z. lra.
 - eapply Rle_trans. apply (Nf_plus (fun k => IZR c*nth i e z_ k) (lcs l e)). apply Rplus_le_compat; auto. rewrite Nf_scal. apply Rmult_le_compat_l. apply Rabs_pos. apply H. Qed.
Lemma so_maj o e m n : majn n e m -> majn n (so o e::e) (mo o m::m).
Proof. intros H [|i]; cbn [nth]; auto. destruct o as [i j|q c l]; cbn [so mo]. - apply Nf_prod; apply H.
 - rewrite Nf_scal,(Rabs_right (/2^q)) by (apply Rle_ge,Rlt_le,p2p). apply Rmult_le_compat_l. apply Rlt_le,p2p. eapply Rle_trans. apply Nf_plus. rewrite Nf_cst. apply Rplus_le_compat_l. now apply lcs_maj. Qed.
Lemma runs_maj Q : forall e m n, majn n e m -> majn n (runs Q e) (runm Q m). Proof. induction Q as [|o Q IH]; intros e m n H; simpl; auto. apply IH. now apply so_maj. Qed.
(* sommes des series *)
Definition ps (e:list (nat->R)) (s:R) : list R := map (fun f => PSeries f s) e.
Lemma PS_z s : PSeries z_ s = 0. Proof. apply PSeries_const_0. Qed.
Lemma nth_ps e s i : nth i (ps e s) 0 = PSeries (nth i e z_) s. Proof. unfold ps. rewrite <- (PS_z s). apply (map_nth (fun f => PSeries f s) e z_ i). Qed.
Lemma b_cst c : borne (cst c) (Rabs c). Proof. intro n. rewrite Nf_cst. lra. Qed.
Lemma PS_cst c s : Rabs s<8 -> PSeries (cst c) s = c.
Proof. intro S. rewrite PSeries_decr_1. - rewrite (PSeries_ext (PS_decr_1 (cst c)) z_) by reflexivity. rewrite PS_z. simpl. ring. - apply CV_radius_inside. eapply rayon; [apply b_cst|auto]. Qed.
Section Somme.
Variable s:R. Hypothesis S8:Rabs s<8.
Definition maj (e:list (nat->R)) (m:list R) := forall n, majn n e m.
Lemma maj_b e m i : maj e m -> borne (nth i e z_) (nth i m 0). Proof. intros H n. apply H. Qed.
Lemma lcs_b l e m : maj e m -> borne (lcs l e) (lcm l m). Proof. intros H n. apply lcs_maj,H. Qed.
Lemma lcs_ps l e m : maj e m -> PSeries (lcs l e) s = lc l (ps e s).
Proof. intro H. induction l as [|[c i] l IH]; cbn [lcs lc]. apply PSeries_const_0. rewrite <- IH,nth_ps,<- ps_s. eapply (ps_p (fun k => IZR c*nth i e z_ k) (lcs l e)); [apply b_scal,(maj_b _ _ _ H)|apply (lcs_b _ _ _ H)|auto]. Qed.
Lemma so_ps o e m : maj e m -> PSeries (so o e) s = vo o (ps e s).
Proof. intro H. destruct o as [i j|q c l]; cbn [so vo]. - rewrite !nth_ps. eapply ps_m; [apply (maj_b _ _ _ H)|apply (maj_b _ _ _ H)|auto].
 - rewrite ps_s. erewrite ps_p; [|apply b_cst|apply (lcs_b _ _ _ H)|auto]. rewrite PS_cst,(lcs_ps _ _ _ H) by auto. unfold Rdiv. ring. Qed.
Lemma runs_ps Q : forall e m, maj e m -> ps (runs Q e) s = run Q (ps e s).
Proof. induction Q as [|o Q IH]; intros e m H; simpl; auto. rewrite (IH _ (mo o m::m)). - cbn [ps map]. fold (ps e s). now rewrite (so_ps o e m H). - intro n. apply so_maj,H. Qed.
End Somme.
(* la recurrence *)
Section Rec.
Variables (Q:list op) (outs:list nat) (h:R).
Notation ot i := (nth i outs 0%nat).
Section Une.
Variable y:list R. Hypothesis Ly : length outs = length y.
Notation d := (length y).
Fixpoint JJ (n:nat) : list (nat->R) := match n with O => map (fun (a:R) (_:nat) => a) y
 | S n => let J := JJ n in let W := runs Q J in map (fun i k => if Nat.leb k n then nth i J z_ k else h*nth (ot i) W z_ n/INR (S n)) (seq 0 d) end.
Definition F (i:nat) : nat->R := if Nat.ltb i d then fun k => nth i (JJ k) z_ k else z_.
Definition Fs := map F (seq 0 d).
Lemma nth_map_seq {T} (f:nat->T) i n z : nth i (map f (seq 0 n)) z = if Nat.ltb i n then f i else z.
Proof. destruct (Nat.ltb_spec i n) as [H|H]. - rewrite (nth_indep _ z (f 0%nat)) by (rewrite map_length,seq_length; auto). now rewrite (map_nth f (seq 0 n) 0%nat i),seq_nth. - apply nth_overflow. now rewrite map_length,seq_length. Qed.
Lemma nth_Fs i : nth i Fs z_ = F i. Proof. unfold Fs. rewrite nth_map_seq. unfold F. destruct (Nat.ltb i d); reflexivity. Qed.
Lemma JJ_len n : length (JJ n) = d. Proof. destruct n; simpl. now rewrite map_length. now rewrite map_length,seq_length. Qed.
Lemma JJ_stab n : forall i k, (k<=n)%nat -> nth i (JJ n) z_ k = F i k.
Proof. induction n as [|n IH]; intros i k H; unfold F; destruct (Nat.ltb_spec i d) as [L|L]; try (rewrite nth_overflow by (rewrite JJ_len; auto); reflexivity). - now replace k with 0%nat by lia.
 - destruct (Nat.eq_dec k (S n)) as [->|N]. reflexivity. cbn [JJ]. rewrite nth_map_seq. replace (Nat.ltb i d) with true by (symmetry; now apply Nat.ltb_lt). replace (Nat.leb k n) with true by (symmetry; apply Nat.leb_le; lia). rewrite IH by lia. unfold F. replace (Nat.ltb i d) with true by (symmetry; now apply Nat.ltb_lt). reflexivity. Qed.
Lemma F_0 i : F i 0%nat = nth i y 0.
Proof. unfold F. destruct (Nat.ltb_spec i d) as [L|L]. - cbn [JJ]. pose proof (map_nth (fun (a:R) (_:nat) => a) y 0 i) as K. cbv beta in K. rewrite (nth_indep _ z_ (fun _:nat => 0)) by (rewrite map_length; auto). now rewrite K. - now rewrite nth_overflow. Qed.
Lemma F_S i n : (i<d)%nat -> F i (S n) = h*nth (ot i) (runs Q Fs) z_ n/INR (S n).
Proof. intro L. unfold F at 1. replace (Nat.ltb i d) with true by (symmetry; now apply Nat.ltb_lt). cbn [JJ]. rewrite nth_map_seq. replace (Nat.ltb i d) with true by (symmetry; now apply Nat.ltb_lt). replace (Nat.leb (S n) n) with false by (symmetry; apply Nat.leb_gt; lia).
 f_equal. f_equal. apply (runs_loc Q (JJ n) Fs n). intros j k Hk. rewrite nth_Fs. now apply JJ_stab. lia. Qed.
Hypothesis h0 : 0<=h.
Variable M:list R.
Definition majo := (forall i, 0<=nth i M 0) /\ forall i, (i<d)%nat -> Rabs (nth i y 0)+8*(h*nth (ot i) (runm Q M) 0)<=nth i M 0.
Hypothesis HM : majo.
Lemma runm_pos P0 : forall e, (forall i, 0<=nth i e 0) -> forall i, 0<=nth i (runm P0 e) 0.
Proof. assert (L: forall l e, (forall i, 0<=nth i e 0) -> 0<=lcm l e). { induction l as [|[c i] l IH]; intros e H; simpl. lra. pose proof (IH e H). pose proof (Rmult_le_pos _ _ (Rabs_pos (IZR c)) (H i)). lra. }
 induction P0 as [|o P0 IH]; intros e H; simpl; auto. apply IH. intros [|i]; cbn [nth]; auto. destruct o as [i j|m c l]; cbn [mo]. now apply Rmult_le_pos. apply Rmult_le_pos. apply Rlt_le,p2p. pose proof (L l e H). pose proof (Rabs_pos (IZR c)). lra. Qed.
Theorem majore : maj Fs M.
Proof. destruct HM as [P0 H]. intro n. induction n as [|n IH]; intro i; rewrite nth_Fs.
 - unfold Nf. cbn [sum_f_R0 pow]. rewrite Rmult_1_r,F_0. destruct (Nat.ltb_spec i d) as [L|L]. pose proof (H i L). pose proof (Rmult_le_pos _ _ h0 (runm_pos Q M P0 (ot i))). lra. rewrite nth_overflow by auto. rewrite Rabs_R0. auto.
 - destruct (Nat.ltb_spec i d) as [L|L].
   + eapply Rle_trans. apply (pas_nxt (F i) (nth (ot i) (runs Q Fs) z_) h n h0). intro k. now apply F_S. rewrite F_0. eapply Rle_trans; [|apply (H i L)]. apply Rplus_le_compat_l. apply Rmult_le_compat_l. lra. apply Rmult_le_compat_l; auto. apply (runs_maj Q Fs M n IH).
   + unfold F. replace (Nat.ltb i d) with false by (symmetry; now apply Nat.ltb_ge). rewrite Nf_z. apply P0. Qed.
Definition Y (s:R) : list R := ps Fs s.
Lemma Y_nth s i : nth i (Y s) 0 = PSeries (F i) s. Proof. unfold Y. now rewrite nth_ps,nth_Fs. Qed.
Lemma Y_len s : length (Y s) = d. Proof. unfold Y,ps,Fs. now rewrite !map_length,seq_length. Qed.
Lemma bF i : borne (F i) (nth i M 0). Proof. intro n. rewrite <- nth_Fs. apply majore. Qed.
Theorem ode s i : Rabs s<8 -> (i<d)%nat -> is_derive (fun s => nth i (Y s) 0) s (h*nth (ot i) (run Q (Y s)) 0).
Proof. intros S L. apply (is_derive_ext (PSeries (F i))). intro t. now rewrite Y_nth. unfold Y. rewrite <- (runs_ps s S Q Fs M majore),nth_ps. replace (h*PSeries (nth (ot i) (runs Q Fs) z_) s) with (PSeries (PS_derive (F i)) s).
 - apply is_derive_PSeries. eapply rayon; [apply bF|auto]. - rewrite <- ps_s. apply PSeries_ext. intro n. unfold PS_derive. rewrite F_S by auto. field. apply not_0_INR. lia. Qed.
Lemma Y_0 : Y 0 = y.
Proof. apply (nth_ext _ _ 0 0). apply Y_len. intros i _. now rewrite Y_nth,PSeries_0,F_0. Qed.
Lemma Y_reste s i N : Rabs s<8 -> Rabs (nth i (Y s) 0-sum_f_R0 (fun k => F i k*s^k) N)<=(Rabs s/8)^(S N)*nth i M 0.
Proof. intro S. rewrite Y_nth. apply reste; auto. apply bF. Qed.
Lemma Y_tube s i : Rabs s<8 -> Rabs (nth i (Y s) 0-nth i y 0)<=Rabs s/8*(nth i M 0-Rabs (nth i y 0)).
Proof. intro S. rewrite Y_nth. pose proof (reste_fin (F i) (nth i M 0) s 0 (bF i) S) as R. unfold Nf in R. cbn [sum_f_R0 pow] in R. rewrite !Rmult_1_r,F_0 in R. exact R. Qed.
End Une.
End Rec.
