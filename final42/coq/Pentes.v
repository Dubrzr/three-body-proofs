(* Difference de deux solutions du meme programme : suites des pentes, majorants. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List. From Coquelicot Require Import Coquelicot. Require Import Suite Reste Prog.
Import ListNotations. Open Scope R_scope.
Definition sod (o:op) (e e' k:list (nat->R)) : nat->R := match o with Mu i j => fun n => PS_mult (nth i k z_) (nth j e z_) n+PS_mult (nth j k z_) (nth i e' z_) n | Li m c l => fun n => /2^m*lcs l k n end.
Fixpoint rund (Q:list op) (e e' k:list (nat->R)) : list (nat->R) := match Q with [] => k | o::Q => rund Q (so o e::e) (so o e'::e') (sod o e e' k::k) end.
Definition mod_ (o:op) (m w:list R) : R := match o with Mu i j => nth i w 0*nth j m 0+nth j w 0*nth i m 0 | Li q c l => /2^q*lcm l w end.
Fixpoint runmd (Q:list op) (m w:list R) : list R := match Q with [] => w | o::Q => runmd Q (mo o m::m) (mod_ o m w::w) end.
Definition ecart (t:R) (e e' k:list (nat->R)) := forall i n, nth i e z_ n-nth i e' z_ n = t*nth i k z_ n.
Lemma sum_rev (f:nat->R) n : sum_f_R0 f n = sum_f_R0 (fun k => f (n-k)%nat) n.
Proof. revert f. induction n as [|n IH]; intro f; auto. rewrite tech5,IH,(decomp_sum (fun k => f (S n-k)%nat)) by lia. simpl pred. rewrite Nat.sub_0_r,Rplus_comm. f_equal. Qed.
Lemma PSm_com a b n : PS_mult a b n = PS_mult b a n. Proof. unfold PS_mult. rewrite sum_rev. apply sum_eq. intros i Hi. rewrite Rmult_comm. f_equal. f_equal. lia. Qed.
Lemma PSm_sub a a' b b' ka kb t n : (forall n, a n-a' n = t*ka n) -> (forall n, b n-b' n = t*kb n) -> PS_mult a b n-PS_mult a' b' n = t*(PS_mult ka b n+PS_mult kb a' n).
Proof. intros H K. rewrite (PSm_com kb a'). unfold PS_mult. rewrite <- plus_sum,<- minus_sum,scal_sum. apply sum_eq. intros i _. transitivity ((a i-a' i)*b (n-i)%nat+a' i*(b (n-i)%nat-b' (n-i)%nat)). ring. rewrite H,K. ring. Qed.
Lemma lcs_sub l e e' k t n : ecart t e e' k -> lcs l e n-lcs l e' n = t*lcs l k n.
Proof. intro H. induction l as [|[c i] l IH]; simpl. ring. transitivity (IZR c*(nth i e z_ n-nth i e' z_ n)+(lcs l e n-lcs l e' n)). ring. rewrite H,IH. ring. Qed.
Lemma so_sub o e e' k t : ecart t e e' k -> ecart t (so o e::e) (so o e'::e') (sod o e e' k::k).
Proof. intros H [|i] n; cbn [nth]; [|apply H]. destruct o as [i j|m c l]; cbn [so sod]. - apply PSm_sub; intro; apply H. - pose proof (lcs_sub l e e' k t n H) as E. transitivity (/2^m*(lcs l e n-lcs l e' n)). ring. rewrite E. ring. Qed.
Lemma runs_sub Q : forall e e' k t, ecart t e e' k -> ecart t (runs Q e) (runs Q e') (rund Q e e' k). Proof. induction Q as [|o Q IH]; intros; simpl; auto. apply IH. now apply so_sub. Qed.
Lemma sod_maj o e e' k m w n : majn n e m -> majn n e' m -> majn n k w -> majn n (sod o e e' k::k) (mod_ o m w::w).
Proof. intros H H' K [|i]; cbn [nth]; auto. destruct o as [i j|q c l]; cbn [sod mod_].
 - eapply Rle_trans. apply Nf_plus. apply Rplus_le_compat; apply Nf_prod; auto.
 - rewrite Nf_scal,(Rabs_right (/2^q)) by (apply Rle_ge,Rlt_le,p2p). apply Rmult_le_compat_l. apply Rlt_le,p2p. now apply lcs_maj. Qed.
Lemma rund_maj Q : forall e e' k m w n, majn n e m -> majn n e' m -> majn n k w -> majn n (rund Q e e' k) (runmd Q m w).
Proof. induction Q as [|o Q IH]; intros; simpl; auto. apply IH; [now apply so_maj|now apply so_maj|now apply sod_maj]. Qed.
Lemma runmd_pos Q : forall m w, (forall i, 0<=nth i m 0) -> (forall i, 0<=nth i w 0) -> forall i, 0<=nth i (runmd Q m w) 0.
Proof. assert (L: forall l e, (forall i, 0<=nth i e 0) -> 0<=lcm l e). { induction l as [|[c i] l IH]; intros e H; simpl. lra. pose proof (IH e H). pose proof (Rmult_le_pos _ _ (Rabs_pos (IZR c)) (H i)). lra. }
 induction Q as [|o Q IH]; intros m w H K; simpl; auto. apply IH.
 - intros [|i]; cbn [nth]; auto. destruct o as [i j|q c l]; cbn [mo]. now apply Rmult_le_pos. apply Rmult_le_pos. apply Rlt_le,p2p. pose proof (L l m H). pose proof (Rabs_pos (IZR c)). lra.
 - intros [|i]; cbn [nth]; auto. destruct o as [i j|q c l]; cbn [mod_]. pose proof (Rmult_le_pos _ _ (K i) (H j)). pose proof (Rmult_le_pos _ _ (K j) (H i)). lra. apply Rmult_le_pos. apply Rlt_le,p2p. auto. Qed.
Section D.
Variables (Q:list op) (outs:list nat) (h:R). Hypothesis h0:0<=h.
Variables (y y':list R) (t:R) (k0:list R). Hypotheses (Ly:length outs = length y)(Ly':length outs = length y')(t0:t<>0).
Hypothesis Hk : forall i, nth i y 0-nth i y' 0 = t*nth i k0 0.
Notation F1 := (F Q outs h y). Notation F2 := (F Q outs h y'). Notation E1 := (Fs Q outs h y). Notation E2 := (Fs Q outs h y').
Definition Kc (i n:nat) : R := (F1 i n-F2 i n)/t.
Definition Ks := map Kc (seq 0 (length y)).
Lemma Ks_nth i n : nth i Ks z_ n = Kc i n.
Proof. unfold Ks. rewrite (nth_map_seq). destruct (Nat.ltb_spec i (length y)) as [L|L]; auto. unfold Kc,F. replace (Nat.ltb i (length y)) with false by (symmetry; now apply Nat.ltb_ge). replace (Nat.ltb i (length y')) with false by (symmetry; apply Nat.ltb_ge; lia). unfold z_,Rdiv. ring. Qed.
Lemma Ks_ec : ecart t E1 E2 Ks. Proof. intros i n. rewrite !nth_Fs,Ks_nth. unfold Kc. field. auto. Qed.
Lemma Kc_0 i : Kc i 0%nat = nth i k0 0. Proof. unfold Kc. rewrite !F_0,Hk. field. auto. Qed.
Lemma Kc_S i n : (i<length y)%nat -> Kc i (S n) = h*nth (nth i outs 0%nat) (rund Q E1 E2 Ks) z_ n/INR (S n).
Proof. intro L. unfold Kc. rewrite !F_S by (auto; lia). pose proof (runs_sub Q _ _ _ _ Ks_ec (nth i outs 0%nat) n) as E. assert (N: INR (S n)<>0) by (apply not_0_INR; lia).
 transitivity (h*(nth (nth i outs 0%nat) (runs Q E1) z_ n-nth (nth i outs 0%nat) (runs Q E2) z_ n)/INR (S n)/t). field; auto. rewrite E. field; auto. Qed.
Variables M W:list R. Hypotheses (HM:maj E1 M)(HM':maj E2 M)(M0:forall i, 0<=nth i M 0).
Hypotheses (W0:forall i, 0<=nth i W 0)(HW:forall i, (i<length y)%nat -> Rabs (nth i k0 0)+8*(h*nth (nth i outs 0%nat) (runmd Q M W) 0)<=nth i W 0).
Theorem K_maj : maj Ks W.
Proof. intro n. induction n as [|n IH]; intro i; rewrite (Nf_ext _ (Kc i)) by (intros; apply Ks_nth).
 - unfold Nf. cbn [sum_f_R0 pow]. rewrite Rmult_1_r,Kc_0. destruct (Nat.ltb_spec i (length y)) as [L|L]. pose proof (HW i L). pose proof (Rmult_le_pos _ _ h0 (runmd_pos Q M W M0 W0 (nth i outs 0%nat))). lra.
   replace (nth i k0 0) with 0. rewrite Rabs_R0. auto. pose proof (Hk i) as E. rewrite !nth_overflow in E by lia. symmetry. apply Rmult_eq_reg_l with t; auto. lra.
 - destruct (Nat.ltb_spec i (length y)) as [L|L].
   + eapply Rle_trans. apply (pas_nxt (Kc i) (nth (nth i outs 0%nat) (rund Q E1 E2 Ks) z_) h n h0). intro k. now apply Kc_S. rewrite Kc_0. eapply Rle_trans; [|apply (HW i L)]. apply Rplus_le_compat_l. apply Rmult_le_compat_l. lra. apply Rmult_le_compat_l; auto. apply (rund_maj Q E1 E2 Ks M W n (HM n) (HM' n) IH).
   + rewrite (Nf_ext _ z_). rewrite Nf_z. auto. intros k _. unfold Kc,F. replace (Nat.ltb i (length y)) with false by (symmetry; now apply Nat.ltb_ge). replace (Nat.ltb i (length y')) with false by (symmetry; apply Nat.ltb_ge; lia). unfold z_,Rdiv. ring. Qed.
Lemma bK i : borne (Kc i) (nth i W 0). Proof. intro n. rewrite <- (Nf_ext (nth i Ks z_)) by (intros; apply Ks_nth). apply K_maj. Qed.
Theorem Y_sub s i : Rabs s<8 -> nth i (Y Q outs h y s) 0-nth i (Y Q outs h y' s) 0 = t*PSeries (Kc i) s.
Proof. intro S8. rewrite !Y_nth. assert (B1: borne (F1 i) (nth i M 0)) by (intro n; rewrite <- nth_Fs; apply HM). assert (B2: borne (F2 i) (nth i M 0)) by (intro n; rewrite <- nth_Fs; apply HM').
 rewrite <- ps_s. rewrite (PSeries_ext (fun k => t*Kc i k) (fun k => F1 i k+(-1)*F2 i k)) by (intro n; unfold Kc; field; auto). erewrite (ps_p (F1 i) (fun k => (-1)*F2 i k)); [|exact B1|apply b_scal; exact B2|auto]. rewrite ps_s. ring. Qed.
Lemma K_reste s i N : Rabs s<8 -> Rabs (PSeries (Kc i) s-sum_f_R0 (fun k => Kc i k*s^k) N)<=(Rabs s/8)^(S N)*nth i W 0.
Proof. intro S8. apply reste; auto. apply bK. Qed.
End D.
