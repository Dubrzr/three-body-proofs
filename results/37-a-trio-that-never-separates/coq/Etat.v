(* Un tore presque invariant : K0, K1 (les deux moities du tour), leurs derivees U0, U1, les reperes N0, N1, l'inverse approche Q, la torsion T et son inverse approche Ti. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List. From Coquelicot Require Import Coquelicot. Require Import Serie Alg Four Four2 Deriv Div Div2 Subst Subst2 Ordre Appli. Import ListNotations. Open Scope R_scope.
Definition sig (j:nat) : R := if (j<?2)%nat then 1 else -1.
Definition dl (i j:nat) : R := if (i=?j)%nat then 1 else 0.
Lemma sig2 j : sig j*sig j = 1. Proof. unfold sig. destruct (j<?2)%nat; ring. Qed.
Record stt (L:Type) := ST { K0:nat->L*(R*R)->R; K1:nat->L*(R*R)->R; U0:nat->nat->L*(R*R)->R; U1:nat->nat->L*(R*R)->R; N0:nat->nat->L*(R*R)->R; N1:nat->nat->L*(R*R)->R; Q:nat->nat->L*(R*R)->R; T:nat->nat->L->R; Ti:nat->nat->L->R }.
Arguments K0 {L}. Arguments K1 {L}. Arguments U0 {L}. Arguments U1 {L}. Arguments N0 {L}. Arguments N1 {L}. Arguments Q {L}. Arguments T {L}. Arguments Ti {L}. Arguments ST {L}.
Definition M1 {L} (S:stt L) (i h:nat) : L*(R*R)->R := match h with 0%nat => U1 S i 0%nat | 1%nat => U1 S i 1%nat | 2%nat => N1 S i 0%nat | _ => N1 S i 1%nat end.
Section E.
Context {L:Type} {cb:(L->R)->R->Prop}. Hypothesis C : calg cb.
Variables (Ps:nat->nat->list mot)(om:L->R*R)(s:R).
Notation bd := (@bd L cb).
(* les quatre erreurs *)
Definition eK (S:stt L) (j:nat) p := PV Ps j (K0 S) p-K1 S j p.
Definition eN (S:stt L) (j c:nat) p := PD Ps j (K0 S) (fun i => N0 S i c) p-N1 S j c p-s2 (fun c' p => U1 S j c' p*T S c' c (fst p)) p.
Definition eQ (S:stt L) (i j:nat) p := dl i j-s4 (fun h p => M1 S i h p*Q S h j p) p.
Definition eT (S:stt L) (c c':nat) l := dl c c'-s2 (fun e l => T S c e l*Ti S e c' l) l.
Record good (r B a x:R) (S:stt L) : Prop := GO {
 g_K0 : forall i, (i<4)%nat -> bd r (K0 S i) a;
 g_U0 : forall i c, (i<4)%nat -> (c<2)%nat -> bd r (U0 S i c) B;
 g_U1 : forall i c, (i<4)%nat -> (c<2)%nat -> bd r (U1 S i c) B;
 g_N0 : forall i c, (i<4)%nat -> (c<2)%nat -> bd r (N0 S i c) B;
 g_N1 : forall i c, (i<4)%nat -> (c<2)%nat -> bd r (N1 S i c) B;
 g_Q : forall i j, (i<4)%nat -> (j<4)%nat -> bd r (Q S i j) B;
 g_T : forall c c', (c<2)%nat -> (c'<2)%nat -> cb (T S c c') (B*(s*s));
 g_Ti : forall c c', (c<2)%nat -> (c'<2)%nat -> cb (fun l => s*s*Ti S c c' l) B;
 g_d0 : forall i c, (i<4)%nat -> (c<2)%nat -> isd c (K0 S i) (U0 S i c);
 g_d1 : forall i c, (i<4)%nat -> (c<2)%nat -> isd c (K1 S i) (U1 S i c);
 g_p0 : forall i l x, (i<4)%nat -> K0 S i (l,neg x) = sig i*K0 S i (l,x);
 g_p1 : forall i l x, (i<4)%nat -> K1 S i (l,ref (om l) x) = sig i*K1 S i (l,x);
 g_q0 : forall i c l x, (i<4)%nat -> (c<2)%nat -> N0 S i c (l,neg x) = sig i*N0 S i c (l,x);
 g_q1 : forall i c l x, (i<4)%nat -> (c<2)%nat -> N1 S i c (l,ref (om l) x) = sig i*N1 S i c (l,x);
 g_eK : forall j, (j<4)%nat -> bd r (eK S j) (s*s*s*x);
 g_eN : forall j c, (j<4)%nat -> (c<2)%nat -> bd r (eN S j c) (s*s*x);
 g_eQ : forall i j, (i<4)%nat -> (j<4)%nat -> bd r (eQ S i j) x;
 g_eT : forall c c', (c<2)%nat -> (c'<2)%nat -> cb (eT S c c') x }.
End E.
(* petits diviseurs, dans le langage des grandeurs, pour deux fonctions a la fois *)
Section V.
Context {L:Type} {cb:(L->R)->R->Prop}. Hypothesis C : calg cb.
Variables (om:L->R*R)(Gm:R)(tau:nat)(Y s xi:R).
Hypotheses (Ht:(1<=tau)%nat)(G0:0<=Gm)(HsD:forall k l, k<>(0,0)%Z -> sin (ph k (om l)/2)<>0)(Hc:forall k, k<>(0,0)%Z -> cb (ct om k) (Gm*nf k^tau)).
Hypotheses (HY:4<=Y)(Hs:0<s<=1)(Hx:0<=xi<=1).
Notation mo := (mo Y s xi). Notation bd := (@bd L cb).
Variables (r d:R). Hypotheses (Hd:0<d<=r)(d1:d<=1)(KY:Kd Gm tau d*(s*s)<=Y).
Lemma Kd0 : 0<=Kd Gm tau d. Proof. pose proof (Kd1 Gm tau Ht G0 d ltac:(lra)). lra. Qed.
Lemma kmo k m j : Kd Gm tau d*mo k (S (S m)) j<=mo (S k) m j.
Proof. pose proof (mo0 Y s xi HY Hs Hx k m j) as M0. rewrite <- mo_S. replace (Kd Gm tau d*mo k (S (S m)) j) with ((Kd Gm tau d*(s*s))*mo k m j) by (unfold Ordre.mo; cbn [pow]; ring). now apply Rmult_le_compat_r. Qed.
Definition pairs (w:L->R*R) (e:R) (u:L*(R*R)->R) := forall l x, u (l,ref (w l) x) = e*u (l,x).
Lemma SDe2 (F:nat->L*(R*R)->R) k m j : (forall c, (c<2)%nat -> bd r (F c) (mo k (S (S m)) j)) -> exists u0 u1:nat->L*(R*R)->R, forall c, (c<2)%nat -> bd (r-d) (u0 c) (mo (S k) m j) /\ bd (r-d) (u1 c) (mo (S k) m j) /\ (forall p, u1 c p-u0 c p = F c p) /\ pairs (fun _ => (0,0)) 1 (u0 c) /\ pairs om 1 (u1 c).
Proof. intro H. assert (G: forall c, (c<2)%nat -> exists u0 u1, bd (r-d) u0 (mo (S k) m j) /\ bd (r-d) u1 (mo (S k) m j) /\ (forall p, u1 p-u0 p = F c p) /\ pairs (fun _ => (0,0)) 1 u0 /\ pairs om 1 u1).
 { intros c Hc'. destruct (SDe C om Gm tau Ht G0 HsD Hc r d (F c) _ Hd d1 (H c Hc')) as [u0 [u1 [B0 [B1 [E [P0 P1]]]]]]. exists u0,u1. split. eapply (b_le_ (cb:=cb)); [apply kmo|exact B0]. split. eapply (b_le_ (cb:=cb)); [apply kmo|exact B1]. split; auto. split. intros l x. rewrite ref0,P0. ring. intros l x. rewrite P1. ring. }
 destruct (G 0%nat ltac:(lia)) as [a0 [a1 HA]]. destruct (G 1%nat ltac:(lia)) as [b0 [b1 HB]]. exists (fun c => match c with O => a0 | _ => b0 end),(fun c => match c with O => a1 | _ => b1 end). intros [|[|c]] Hc'; auto. lia. Qed.
Lemma SDo2 (F:nat->L*(R*R)->R) k m j : (forall c, (c<2)%nat -> bd r (F c) (mo k (S (S m)) j)) -> exists (h:nat->L->R) (u0 u1:nat->L*(R*R)->R), forall c, (c<2)%nat -> cb (h c) (mo k (S (S m)) j) /\ bd (r-d) (u0 c) (mo (S k) m j) /\ bd (r-d) (u1 c) (mo (S k) m j) /\ (forall p, u1 c p-u0 c p = F c p-h c (fst p)) /\ pairs (fun _ => (0,0)) (-1) (u0 c) /\ pairs om (-1) (u1 c).
Proof. intro H. assert (G: forall c, (c<2)%nat -> exists h u0 u1, cb h (mo k (S (S m)) j) /\ bd (r-d) u0 (mo (S k) m j) /\ bd (r-d) u1 (mo (S k) m j) /\ (forall p, u1 p-u0 p = F c p-h (fst p)) /\ pairs (fun _ => (0,0)) (-1) u0 /\ pairs om (-1) u1).
 { intros c Hc'. destruct (SDo C om Gm tau Ht G0 HsD Hc r d (F c) _ Hd d1 (H c Hc')) as [h [Bh [u0 [u1 [B0 [B1 [E [P0 P1]]]]]]]]. exists h,u0,u1. split; auto. split. eapply (b_le_ (cb:=cb)); [apply kmo|exact B0]. split. eapply (b_le_ (cb:=cb)); [apply kmo|exact B1]. split; auto. split. intros l x. rewrite ref0,P0. ring. intros l x. rewrite P1. ring. }
 destruct (G 0%nat ltac:(lia)) as [h0 [a0 [a1 HA]]]. destruct (G 1%nat ltac:(lia)) as [h1 [b0 [b1 HB]]]. exists (fun c => match c with O => h0 | _ => h1 end),(fun c => match c with O => a0 | _ => b0 end),(fun c => match c with O => a1 | _ => b1 end). intros [|[|c]] Hc'; auto. lia. Qed.
End V.
