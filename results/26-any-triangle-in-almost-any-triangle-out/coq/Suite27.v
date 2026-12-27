(* Les longueurs successives le long d'une chaine de rebonds : l(k+1) = 2 c l(k) - l(k-1). Calcul reel elementaire.
   I = p^2+q^2-2cpq ne change pas le long de la suite. Pour p et I donnes, tout depend de q : c = (p^2+q^2-I)/(2pq), et le dernier terme est une fonction strictement croissante de q. *)
From Coq Require Import Reals Lra Lia Psatz. From Coquelicot Require Import Coquelicot. Require Import Outil26 Kep. Open Scope R_scope.
Fixpoint el (c p q:R) (k:nat) : R := match k with O => p | S k => el c q (2*c*q-p) k end.
Definition pos (c p q:R) (n:nat) := forall k, (k<=n)%nat -> 0<el c p q k.
Lemma el_rec c k : forall p q, el c p q (S (S k)) = 2*c*el c p q (S k)-el c p q k.
Proof. induction k as [|k IH]; intros p q. reflexivity. change (el c p q (S (S (S k)))) with (el c q (2*c*q-p) (S (S k))). rewrite IH. reflexivity. Qed.
Lemma el_I c k : forall p q, el c p q k^2+el c p q (S k)^2-2*c*el c p q k*el c p q (S k) = p^2+q^2-2*c*p*q.
Proof. induction k as [|k IH]; intros p q. reflexivity. change (el c p q (S k)) with (el c q (2*c*q-p) k). change (el c p q (S (S k))) with (el c q (2*c*q-p) (S k)). rewrite IH. ring. Qed.
Lemma pos_S c p q n : pos c p q (S n) <-> 0<p /\ pos c q (2*c*q-p) n.
Proof. split. - intro H. split. apply (H 0%nat). lia. intros k Hk. apply (H (S k)). lia. - intros [H0 H] [|k] Hk. exact H0. apply (H k). lia. Qed.
Lemma pos_m c p q n m : (m<=n)%nat -> pos c p q n -> pos c p q m. Proof. intros H P k Hk. apply P. lia. Qed.
Lemma el_ech c s k : forall p q, el c (s*p) (s*q) k = s*el c p q k. Proof. induction k as [|k IH]; intros p q; cbn [el]; auto. rewrite <- IH. f_equal. ring. Qed.
(* comparaison des rapports successifs *)
Lemma rapport n : forall c c' p q p' q', c<=c' -> 0<p -> 0<p' -> q*p'<q'*p -> pos c p q n -> pos c' p' q' n /\ forall k, (k<=n)%nat -> (el c p q k*p'<=el c' p' q' k*p /\ ((0<k)%nat -> el c p q k*p'<el c' p' q' k*p)).
Proof. induction n as [|n IH]; intros c c' p q p' q' Hc Hp Hp' Hr P.
 - split. intros k Hk. assert (k=0%nat) by lia. subst. exact Hp'. intros k Hk. assert (k=0%nat) by lia. subst. cbn [el]. split. lra. intro; lia.
 - apply pos_S in P. destruct P as [_ P]. assert (q0: 0<q) by (apply (P 0%nat); lia). assert (q0': 0<q') by (assert (0<q*p') by (now apply Rmult_lt_0_compat); apply Rmult_lt_reg_r with p; lra).
   destruct (IH c c' q (2*c*q-p) q' (2*c'*q'-p') Hc q0 q0') as [P' R']; auto. { assert (0<=(c'-c)*(q*q')) by (apply Rmult_le_pos; [lra|apply Rmult_le_pos; lra]). lra. }
   split. apply pos_S. split; auto. intros [|k] Hk. cbn [el]. split. lra. intro; lia. destruct (R' k ltac:(lia)) as [R1 _]. change (el c p q (S k)) with (el c q (2*c*q-p) k). change (el c' p' q' (S k)) with (el c' q' (2*c'*q'-p') k). set (a := el c q (2*c*q-p) k) in *. set (b := el c' q' (2*c'*q'-p') k) in *.
   assert (a0: 0<a) by (apply P; lia). assert (b0: 0<b) by (apply P'; lia). assert (S1: a*p'<b*p). { apply Rmult_lt_reg_r with q'; auto. apply Rle_lt_trans with (b*q*p'). replace (a*p'*q') with (a*q'*p') by ring. apply Rmult_le_compat_r; lra. replace (b*q*p') with (b*(q*p')) by ring. replace (b*p*q') with (b*(q'*p)) by ring. now apply Rmult_lt_compat_l. } split; [lra|auto]. Qed.
(* du cote ou la suite decroit *)
Lemma racine I c c' x x' y y' : 0<x -> x<=x' -> 0<=c' -> c'<c -> c<1 -> 0<y -> y<=c*x -> y'<=c'*x' -> x^2+y^2-2*c*x*y = I -> x'^2+y'^2-2*c'*x'*y' = I -> y<y'.
Proof. intros x0 Hx c0 Hc c1 y0 Hy Hy' E E'. apply Rnot_le_lt. intro L. assert (x0': 0<x') by lra.
 set (s := c*x-y). assert (s0: 0<=s) by (unfold s; lra). assert (Es: s^2 = I-x^2*(1-c^2)) by (rewrite <- E; unfold s; ring). set (s' := c'*x'-y'). assert (s0': 0<=s') by (unfold s'; lra). assert (Es': s'^2 = I-x'^2*(1-c'^2)) by (rewrite <- E'; unfold s'; ring).
 (* a x fixe, avec c' : la racine y1 est plus grande que y *)
 assert (X2: x^2<=x'^2) by nra. assert (C2: 0<1-c'^2) by nra. assert (D1: x^2*(c^2-c'^2)<=s^2) by nra. assert (D2: (c-c')*x<=s). { apply Rnot_lt_le. intro G. assert (0<=(c-c')*x) by (apply Rmult_le_pos; lra). assert (s^2<((c-c')*x)^2) by nra. assert (((c-c')*x)^2<=x^2*(c^2-c'^2)). { replace (((c-c')*x)^2) with (x^2*((c-c')*(c-c'))) by ring. replace (x^2*(c^2-c'^2)) with (x^2*((c-c')*(c+c'))) by ring. apply Rmult_le_compat_l. apply pow2_ge_0. apply Rmult_le_compat_l; lra. } lra. }
 assert (Y1: y<=c'*x) by (unfold s in D2; lra). assert (Y2: y'<=y) by exact L.
 (* f(t) = x'^2+t^2-2c'x't decroit pour t<=c'x' *)
 assert (A1: x'^2+y^2-2*c'*x'*y<=I). { rewrite <- E'. assert (y<=c'*x') by (apply Rle_trans with (c'*x); auto; apply Rmult_le_compat_l; auto). assert (0<=(y-y')*(2*c'*x'-y-y')) by (apply Rmult_le_pos; lra). lra. }
 assert (A2: x^2+y^2-2*c'*x*y<=x'^2+y^2-2*c'*x'*y). { assert (0<=(x'-x)*(x'+x-2*c'*y)). { apply Rmult_le_pos. lra. assert (c'*y<=c'*(c'*x)) by (apply Rmult_le_compat_l; auto). assert (c'*(c'*x)<=1*x) by (rewrite <- Rmult_assoc; apply Rmult_le_compat_r; nra). lra. } lra. }
 assert (A3: 0<2*(c-c')*(x*y)) by (repeat apply Rmult_lt_0_compat; lra). lra. Qed.
Lemma decroit n : forall I c c' p p' q q', 0<p -> p<=p' -> 0<=c' -> c'<c -> c<1 -> q<=c*p -> q'<=c'*p' -> p^2+q^2-2*c*p*q = I -> p'^2+q'^2-2*c'*p'*q' = I -> pos c p q n -> forall k, (0<k<=n)%nat -> el c p q k<el c' p' q' k.
Proof. induction n as [|n IH]; intros I c c' p p' q q' p0 Hp c0 Hc c1 Hq Hq' E E' P k Hk. lia. apply pos_S in P. destruct P as [_ P]. assert (q0: 0<q) by (apply (P 0%nat); lia).
 assert (Q: q<q') by (apply (racine I c c' p p' q q'); auto). destruct k as [|k]; [lia|]. destruct k as [|k]. exact Q. change (el c p q (S (S k))) with (el c q (2*c*q-p) (S k)). change (el c' p' q' (S (S k))) with (el c' q' (2*c'*q'-p') (S k)). apply (IH I); auto; try lra; try lia.
 - assert (c*q<=c*(c*p)) by (apply Rmult_le_compat_l; lra). assert (c*(c*p)<=1*p) by (rewrite <- Rmult_assoc; apply Rmult_le_compat_r; nra). lra.
 - assert (p0': 0<p') by lra. assert (c'*q'<=c'*(c'*p')) by (apply Rmult_le_compat_l; lra). assert (c'*(c'*p')<=1*p') by (rewrite <- Rmult_assoc; apply Rmult_le_compat_r; nra). lra. Qed.
(* c, comme fonction de q *)
Definition cq (I p q:R) := (p^2+q^2-I)/(2*p*q).
Lemma cq_I I p q : 0<p -> 0<q -> p^2+q^2-2*cq I p q*p*q = I. Proof. intros. unfold cq. field. lra. Qed.
Lemma cq_u I p q c : 0<p -> 0<q -> p^2+q^2-2*c*p*q = I -> c = cq I p q. Proof. intros Hp Hq E. unfold cq. rewrite <- E. field. lra. Qed.
Lemma cq_dif I p q q' : 0<p -> 0<q -> 0<q' -> cq I p q'-cq I p q = (q'-q)*(q*q'-(p^2-I))/(2*p*(q*q')). Proof. intros. unfold cq. field. lra. Qed.
Lemma q_aigu I p q : 0<p -> 0<q -> (cq I p q*p<=q <-> p^2-I<=q^2). Proof. intros Hp Hq. pose proof (cq_I I p q Hp Hq) as E. split; intro H. assert (0<=q*(q-cq I p q*p)) by (apply Rmult_le_pos; lra). lra. apply Rnot_lt_le. intro G. assert (0<q*(cq I p q*p-q)) by (apply Rmult_lt_0_compat; lra). lra. Qed.
Theorem croit I p q q' n : 0<p -> 0<q -> q<q' -> (1<n)%nat \/ n = 1%nat -> pos (cq I p q) p q n -> cq I p q<1 -> el (cq I p q) p q n<el (cq I p q') p q' n.
Proof. intros Hp Hq Hqq Hn P C1. assert (Hq': 0<q') by lra.
 (* deux regimes : q^2 >= p^2-I (c croit avec q), ou q^2 <= p^2-I *)
 assert (A: forall a b, 0<a -> a<b -> p^2-I<=a^2 -> pos (cq I p a) p a n -> el (cq I p a) p a n<el (cq I p b) p b n /\ pos (cq I p b) p b n).
 { intros a b Ha Hab Hr Pa. assert (Hb: 0<b) by lra. assert (Hc: cq I p a<=cq I p b). { assert (Q: 0<=cq I p b-cq I p a); [|lra]. rewrite cq_dif by auto. unfold Rdiv. apply Rmult_le_pos. apply Rmult_le_pos. lra. assert (a*a<=a*b) by (apply Rmult_le_compat_l; lra). lra. apply Rlt_le,Rinv_0_lt_compat. apply Rmult_lt_0_compat; [lra|now apply Rmult_lt_0_compat]. }
   destruct (rapport n _ _ p a p b Hc Hp Hp (Rmult_lt_compat_r p a b Hp Hab) Pa) as [Pb R]. destruct (R n (le_n n)) as [_ R2]. specialize (R2 ltac:(lia)). split; auto. now apply Rmult_lt_reg_r with p. }
 assert (B: forall a b, 0<a -> a<b -> b^2<=p^2-I -> 0<=cq I p b -> cq I p a<1 -> pos (cq I p a) p a n -> el (cq I p a) p a n<el (cq I p b) p b n).
 { intros a b Ha Hab Hr Cb Ca Pa. assert (Hb: 0<b) by lra. assert (Hc: cq I p b<cq I p a). { assert (Q: 0<cq I p a-cq I p b); [|lra]. rewrite cq_dif by auto. replace ((a-b)*(b*a-(p^2-I))) with ((b-a)*((p^2-I)-b*a)) by ring. apply Rdiv_lt_0_compat. apply Rmult_lt_0_compat. lra. assert (b*a<b*b) by (apply Rmult_lt_compat_l; auto). lra. apply Rmult_lt_0_compat; [lra|now apply Rmult_lt_0_compat]. }
   apply (decroit n I (cq I p a) (cq I p b) p p a b); auto; try lra; try lia; try now apply cq_I. pose proof (cq_I I p a Hp Ha) as E. assert (a^2<=p^2-I) by nra. apply Rnot_lt_le. intro G. assert (0<a*(a-cq I p a*p)) by (apply Rmult_lt_0_compat; lra). lra. pose proof (cq_I I p b Hp Hb) as E. apply Rnot_lt_le. intro G. assert (0<b*(b-cq I p b*p)) by (apply Rmult_lt_0_compat; lra). lra. }
 destruct Hn as [Hn| ->]; [|exact Hqq].
 (* c > 0 des qu'il y a au moins deux pas *)
 assert (Cp: forall a, 0<a -> 0<el (cq I p a) p a 2 -> 0<cq I p a). { intros a Ha H. cbn [el] in H. destruct (Rle_or_lt (cq I p a) 0); auto. assert (cq I p a*a<=0*a) by (apply Rmult_le_compat_r; lra). lra. }
 destruct (Rle_or_lt (p^2-I) (q^2)) as [G|G]. now apply A. destruct (Rle_or_lt (q'^2) (p^2-I)) as [G'|G'].
 - destruct (Rle_or_lt 0 (cq I p q')) as [G2|G2]. now apply B. exfalso. assert (cq I p q' = (p^2-I+q'^2)/(2*p*q')) by (unfold cq; field; lra). assert (0<(p^2-I+q'^2)/(2*p*q')). { apply Rdiv_lt_0_compat. assert (0<q'^2) by now apply pow_lt. nra. apply Rmult_lt_0_compat; lra. } lra.
 - set (m := sqrt (p^2-I)). assert (I0: 0<p^2-I) by (assert (0<q^2) by (now apply pow_lt); lra). assert (m0: 0<m) by now apply sqrt_lt_R0. assert (mm: m^2 = p^2-I) by (unfold m; replace (sqrt (p^2-I)^2) with (sqrt (p^2-I)*sqrt (p^2-I)) by ring; apply sqrt_sqrt; lra). assert (qm: q<m) by (apply Rnot_le_lt; intro; assert (m^2<=q^2) by (apply pow_incr; lra); lra). assert (mq: m<q') by (apply Rnot_le_lt; intro; assert (q'^2<=m^2) by (apply pow_incr; lra); lra).
   assert (Cm: 0<=cq I p m). { unfold cq. replace (p^2+m^2-I) with (2*m^2) by lra. apply Rmult_le_pos. assert (0<m^2) by now apply pow_lt. lra. apply Rlt_le,Rinv_0_lt_compat. apply Rmult_lt_0_compat; lra. }
   assert (E1: el (cq I p q) p q n<el (cq I p m) p m n) by (apply B; auto; lra).
   (* au milieu, la suite est encore positive *)
   assert (Pm: pos (cq I p m) p m n). { intros k Hk. destruct k as [|k]. exact Hp. destruct (Nat.eq_dec k 0) as [->|N]. exact m0. apply Rlt_trans with (el (cq I p q) p q (S k)). apply P. auto. apply (decroit n I (cq I p q) (cq I p m) p p q m); auto; try lra; try lia; try now apply cq_I.
     - assert (0<cq I p q-cq I p m); [|lra]. rewrite cq_dif by auto. replace ((q-m)*(m*q-(p^2-I))) with ((m-q)*((p^2-I)-m*q)) by ring. apply Rdiv_lt_0_compat. apply Rmult_lt_0_compat. lra. assert (m*q<m*m) by (apply Rmult_lt_compat_l; auto). lra. apply Rmult_lt_0_compat; [lra|now apply Rmult_lt_0_compat].
     - pose proof (cq_I I p q Hp Hq) as E. apply Rnot_lt_le. intro G3. assert (0<q*(q-cq I p q*p)) by (apply Rmult_lt_0_compat; lra). lra.
     - pose proof (cq_I I p m Hp m0) as E. apply Rnot_lt_le. intro G3. assert (0<m*(m-cq I p m*p)) by (apply Rmult_lt_0_compat; lra). lra. }
   assert (E2: el (cq I p m) p m n<el (cq I p q') p q' n) by (apply A; auto; lra). lra. Qed.
