(* Dans une classe de relevements avec spineur, parmi les chaines a n pas, il y en a une qui coute le moins cher. *)
From Coq Require Import Reals Lra Lia Psatz Classical. From Coquelicot Require Import Coquelicot. Require Import Outil26 Gen5 Mini30 Base30 Chaine30 Exis30 Euler30 Etat30 Spin31. Open Scope R_scope.
Definition chS (n:nat) (Z:nat->nat->R) := (forall j, (j<=n)%nat -> spr (Z j)) /\ forall j, (j<n)%nat -> 0<=xi (Z j) (Z (S j)).
Definition admS n X Y tau Z := adm n X Y tau Z /\ chS n Z /\ exw (Z 0%nat) X /\ exw (Z n) Y.
Definition uW (V:nat->R) (j:nat) : vec := fun i => match i with 21%nat => V (S (14*j+10)) | 22%nat => V (S (14*j+11)) | 23%nat => V (S (14*j+12)) | 24%nat => V (S (14*j+13)) | _ => V (S (14*j+i)) end.
Lemma uW_10 V j i : (i<10)%nat -> uW V j i = V (S (14*j+i)). Proof. intro H. unfold uW. do 10 (destruct i as [|i]; [reflexivity|]). lia. Qed.
Lemma exS_xi x x' y y' : exS x x' -> exS y y' -> xi x y = xi x' y'. Proof. intros [_ A] [_ B]. now apply xi_ext. Qed.
Lemma chS_ext n Z Z' : (forall j, (j<=n)%nat -> exS (Z j) (Z' j)) -> chS n Z -> chS n Z'.
Proof. intros E [A B]. split. intros j Hj. apply (spr_ext (Z j)); auto. intros j Hj. rewrite <- (exS_xi _ _ _ _ (E j ltac:(lia)) (E (S j) ltac:(lia))). now apply B. Qed.
Section C.
Variables m1 m2 m3 : R. Hypotheses (M1 : 0<m1) (M2 : 0<m2) (M3 : 0<m3).
Notation Kq := (Kq m1 m2 m3). Notation W := (W m1 m2 m3). Notation Cst := (Cst m1 m2 m3). Notation mu := (mu m1 m2 m3). Notation Ms := (Ms m1 m2 m3).
Variables dl h : R. Variable n : nat. Variables X Y : nat->R. Hypotheses (Hdl : 0<dl) (Hh : 0<h) (Hn : (1<=n)%nat) (XY : 0<Kq (dfr X Y)) (RY : rel Y).
Definition BS M := M/h+3+7*amx m1 m2 m3 h X M.
Lemma amx0 M : 0<=amx m1 m2 m3 h X M. Proof. unfold amx. pose proof (Rmax_r (Rmax (ns 0 X) (Rmax (ns 1 X) (ns 2 X))) 0). pose proof (sqrt_pos (2*Ms/Rmin (mu 0) (Rmin (mu 1) (mu 2))*(M*M/h))). lra. Qed.
Lemma bzS M tau Z : 0<M -> admS n X Y tau Z -> Cst dl h tau n Z<=M -> tau<=BS M /\ (forall j i, (j<=n)%nat -> (i<10)%nat -> Rabs (Z j i)<=BS M) /\ forall j, (j<=n)%nat -> Rabs (wa (Z j))<=BS M /\ Rabs (wb (Z j))<=BS M /\ Rabs (wc (Z j))<=BS M /\ Rabs (wd (Z j))<=BS M.
Proof. intros M0 [HA [[H1 _] _]] HM. destruct (bz m1 m2 m3 M1 M2 M3 dl h n X Y Hdl Hh Hn XY M M0 tau Z HA HM) as [B1 B2]. pose proof (amx0 M) as A0. assert (Mh: 0<M/h) by now apply Rdiv_lt_0_compat. assert (L: BB m1 m2 m3 h X M<=BS M) by (unfold BB,BS; lra). split. lra. split. intros j i Hj Hi. eapply Rle_trans; [now apply B2|exact L].
 intros j Hj. pose proof (proj1 (proj1 (proj2 HA)) j Hj) as Rz. destruct (xi_n (Z j) (conj Rz (H1 j Hj))) as [n0 n2]. pose proof (bx m1 m2 m3 M1 M2 M3 dl h n X Y Hdl Hh M tau Z HA HM j) as Bx_. pose proof (Bx_ 0%nat Hj ltac:(lia)) as b0. pose proof (Bx_ 1%nat Hj ltac:(lia)) as b1. pose proof (Bx_ 2%nat Hj ltac:(lia)) as b2.
 set (a := amx m1 m2 m3 h X M) in *. set (x := xi (Z j) (Z j)) in *. assert (X1: x<=1+6*a) by nra. assert (P: forall u v, u^2+v = x -> 0<=v -> Rabs u<=BS M). { intros u v E V0. assert (u^2<=x) by lra. unfold BS. fold a. apply Rabs_le. split; nra. }
 assert (E: x = wa (Z j)^2+wb (Z j)^2+wc (Z j)^2+wd (Z j)^2) by (unfold x,xi; ring). pose proof (pow2_ge_0 (wa (Z j))). pose proof (pow2_ge_0 (wb (Z j))). pose proof (pow2_ge_0 (wc (Z j))). pose proof (pow2_ge_0 (wd (Z j))).
 split; [|split; [|split]]. apply (P _ (wb (Z j)^2+wc (Z j)^2+wd (Z j)^2)); lra. apply (P _ (wa (Z j)^2+wc (Z j)^2+wd (Z j)^2)); lra. apply (P _ (wa (Z j)^2+wb (Z j)^2+wd (Z j)^2)); lra. apply (P _ (wa (Z j)^2+wb (Z j)^2+wc (Z j)^2)); lra. Qed.
Theorem chaine_minS tau0 Z0 : admS n X Y tau0 Z0 -> exists tau Z, admS n X Y tau Z /\ forall tau' Z', admS n X Y tau' Z' -> Cst dl h tau n Z<=Cst dl h tau' n Z'.
Proof. intro H0. set (M := Cst dl h tau0 n Z0+1). pose proof (Cst0 m1 m2 m3 M1 M2 M3 dl h n X Y Hdl Hh Hn _ _ (proj1 H0)) as C0. assert (M0: 0<M) by (unfold M; lra). set (m := S (14*(n+1))). set (cst := fun V => Cst dl h (V 0%nat) n (uW V)). set (C := fun V => admS n X Y (V 0%nat) (uW V) /\ cst V<=M).
 assert (Enc: forall tau Z, admS n X Y tau Z -> Cst dl h tau n Z<=M -> exists V, C V /\ cst V = Cst dl h tau n Z).
 { intros tau Z [[t0 [Hc [E0 E1]]] [Hs [W0_ W1_]]] HM. set (V := fun k => match k with O => tau | S k => let j := (k/14)%nat in let i := (k mod 14)%nat in if Nat.ltb i 10 then Z j i else Z j (i+11)%nat end).
   assert (Ev: forall j i, (i<14)%nat -> V (S (14*j+i)) = if Nat.ltb i 10 then Z j i else Z j (i+11)%nat). { intros j i Hi. unfold V. assert ((14*j+i)/14 = j)%nat as ->. { symmetry. apply (Nat.div_unique _ 14 j i); lia. } assert ((14*j+i) mod 14 = i)%nat as ->. { symmetry. apply (Nat.mod_unique _ 14 j i); lia. } reflexivity. }
   assert (E: forall j, exS (Z j) (uW V j)). { intro j. split. intros i Hi. rewrite uW_10 by auto. rewrite Ev by lia. now rewrite (proj2 (Nat.ltb_lt i 10) Hi). unfold exw,wa,wb,wc,wd,uW. rewrite !Ev by lia. repeat split; reflexivity. }
   assert (Q: cst V = Cst dl h tau n Z). { unfold cst. change (V 0%nat) with tau. symmetry. apply Cst_ext. intros; apply E. } exists V. split; auto. split; [|rewrite Q; auto]. split; [split; [exact t0|split; [|split]]|split; [|split]].
   - apply (chn_ext n Z); auto. intros; apply E. - intros i Hi. rewrite <- (proj1 (E 0%nat) i Hi). auto. - intros i Hi. rewrite <- (proj1 (E n) i Hi). auto.
   - apply (chS_ext n Z); auto. - destruct (proj2 (E 0%nat)) as [a [b [c d]]]. destruct W0_ as [aa [bb [cc dd]]]. repeat split; congruence. - destruct (proj2 (E n)) as [a [b [c d]]]. destruct W1_ as [aa [bb [cc dd]]]. repeat split; congruence. }
 destruct (mini m (BS M) C cst) as [V [CV Hmin]].
 - destruct (Enc tau0 Z0 H0 ltac:(unfold M; lra)) as [V [CV _]]. now exists V.
 - intros V [A B] k Hk. destruct (bzS M (V 0%nat) (uW V) M0 A B) as [b1 [b2 b3]]. destruct k as [|k]. rewrite Rabs_right; auto. destruct A as [[A _] _]. lra. unfold m in Hk. pose proof (Nat.div_mod_eq k 14) as D. pose proof (Nat.mod_upper_bound k 14 ltac:(lia)) as U. set (j := (k/14)%nat) in *. set (i := (k mod 14)%nat) in *. assert (Hj: (j<=n)%nat) by lia.
   destruct (Nat.lt_ge_cases i 10) as [L|L]. specialize (b2 j i Hj L). rewrite uW_10 in b2 by auto. rewrite D. exact b2. destruct (b3 j Hj) as [c1 [c2 [c3 c4]]]. unfold wa,wb,wc,wd,uW in c1,c2,c3,c4. rewrite D. assert (I: i = 10%nat \/ i = 11%nat \/ i = 12%nat \/ i = 13%nat) by lia. destruct I as [-> | [-> | [-> | ->]]]; assumption.
 - intros V [A _]. apply (Cst0 m1 m2 m3 M1 M2 M3 dl h n X Y Hdl Hh Hn _ _ (proj1 A)).
 - intros t At. assert (Co: forall j i, (j<=n)%nat -> (i<10)%nat -> cv m (fun V => uW V j i) t) by (intros j i Hj Hi; apply (cv_ext m (fun V => V (S (14*j+i)))); [intro V; now rewrite uW_10|apply cv_co; unfold m; lia]). assert (Co4: forall j, (j<=n)%nat -> forall i, (i<4)%nat -> cv m (fun V => uW V j i) t) by (intros; apply Co; lia).
   assert (Cw: forall j, (j<=n)%nat -> cv m (fun V => wa (uW V j)) t /\ cv m (fun V => wb (uW V j)) t /\ cv m (fun V => wc (uW V j)) t /\ cv m (fun V => wd (uW V j)) t) by (intros j Hj; unfold wa,wb,wc,wd,uW; repeat split; apply cv_co; unfold m; lia).
   assert (T0: t0_ m1 m2 m3 n X Y M<=t 0%nat). { apply (cv_ge m (fun V => V 0%nat) t _ C); auto. apply cv_co. unfold m. lia. intros V [A B]. now apply (bt m1 m2 m3 M1 M2 M3 dl h n X Y Hdl Hh Hn M M0 _ (uW V) (proj1 A)). } pose proof (t00 m1 m2 m3 n X Y Hn XY M M0) as t00.
   assert (Nd: forall j e, (j<=n)%nat -> (e<3)%nat -> dm_ m1 m2 m3 n X Y M<=ns e (uW t j)). { intros j e Hj He. apply (cv_ge m (fun V => ns e (uW V j)) t _ C); auto. apply (cv_ns m (fun V => uW V j)); auto. intros V [A B]. now apply (bd m1 m2 m3 M1 M2 M3 dl h n X Y Hdl Hh Hn XY M M0 (V 0%nat) (uW V) (proj1 A)). } pose proof (dm0 m1 m2 m3 M1 M2 M3 n X Y Hn XY RY M M0) as dm0.
   assert (Cc: cv m cst t). { unfold cst,Chaine30.Cst. apply (cv_som m n (fun j V => Kq (dfr (uW V j) (uW V (S j)))/V 0%nat+V 0%nat*(W dl (uW V j)+h))). intros j Hj. apply cv_add; apply cv_mul.
     - apply (cv_Kq m (fun V => dfr (uW V j) (uW V (S j)))). intros i Hi. unfold dfr. apply (cv_ext m (fun V => uW V (S j) i+-1*uW V j i)). intro; ring. apply cv_add. apply Co4; auto. apply cv_scal. apply Co4; auto. lia.
     - apply (cv_inv m (fun V => V 0%nat)). lra. apply cv_co. unfold m. lia.
     - apply cv_co. unfold m. lia.
     - apply cv_add; [|apply cv_c]. apply (cv_W m (fun V => uW V j)). apply Co4. lia. intros e He. pose proof (Nd j e ltac:(lia) He). lra. }
   exists t. split; [|intros e e0; destruct (Cc e e0) as [r [r0 Hr]]; exists r; split; auto]. split.
   + split; [split; [lra|split; [split|split]]|split; [split|split]].
     * intros j Hj e He. assert (L1: cv m (fun V => l1 e (uW V j)) t) by (unfold l1; apply Co; lia). assert (L2: cv m (fun V => l2 e (uW V j)) t) by (unfold l2; apply Co; lia). assert (S1_: cv m (fun V => s1 e (uW V j)) t) by (apply (cv_s1 m (fun V => uW V j)); auto). assert (S2_: cv m (fun V => s2 e (uW V j)) t) by (apply (cv_s2 m (fun V => uW V j)); auto).
       assert (R_: forall V, C V -> rel (uW V j)) by (intros V [[[_ [[A _] _]] _] _]; now apply A). split; [|split].
       -- assert (Q: l1 e (uW t j)*l1 e (uW t j)+-1*(l2 e (uW t j)*l2 e (uW t j))+-1*s1 e (uW t j) = 0); [|lra]. apply (cv_eq m (fun V => l1 e (uW V j)*l1 e (uW V j)+-1*(l2 e (uW V j)*l2 e (uW V j))+-1*s1 e (uW V j)) t 0 C); auto. apply cv_add. apply cv_add. now apply cv_car. apply cv_scal. now apply cv_car. now apply cv_scal. intros V CV. destruct (R_ V CV e He) as [r1 _]. rewrite <- r1. ring.
       -- assert (Q: 2*(l1 e (uW t j)*l2 e (uW t j))+-1*s2 e (uW t j) = 0); [|lra]. apply (cv_eq m (fun V => 2*(l1 e (uW V j)*l2 e (uW V j))+-1*s2 e (uW V j)) t 0 C); auto. apply cv_add. apply cv_scal. now apply cv_mul. now apply cv_scal. intros V CV. destruct (R_ V CV e He) as [_ [r1 _]]. rewrite <- r1. ring.
       -- pose proof (Nd j e Hj He). lra.
     * intros j e Hj He. apply (cv_ge m (fun V => l1 e (uW V j)*l1 e (uW V (S j))+l2 e (uW V j)*l2 e (uW V (S j))) t 0 C); auto. apply cv_add; apply cv_mul; unfold l1,l2; apply Co; lia. intros V [[[_ [[_ B] _]] _] _]. now apply B.
     * intros i Hi. apply (cv_eq m (fun V => uW V 0 i) t _ C); auto. apply Co; auto. lia. intros V [[[_ [_ [A _]]] _] _]. now apply A.
     * intros i Hi. apply (cv_eq m (fun V => uW V n i) t _ C); auto. intros V [[[_ [_ [_ A]]] _] _]. now apply A.
     * intros j Hj. destruct (Cw j Hj) as [w1 [w2 [w3 w4]]]. assert (Sp: forall V, C V -> spr (uW V j)) by (intros V [[_ [[A _] _]] _]; now apply A). assert (Cl: forall e, (e<3)%nat -> cv m (fun V => l1 e (uW V j)) t /\ cv m (fun V => l2 e (uW V j)) t) by (intros e He; unfold l1,l2; split; apply Co; lia).
       destruct (Cl 0%nat ltac:(lia)) as [a1 a2]. destruct (Cl 1%nat ltac:(lia)) as [b1 b2]. destruct (Cl 2%nat ltac:(lia)) as [c1 c2].
       assert (Eq: forall (F G:(nat->R)->R), cv m F t -> cv m G t -> (forall V, C V -> F V = G V) -> F t = G t). { intros F G HF HG H. assert (Z: F t+-1*G t = 0); [|lra]. apply (cv_eq m (fun V => F V+-1*G V) t 0 C); auto. apply cv_add; auto. now apply cv_scal. intros V CV. rewrite (H V CV). ring. }
       assert (Q2: forall F G, cv m F t -> cv m G t -> cv m (fun V => F V^2-G V^2) t) by (intros F G HF HG; apply (cv_ext m (fun V => F V*F V+-1*(G V*G V))); [intro; ring|apply cv_add; [now apply cv_car|apply cv_scal; now apply cv_car]]).
       repeat split.
       -- apply (Eq (fun V => 2*l1 0 (uW V j)) (fun V => wa (uW V j)^2-wb (uW V j)^2+wc (uW V j)^2-wd (uW V j)^2)). now apply cv_scal. apply (cv_ext m (fun V => (wa (uW V j)^2-wb (uW V j)^2)+(wc (uW V j)^2-wd (uW V j)^2))). intro; ring. apply cv_add; now apply Q2. intros V CV. apply (Sp V CV).
       -- apply (Eq (fun V => l2 0 (uW V j)) (fun V => wa (uW V j)*wb (uW V j)+wc (uW V j)*wd (uW V j))); auto. apply cv_add; now apply cv_mul. intros V CV. apply (Sp V CV).
       -- apply (Eq (fun V => 2*l1 1 (uW V j)) (fun V => wa (uW V j)^2-wb (uW V j)^2-wc (uW V j)^2+wd (uW V j)^2)). now apply cv_scal. apply (cv_ext m (fun V => (wa (uW V j)^2-wb (uW V j)^2)+(wd (uW V j)^2-wc (uW V j)^2))). intro; ring. apply cv_add; now apply Q2. intros V CV. apply (Sp V CV).
       -- apply (Eq (fun V => l2 1 (uW V j)) (fun V => wa (uW V j)*wb (uW V j)-wc (uW V j)*wd (uW V j))); auto. apply (cv_ext m (fun V => wa (uW V j)*wb (uW V j)+-1*(wc (uW V j)*wd (uW V j)))). intro; ring. apply cv_add. now apply cv_mul. apply cv_scal; now apply cv_mul. intros V CV. apply (Sp V CV).
       -- apply (Eq (fun V => l1 2 (uW V j)) (fun V => wa (uW V j)*wc (uW V j)-wb (uW V j)*wd (uW V j))); auto. apply (cv_ext m (fun V => wa (uW V j)*wc (uW V j)+-1*(wb (uW V j)*wd (uW V j)))). intro; ring. apply cv_add. now apply cv_mul. apply cv_scal; now apply cv_mul. intros V CV. apply (Sp V CV).
       -- apply (Eq (fun V => l2 2 (uW V j)) (fun V => wa (uW V j)*wd (uW V j)+wb (uW V j)*wc (uW V j))); auto. apply cv_add; now apply cv_mul. intros V CV. apply (Sp V CV).
     * intros j Hj. destruct (Cw j ltac:(lia)) as [w1 [w2 [w3 w4]]]. destruct (Cw (S j) Hj) as [v1 [v2 [v3 v4]]]. apply (cv_ge m (fun V => xi (uW V j) (uW V (S j))) t 0 C); auto. unfold xi. apply cv_add; [apply cv_add; [apply cv_add|]|]; now apply cv_mul. intros V [[_ [[_ B] _]] _]. now apply B.
     * destruct (Cw 0%nat ltac:(lia)) as [w1 [w2 [w3 w4]]]. repeat split; [apply (cv_eq m (fun V => wa (uW V 0)) t _ C)|apply (cv_eq m (fun V => wb (uW V 0)) t _ C)|apply (cv_eq m (fun V => wc (uW V 0)) t _ C)|apply (cv_eq m (fun V => wd (uW V 0)) t _ C)]; auto; intros V [[_ [_ [A _]]] _]; apply A.
     * destruct (Cw n ltac:(lia)) as [w1 [w2 [w3 w4]]]. repeat split; [apply (cv_eq m (fun V => wa (uW V n)) t _ C)|apply (cv_eq m (fun V => wb (uW V n)) t _ C)|apply (cv_eq m (fun V => wc (uW V n)) t _ C)|apply (cv_eq m (fun V => wd (uW V n)) t _ C)]; auto; intros V [[_ [_ [_ A]]] _]; apply A.
   + apply (cv_le m cst t M C); auto. intros V [_ B]. exact B.
 - exists (V 0%nat),(uW V). split. apply CV. intros tau' Z' H'. change (cst V<=Cst dl h tau' n Z'). destruct (Rle_dec (Cst dl h tau' n Z') M) as [L|L]. destruct (Enc tau' Z' H' L) as [V' [CV' <-]]. now apply Hmin. destruct CV as [_ CV]. lra. Qed.
End C.
