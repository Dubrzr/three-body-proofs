(* Question 7 : le long d'un mouvement non aligne au depart, le produit des trois lettres n'a que des zeros simples ; lecture des alignements. *)
From Coq Require Import Reals ZArith Lra Lia Psatz List Classical. From Coquelicot Require Import Coquelicot.
Require Import Gen1 Gen2 Gen5 Prog Champ Flot Bloc1 Bloc4 Bloc7 Lien1 Lien2 Lien3 Lien4 Lien5 Lien6 Mot Trois Aire Mono Ricc Croit Nouv Pres Val7 Atteint Aux7. Require Ham. Import ListNotations. Open Scope R_scope.
Section S.
Variables (m:mouvement)(A B:R). Hypotheses (N:newton m A B)(A0:A<0)(B0:0<B)(Ar:arret m 0)(NA:~aligne m 0).
Variables (f:R->vec)(Af Bf:R). Hypothesis D : depuis (y0 m) f Af Bf.
Lemma Jj : Af<0<Bf. Proof. exact (Jf m f Af Bf D). Qed.
Lemma aligne_P u : 0<=u<Bf -> th f u<B -> (aligne m (th f u) <-> Pa (f u) = 0).
Proof. intros Hu Hb. destruct (lien_tout m A B N A0 B0 Ar NA f Af Bf D) as [ep [ps0 L]]. pose proof (th_mono m f Af Bf D 0 u ltac:(lra) ltac:(lra)) as T0. rewrite th0 in T0. pose proof (L ((th f u+B)/2) u u ltac:(lra) Hu ltac:(lra) ltac:(lra)) as Li. exact (aligne_z m f ep ps0 u (th f u) Li). Qed.
Lemma lam_p u : 0<=u<Bf -> th f u<B -> 0<lam (f u).
Proof. intros Hu Hb. pose proof (th_mono m f Af Bf D 0 u ltac:(lra) ltac:(lra)) as T0. rewrite th0 in T0. destruct (bornesN m A B N A0 B0 Ar NA ((th f u+B)/2) ltac:(lra)) as [M [M1 H]]. destruct (H f Af Bf u D Hu ltac:(lra)) as [_ L]. assert (0</M) by (apply Rinv_0_lt_compat; lra). lra. Qed.
Lemma th_strict u v : 0<=u -> u<v -> v<Bf -> th f v<B -> th f u<th f v.
Proof. intros H0 H Hv Hb. apply (monos (th f) (fun t => lam (f t))); auto. intros t Ht. apply (dth m f Af Bf D). pose proof Jj. lra. intros t Ht. apply lam_p. lra. pose proof (th_mono m f Af Bf D t v ltac:(lra) ltac:(lra)). lra. Qed.
Lemma th_inj u v : 0<=u<Bf -> 0<=v<Bf -> th f u<B -> th f v<B -> th f u = th f v -> u = v.
Proof. intros Hu Hv Bu Bv E. destruct (Rtotal_order u v) as [L|[L|L]]; auto; exfalso. pose proof (th_strict u v ltac:(lra) L ltac:(lra) Bv). lra. pose proof (th_strict v u ltac:(lra) L ltac:(lra) Bu). lra. Qed.
Lemma th_ant T t : 0<=T<Bf -> 0<=t<=th f T -> exists u, 0<=u<=T /\ th f u = t.
Proof. intros HT Ht. destruct (tvi (th f) 0 T t ltac:(lra)) as [u [Hu Eu]]. intros w Hw. apply (cth m f Af Bf D). pose proof Jj. lra. rewrite th0. lra. exists u. auto. Qed.
Theorem zero_simple u : 0<u<Bf -> th f u<B -> Pa (f u) = 0 -> dPa (f u)<>0.
Proof. intros Hu Hb Z Z'. pose proof Jj as J0. assert (Sol: solB f Af Bf) by apply D. destruct (lien_tout m A B N A0 B0 Ar NA f Af Bf D) as [ep [ps0 L]]. pose proof (th_mono m f Af Bf D 0 u ltac:(lra) ltac:(lra)) as T0. rewrite th0 in T0. set (t5 := (th f u+B)/2). assert (H5: 0<t5<B) by (unfold t5; lra).
 (* voisinage de u ou l'horloge n'a pas depasse t5 *)
 destruct (eps_cont (th f) u ((B-th f u)/4) (cth m f Af Bf D u ltac:(lra)) ltac:(lra)) as [d [d0 Hd]]. set (e := Rmin d (Rmin u (Bf-u))). assert (E: 0<e /\ e<=d /\ e<=u /\ e<=Bf-u). { unfold e. split. repeat apply Rmin_glb_lt; lra. split. apply Rmin_l. split; (eapply Rle_trans; [apply Rmin_r|]). apply Rmin_l. apply Rmin_r. }
 assert (LL: forall w, Rabs (w-u)<e -> Lie m f ep ps0 w (th f w)). { intros w Hw. pose proof Hw as Hw'. apply Rabs_def2 in Hw'. pose proof (Hd w ltac:(lra)) as Q. apply Rabs_def2 in Q. apply (L t5 w w); try lra. unfold t5. lra. }
 assert (Lu: Lie m f ep ps0 u (th f u)) by (apply LL; unfold Rminus; rewrite Rplus_opp_r,Rabs_R0; lra).
 pose proof (F6 m f Af Bf D u ltac:(lra)) as E6. pose proof (F7 m f Af Bf D u ltac:(lra)) as E7. destruct Lu as [Ep [Pu Zu]]. pose proof (Ss_pos (f u) (proj1 Pu)) as S0.
 assert (DS: is_derive (Sf f ep) u (ep*(2*Ss (f u)*sig (f u)/(2*sqrt (Ss (f u)))))). { unfold Sf. apply (dsca (fun t => sqrt (Ss (f t)))). apply (is_derive_sqrt (fun t => Ss (f t)) u). apply (dSs f Af Bf u Sol ltac:(lra) E6 E7). exact S0. }
 assert (D2: is_derive (fun w => -2*Sf f ep w*Pa (f w)) u 0). { eapply dval. apply (dmul (fun w => -2*Sf f ep w) (fun w => Pa (f w))). apply (dsca (Sf f ep)). exact DS. apply (d_Pa f Af Bf u Sol). lra. rewrite Z,Z'. ring. }
 assert (D3: is_derive (fun w => Dy (Yn m (th f w))) u 0). { eapply is_derive_ext_loc; [|exact D2]. exists (mkposreal e (proj1 E)). intros w Hw. symmetry. apply (val_D m f ep ps0 w (th f w)). apply LL. exact Hw. }
 assert (D4: is_derive (fun w => Dy (Yn m (th f w))) u (lam (f u)*D1y (Yn m (th f u)))). { apply (is_derive_comp (fun t => Dy (Yn m t)) (th f) u (D1y (Yn m (th f u))) (lam (f u))). apply dDy. apply (dYN m A B N A0 B0 Ar). lra. apply (dth m f Af Bf D). lra. }
 pose proof (is_derive_unique _ _ _ D3) as U3. pose proof (is_derive_unique _ _ _ D4) as U4. rewrite U3 in U4. pose proof (lam_p u ltac:(lra) Hb) as l0. assert (D1: D1y (Yn m (th f u)) = 0) by nra. assert (Dz: Dy (Yn m (th f u)) = 0). { rewrite (val_D m f ep ps0 u (th f u)) by (split; auto). fold (Pa (f u)). rewrite Z. ring. }
 apply NA. apply aligne_D. apply (simple (Yn m) (hN m) 0 (th f u) (th f u) 0); auto; try lra. apply Rlt_le,(hN_p m A B N A0 B0). apply (newton_Mv7 m A B N A0 B0 Ar); lra. Qed.
End S.
