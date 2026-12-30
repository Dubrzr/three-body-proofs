(* Resultat XLI. Des exponentielles aux fractions 1/x et 1/x^2 : sommes sur M images du cercle, M impair, et passage de s=0 a l'infini sans integrale. *)
From Coq Require Import Reals Lra Lia Psatz. From Coquelicot Require Import Coquelicot. Require Import Expo41 Ecarts41. Open Scope R_scope.
Definition qq s := exp (-(2*PI*s)).
Definition nu M s := som (fun k=>(-1)^k*exp (-(s*(2*PI*INR k)))) M.
Definition uk y k := y+2*PI*INR k.
Definition vk y k := 2*PI*(INR k+1)-y.
Definition fM M y := som (fun k=>(-1)^k*(/uk y k+/vk y k)) M.
Definition gM M y := som (fun k=>(-1)^k*(-(/(uk y k)^2)+/(vk y k)^2)) M.
Definition AA M y s := som (fun k=>(-1)^k*(-(exp (-(s*uk y k))/uk y k+exp (-(s*vk y k))/vk y k))) M.
Definition BB M y s := som (fun k=>(-1)^k*(-((s/uk y k+/(uk y k)^2)*exp (-(s*uk y k))-(s/vk y k+/(vk y k)^2)*exp (-(s*vk y k))))) M.
Lemma ukp y k : 0<y -> 0<uk y k. Proof. intro H. unfold uk. pose proof PI_RGT_0. pose proof (pos_INR k). assert (0<=2*PI*INR k) by (apply Rmult_le_pos; lra). lra. Qed.
Lemma vkp y k : y<2*PI -> 0<vk y k. Proof. intro H. unfold vk. pose proof PI_RGT_0. pose proof (pos_INR k). assert (0<=2*PI*INR k) by (apply Rmult_le_pos; lra). lra. Qed.
Lemma q_puis s k : exp (-(s*(2*PI*INR k))) = qq s^k.
Proof. induction k as [|k IH]. simpl. rewrite <-exp_0. f_equal. ring. rewrite <-tech_pow_Rmult, <-IH. unfold qq. rewrite <-exp_plus. f_equal. rewrite S_INR. ring. Qed.
Lemma nu_ferme M s : (1+qq s)*nu M s = 1-(-qq s)^M.
Proof. unfold nu. induction M as [|M IH]; simpl som. simpl. ring. rewrite Rmult_plus_distr_l, IH, q_puis. rewrite <-tech_pow_Rmult. replace (-qq s) with (-1*qq s) by ring. rewrite Rpow_mult_distr. ring. Qed.
Lemma qq_pos s : 0<qq s. Proof. apply exp_pos. Qed.
Lemma qq_1 s : 0<s -> qq s<1. Proof. intro H. unfold qq. rewrite <-exp_0. apply exp_increasing. pose proof PI_RGT_0. assert (0<2*PI*s) by (apply Rmult_lt_0_compat; lra). lra. Qed.
Lemma nu_impair i s : 0<s -> exists r, 0<=r<=qq s /\ (1+qq s)*nu (S (2*i)) s = 1+r.
Proof. intro H. exists (qq s^(S (2*i))). pose proof (qq_pos s). pose proof (qq_1 s H). split. split. apply pow_le; lra. simpl. rewrite <-(Rmult_1_r (qq s)) at 3. apply Rmult_le_compat_l. lra. rewrite <-(pow1 (i+(i+0))). apply pow_incr. lra.
 rewrite nu_ferme. rewrite <-!tech_pow_Rmult, !pow_mult. replace ((-qq s)^2) with (qq s^2) by ring. ring. Qed.
Lemma der_som (u v:nat->R->R) s n : (forall k, (k<n)%nat -> is_derive (u k) s (v k s)) -> is_derive (fun t=>som (fun k=>u k t) n) s (som (fun k=>v k s) n).
Proof. induction n as [|n IH]; intro H; simpl. apply (is_derive_const (V:=R_NormedModule)). apply (is_derive_plus (V:=R_NormedModule) (fun t=>som (fun k=>u k t) n) (u n)). apply IH. auto. apply H. lia. Qed.
Lemma der_AA M y s : 0<y<2*PI -> is_derive (AA M y) s (nu M s*(exp (-(s*y))+exp (-(s*(2*PI-y))))).
Proof. intro Hy. unfold AA. replace (nu M s*(exp (-(s*y))+exp (-(s*(2*PI-y))))) with (som (fun k=>(-1)^k*(exp (-(s*uk y k))+exp (-(s*vk y k)))) M).
 apply (der_som (fun k t=>(-1)^k*(-(exp (-(t*uk y k))/uk y k+exp (-(t*vk y k))/vk y k))) (fun k t=>(-1)^k*(exp (-(t*uk y k))+exp (-(t*vk y k))))). intros k _. pose proof (ukp y k ltac:(lra)). pose proof (vkp y k ltac:(lra)). auto_derive. auto. field. lra.
 unfold nu. rewrite Rmult_comm, <-som_scal. apply som_ext. intros k _. replace (exp (-(s*uk y k))) with (exp (-(s*y))*exp (-(s*(2*PI*INR k)))) by (rewrite <-exp_plus; f_equal; unfold uk; ring). replace (exp (-(s*vk y k))) with (exp (-(s*(2*PI-y)))*exp (-(s*(2*PI*INR k)))) by (rewrite <-exp_plus; f_equal; unfold vk; ring). ring. Qed.
Lemma der_BB M y s : 0<y<2*PI -> is_derive (BB M y) s (nu M s*(s*(exp (-(s*y))-exp (-(s*(2*PI-y)))))).
Proof. intro Hy. unfold BB. replace (nu M s*(s*(exp (-(s*y))-exp (-(s*(2*PI-y)))))) with (som (fun k=>(-1)^k*(s*exp (-(s*uk y k))-s*exp (-(s*vk y k)))) M).
 apply (der_som (fun k t=>(-1)^k*(-((t/uk y k+/(uk y k)^2)*exp (-(t*uk y k))-(t/vk y k+/(vk y k)^2)*exp (-(t*vk y k))))) (fun k t=>(-1)^k*(t*exp (-(t*uk y k))-t*exp (-(t*vk y k))))). intros k _. pose proof (ukp y k ltac:(lra)). pose proof (vkp y k ltac:(lra)). auto_derive. auto. field. lra.
 unfold nu. rewrite Rmult_comm, <-som_scal. apply som_ext. intros k _. replace (exp (-(s*uk y k))) with (exp (-(s*y))*exp (-(s*(2*PI*INR k)))) by (rewrite <-exp_plus; f_equal; unfold uk; ring). replace (exp (-(s*vk y k))) with (exp (-(s*(2*PI-y)))*exp (-(s*(2*PI*INR k)))) by (rewrite <-exp_plus; f_equal; unfold vk; ring). ring. Qed.
Lemma AA_0 M y : AA M y 0 = -fM M y.
Proof. unfold AA, fM. replace (-som (fun k=>(-1)^k*(/uk y k+/vk y k)) M) with (-1*som (fun k=>(-1)^k*(/uk y k+/vk y k)) M) by ring. rewrite <-som_scal. apply som_ext. intros k _. rewrite !Rmult_0_l, Ropp_0, exp_0. unfold Rdiv. ring. Qed.
Lemma BB_0 M y : BB M y 0 = gM M y.
Proof. unfold BB, gM. apply som_ext. intros k _. rewrite !Rmult_0_l, Ropp_0, exp_0. unfold Rdiv. ring. Qed.
(* petitesse a l'infini *)
Definition pet (g:R->R) := exists C, forall s, 1<=s -> Rabs (g s)<=C/s.
Lemma pet_plus g h : pet g -> pet h -> pet (fun s=>g s+h s).
Proof. intros [A a] [B b]. exists (A+B). intros s H. eapply Rle_trans. apply Rabs_triang. pose proof (a s H). pose proof (b s H). unfold Rdiv in *. lra. Qed.
Lemma pet_scal c g : pet g -> pet (fun s=>c*g s).
Proof. intros [A a]. exists (Rabs c*A). intros s H. rewrite Rabs_mult. unfold Rdiv. rewrite Rmult_assoc. apply Rmult_le_compat_l. apply Rabs_pos. now apply a. Qed.
Lemma pet_ext g h : (forall s, g s = h s) -> pet g -> pet h. Proof. intros E [A a]. exists A. intros s H. rewrite <-E. now apply a. Qed.
Lemma pet_som (u:nat->R->R) n : (forall k, (k<n)%nat -> pet (u k)) -> pet (fun s=>som (fun k=>u k s) n).
Proof. induction n as [|n IH]; intro H; simpl. exists 0. intros s _. rewrite Rabs_R0. unfold Rdiv. lra. apply pet_plus. apply IH. auto. apply H. lia. Qed.
Lemma exp_carre z : 0<=z -> z*z<=4*exp z.
Proof. intro H. pose proof (ex1 (z/2)). assert (E: exp z = exp (z/2)*exp (z/2)) by (rewrite <-exp_plus; f_equal; field). rewrite E. assert ((1+z/2)*(1+z/2)<=exp (z/2)*exp (z/2)) by (apply Rmult_le_compat; lra). nra. Qed.
Lemma pet_e u : 0<u -> pet (fun s=>exp (-(s*u))).
Proof. intro U. exists (/u). intros s S1. rewrite Rabs_pos_eq by (left; apply exp_pos). assert (0<s*u) by (apply Rmult_lt_0_compat; lra). pose proof (ex1 (s*u)). rewrite exp_Ropp. unfold Rdiv. rewrite <-Rinv_mult. apply Rinv_le_contravar. rewrite Rmult_comm. auto. rewrite Rmult_comm. lra. Qed.
Lemma pet_se u : 0<u -> pet (fun s=>s*exp (-(s*u))).
Proof. intro U. exists (4/u^2). intros s S1. assert (P: 0<s*u) by (apply Rmult_lt_0_compat; lra). rewrite Rabs_pos_eq by (left; apply Rmult_lt_0_compat; [lra|apply exp_pos]). pose proof (exp_carre (s*u) ltac:(lra)) as h. pose proof (exp_pos (s*u)) as ep. rewrite exp_Ropp.
 apply Rmult_le_reg_r with (exp (s*u)*(s*u^2)). apply Rmult_lt_0_compat; auto. apply Rmult_lt_0_compat. lra. apply pow_lt; auto. replace (s*/exp (s*u)*(exp (s*u)*(s*u^2))) with (s*u*(s*u)) by (field; lra). replace (4/u^2/s*(exp (s*u)*(s*u^2))) with (4*exp (s*u)) by (field; lra). auto. Qed.
Lemma pet_AA M y : 0<y<2*PI -> pet (AA M y).
Proof. intro Hy. unfold AA. apply (pet_som (fun k s=>(-1)^k*(-(exp (-(s*uk y k))/uk y k+exp (-(s*vk y k))/vk y k)))). intros k _. pose proof (ukp y k ltac:(lra)) as U. pose proof (vkp y k ltac:(lra)) as V.
 apply pet_ext with (fun s=>(-((-1)^k)/uk y k)*exp (-(s*uk y k))+(-((-1)^k)/vk y k)*exp (-(s*vk y k))). intro s. field. lra. apply pet_plus; apply pet_scal; now apply pet_e. Qed.
Lemma pet_BB M y : 0<y<2*PI -> pet (BB M y).
Proof. intro Hy. unfold BB. apply (pet_som (fun k s=>(-1)^k*(-((s/uk y k+/(uk y k)^2)*exp (-(s*uk y k))-(s/vk y k+/(vk y k)^2)*exp (-(s*vk y k)))))). intros k _. pose proof (ukp y k ltac:(lra)) as U. pose proof (vkp y k ltac:(lra)) as V.
 apply pet_ext with (fun s=>((-((-1)^k)/uk y k)*(s*exp (-(s*uk y k)))+(-((-1)^k)/(uk y k)^2)*exp (-(s*uk y k)))+(((-1)^k/vk y k)*(s*exp (-(s*vk y k)))+((-1)^k/(vk y k)^2)*exp (-(s*vk y k)))). intro s. field. lra.
 apply pet_plus; apply pet_plus; apply pet_scal; first [now apply pet_e|now apply pet_se]. Qed.
