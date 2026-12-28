(* Resultat XXXV. Les memes figures que dans le resultat X, avec des tours de manege autour de chaque arret, en nombre 0, 1, 2, 0, 1, 2... : aucun arret n'est plus au centre d'une suite symetrique. *)
From Coq Require Import Reals ZArith Lra Lia List Bool Arith.
Require Import Mouvement2 Perm2 Final2 Suites2 Enum.
Require Import Suite Arc Sym Ballet Code6 Depart6 Vol6 Appli6 Norm6 Vols6 Point6 Real9 Chemin9 Atlas9 Miroir10 Boucle10 Reseau10 Tour10 Reduit10 Infini10 Figures10 Atlas10 Familles10.
Import ListNotations.
Definition ar (e:nat) : list bloc := fois e [Tm]++[Fr]++fois e [Tm].
Definition P3a := [FY]++ar 0. Definition P5b := [FZ]++ar 1. Definition P3c := [FY]++ar 2.
Definition bs3 := [FY]++ar 0++ar 1++ar 2.
Definition bs1 := P3a++P5b++P3c.
Definition bs2 := [FY]++ar 0++fois 17 [Tm]++ar 1++[FY]++ar 2++[FZ]++ar 0++[FY]++ar 1++fois 17 [Tm]++ar 2++[FY]++ar 0++ar 1++ar 2.
Definition bs (a:nat) : list bloc := match a with 1%nat => bs1 | 2%nat => bs2 | _ => bs3 end.
Definition ec (l:list bloc) : list nat := lets (1,2,3)%nat (motk lkP9 lkF9 lkY lkZ false l).
Definition W_ (a:nat) : list nat := ec (bs a).
Lemma l3 : red (W_ 3) = f_++[3%nat]++List.rev f_. Proof. vm_compute. reflexivity. Qed.
Lemma l2 : red (W_ 2) = f_++[2%nat]++List.rev f_. Proof. vm_compute. reflexivity. Qed.
Lemma l3a : red (ec P3a) = f_++[3%nat]++List.rev f_. Proof. vm_compute. reflexivity. Qed.
Lemma l5b : red (ec P5b) = f_++[3;1;3]%nat++List.rev f_. Proof. vm_compute. reflexivity. Qed.
Lemma l3c : red (ec P3c) = f_++[3%nat]++List.rev f_. Proof. vm_compute. reflexivity. Qed.
Lemma l1 : W_ 1 = ec P3a++ec P5b++ec P3c. Proof. vm_compute. reflexivity. Qed.
Lemma mots38 a : lettre a -> rl (W_ a) (f_++[a]++List.rev f_).
Proof. pose proof (red_ok (W_ 3)) as r3. rewrite l3 in r3. pose proof (red_ok (W_ 2)) as r2. rewrite l2 in r2. pose proof (red_ok (ec P3a)) as ra. rewrite l3a in ra. pose proof (red_ok (ec P5b)) as rb. rewrite l5b in rb. pose proof (red_ok (ec P3c)) as rc. rewrite l3c in rc.
 intros [->|[->| ->]]; auto. rewrite l1. eapply rl_trans. exact (rl_prod f_ _ _ _ _ ra (rl_prod f_ _ _ _ _ rb rc)). apply rl_ctx. cbn [app]. apply (rl_pas [] 3%nat [1;3;3]%nat). apply (rl_pas [1%nat] 3%nat []). constructor. Qed.
Lemma fin38 a : lettre a -> fs (1,2,3)%nat (motk lkP9 lkF9 lkY lkZ false (bs a)) = (2,1,3)%nat /\ fin_m false (bs a) = true.
Proof. intros [->|[->| ->]]; (split; [vm_compute; reflexivity|reflexivity]). Qed.
Eval vm_compute in (length (W_ 1),length (W_ 2),length (W_ 3)).
