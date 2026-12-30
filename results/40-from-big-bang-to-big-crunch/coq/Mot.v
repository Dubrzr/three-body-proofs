(* D'une triple collision a l'autre, le long de toute suite. Trois masses egales, moment cinetique nul, energie -1. Enonce dans le vocabulaire des etats ; BigBang.v le traduit. *)
From Coq Require Import Reals ZArith Lra Lia List Bool Arith Sorted. From Coquelicot Require Import Coquelicot.
Require Import Mouvement2 Perm2 Final2 Suites2 Enum.
Require Import Suite Arc Sym Ballet Code6 Depart6 Vol6 Appli6 Norm6 Forme6 Vols6 Point6 Real9 Chemin9 Repos9 Don9 Atlas9 Miroir10 Boucle10 Reseau10 Reduit10 Figures10 Atlas10 Familles10.
Require Mots13. Require Import LetC AtlasC MotsC Queue Crunch Tout. Import ListNotations. Open Scope R_scope.
Lemma lkC_ : lkC = map kC (seq 0 nC). Proof. vm_compute. reflexivity. Qed.
Lemma long_c M u : (16*M<=length (kchemin M u))%nat.
Proof. unfold kchemin,chemin,Mots13.detour. rewrite !app_length. rewrite <- !app_assoc,Mots13.mk_tours,app_length,Mots13.puis_len,Mots13.lT_. lia. Qed.
Theorem bang_crunch : forall (u:list nat) (N:nat), (forall a, In a u -> a = 1%nat \/ a = 2%nat \/ a = 3%nat) ->
 exists Q T Ls, 0<T /\ sol 1 Q 0 T /\ (forall t, 0<t<T -> mom (Q t) = 0 /\ ene (Q t) = -1) /\ listeO Q T Ls /\ rl (map snd Ls) u /\ (N<length Ls)%nat /\ chuteG Q /\ chuteD Q T.
Proof. intros u N Hu. destruct atlas9 as [NP [NF [NB [TP [TF [TB [HP [HF [HB HR]]]]]]]]]. destruct atlasY as [NY [TY HY]]. destruct atlasZ as [NZ_ [TZ HZ]]. destruct atlasC as [NC [TC HC]]. destruct atlasA as [NA HA]. destruct atlasE as [B [TM [K [B0 [TM0 [K0 HE]]]]]].
 destruct (chemin_ok N u Hu) as [k1 _].
 set (Wl := Figures10.mot kP9 kF9 kY kZ nP nF nY nZ cP9 cF9 cY cZ NP NF NY NZ_ NB TP TF TY TZ TB false (chemin N u)). set (LCl := Figures10.LF kC nC cC NC TC).
 assert (CW: chem tm9 (cP9 0%nat) Wl (cP9 0%nat)).
 { pose proof (Figures10.mot_ok kP9 kF9 kY kZ nP nF nY nZ cP9 cF9 cY cZ NP NF NY NZ_ NB TP TF TY TZ TB tm9 HP HF HB HY HZ eq_refl eq_refl eq_refl S0 S1 SY SZ (chemin N u) false) as q. rewrite k1 in q. exact q. }
 assert (CC: chem tm9 (cP9 0%nat) LCl (cC nC)) by exact (Figures10.chem_suite tm9 kC cC NC TC nC HC).
 assert (CA: chem tm9 (rC (cC nC)) (List.rev (map rvl LCl)) (cP9 0%nat)). { pose proof (chem_rvl tm9 LCl _ _ CC) as q. rewrite S0 in q. exact q. }
 set (H := List.rev (map rvl LCl)++Wl++LCl). assert (CH: chem tm9 (rC (cC nC)) H (cC nC)) by exact (chem_app tm9 _ _ _ _ _ CA (chem_app tm9 _ _ _ _ _ CW CC)).
 assert (KH: map lk H = kchemin N u). { unfold H. rewrite !map_app,(Figures10.lk_rvl LCl). unfold LCl at 1 2,Figures10.LF. rewrite !Figures10.lk_suite. unfold Wl. rewrite Figures10.lk_mot. rewrite <- lkC_. reflexivity. }
 destruct (tout tm9 (cC nC) H NA (LienE.TE P_ VA.vA) cEn NEn TEn B TM K 11 CH HA B0 TM0 K0 HE) as [Q [T [Ls [T0 [SQ [CO [LI [ML [G D]]]]]]]]].
 exists Q,T,Ls. split; auto. split; auto. split; auto. split; auto. rewrite KH in ML. split. { rewrite ML. exact (lecture N u Hu). } split; auto.
 rewrite <- (map_length snd Ls),ML. cbn [length]. rewrite lets_len. pose proof (long_c N u). lia. Qed.
Print Assumptions bang_crunch.
