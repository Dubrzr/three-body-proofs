(* Les lettres locales du chemin du manege a la triple collision. *)
From Coq Require Import List. Import ListNotations.
Definition nC : nat := 134%nat.
Definition lkC : list nat := [1;2;1;2;2;1;2;1;2;1;2;1;1;2;1;2;1;2;1;2;2;1;2;1;2;1;2;1;1;2;1;2;1;2;1;2;2;1;2;1;2;1;2;1;1;2;1;2;1;2;1;2;2;1;2;1;2;1;2;1;1;2;1;2;1;2;1;2;2;1;2;1;2;1;2;1;1;2;1;2;1;2;1;2;2;1;2;1;2;1;2;1;1;2;1;2;1;2;1;2;2;1;2;1;2;1;2;1;1;2;1;2;1;2;1;2;2;1;2;1;2;1;2;1;2;2;2;2;2;2;1;2;1;2]%nat.
Definition kC (i:nat) : nat := nth i lkC 1%nat.
