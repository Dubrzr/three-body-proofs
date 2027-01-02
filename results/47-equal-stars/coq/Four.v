(* Four stars : the search, done by Coq. *)
From Coq Require Import ZArith Arith.
Require Import Lp Heur Low Prog Sums Sound Sym.
Theorem four : target 4.
Proof. apply (search_target 4 200); [repeat constructor|]. vm_cast_no_check (eq_refl true). Qed.
