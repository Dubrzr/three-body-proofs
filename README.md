# Work in progress: a workshop, not a result

This branch only holds the inputs of long computations that run on GitHub's machines: flight plans for a map of the starts at rest (three equal stars), and the starting boxes of question 6. **Nothing here is claimed as proved.** What is proved is in the [main branch](https://github.com/Dubrzr/three-body-proofs), one folder per result.

* `lib/`, `carte/`: Coq files (the checker)
* `gen/`: C++ programs that look for flight plans (Coq does not trust them: it checks what they write)
* `zones/`: flight plans to be checked by Coq
* `taches/`: the list of jobs of the current run; `outils/`: the scripts that run them
