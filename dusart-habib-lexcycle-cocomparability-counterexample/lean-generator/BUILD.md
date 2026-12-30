# How LexCycleSuperpoly.lean was produced

**AI-assisted proof (Claude)**

1. `model.py` mirrors the Lean definitions (vertices, adjacency, the five key functions).
   `check.py` checks the four key-form claims exactly for k = 3..13.
2. `cands.py` finds, for every case (claim, class of a, class of b, class of d), the witness
   vertices used in the proof; output `cands.json`.
3. `zflat.py` writes the index and rank functions and their case-split specifications
   (the `*.spec` lemmas) that go into `prelude.lean`.
4. `gen.py` writes the adjacency, the five key functions and the four claims (one lemma per
   pair of vertex classes) to `body.lean`.
5. The final file is `Gen.lean` (LexBFS⁺ definitions verbatim from CocompLexCycle.lean plus the
   certificate theorem) + `prelude.lean` + `body.lean` + `fam2.lean` + `glue.lean`.

6. `LexCycleSuperpoly.lean` = that file + `conv_section.lean` (converse of the certificate
   theorem, uniqueness, module lemma; written by hand) + `H.lean` without its `import` line
   (the graph H and the corollary; written by hand).

Compile: `lake env lean LexCycleSuperpoly.lean` in a Mathlib project.
Axioms: propext, Classical.choice, Quot.sound only.
