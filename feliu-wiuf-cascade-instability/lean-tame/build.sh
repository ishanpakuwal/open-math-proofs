#!/bin/bash
# Lean 4.36.0, Mathlib tag v4.36.0. Run from the root of a Mathlib checkout, with the files of this folder copied into a folder named Cs2/.
mkdir -p .lake/build/lib/lean/Cs2
for f in Lyap Data Main Chet NLdata; do
  lake env lean -o .lake/build/lib/lean/Cs2/$f.olean -i .lake/build/lib/lean/Cs2/$f.ilean Cs2/$f.lean || exit 1
done
lake env lean Cs2/NL.lean
lake env lean Cs2/LinSol.lean
