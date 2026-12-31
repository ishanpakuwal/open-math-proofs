#!/bin/bash
# Lean 4.36.0, Mathlib tag v4.36.0. Run from the root of a Mathlib checkout, with the files of this folder copied into a folder named Cs/.
mkdir -p .lake/build/lib/lean/Cs
for f in Lyap Data Main Chet NLdata; do
  lake env lean -o .lake/build/lib/lean/Cs/$f.olean -i .lake/build/lib/lean/Cs/$f.ilean Cs/$f.lean || exit 1
done
lake env lean Cs/NL.lean
