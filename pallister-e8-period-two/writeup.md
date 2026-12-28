# Pallister's period-2 conjecture for the affine E8 frieze

**AI-assisted proof (Claude)**

## The problem

J. Pallister, *Linear relations and integrability for cluster algebras from affine quivers*,
Glasgow Mathematical Journal (2021), arXiv [1909.10306](https://arxiv.org/abs/1909.10306).

The frieze (bipartite belt) of the affine E8 quiver is the discrete dynamical system

    a(n+1)a(n) = 1 + b(n)          b(n+1)b(n) = 1 + a(n+1)c(n+1)     c(n+1)c(n) = 1 + b(n)d(n)
    d(n+1)d(n) = 1 + c(n+1)e(n+1)  e(n+1)e(n) = 1 + d(n)f(n)         f(n+1)f(n) = 1 + e(n+1)g(n+1)h(n+1)
    g(n+1)g(n) = 1 + f(n)          h(n+1)h(n) = 1 + f(n)i(n)         i(n+1)i(n) = 1 + h(n+1)

(the paper's equations, with the paper's vertex names a, ..., i). Pallister proves that the
sequence at the extending vertex a has periodic quantities of periods 5 and 3, matching two of
the three exceptional tubes (ranks 5, 3, 2), and states, at the end of his E8 section:

> **Conjecture 4.30.** The following expression is period 2:
> K̃(n) := (a(n+30) + a(n)) / a(n+15).

He writes that he was unable to prove it. It is still marked as a conjecture in his 2020 Kent PhD thesis
(https://kar.kent.ac.uk/81841), as we read through an automated text extract of the PDF: the
period table there shows "2?" for this quantity, with the note "The question mark is Conjecture
2.39 below", and the text says only the period-5 and period-3 quantities are found for E8. We did
not check every page of the thesis by eye.

This is a mathematical statement about a discrete integrable system (a cluster map), not a
claim about nature.

## Result

**The conjecture is true.** For every n,

    (a(n+32) + a(n+2)) / a(n+17) = (a(n+30) + a(n)) / a(n+15).

It holds as an identity of rational functions in the nine initial cluster variables (the
literal cluster-algebra statement), for every real frieze with positive initial values, and
more generally for every solution of the recurrences in any field whose terms never vanish.

## The idea

Write W(n) = a(n) a(n+17) − a(n+2) a(n+15). The conjecture says exactly that W has period 15
(cross-multiply K̃(n+2) = K̃(n)). The new identity is

    W(n) = 1 + J(n) K(n) − J(n+2) J(n+3),

where

    J(n) = a(n) a(n+7) − i(n+3)      has period 5, and
    K(n) = a(n) a(n+11) − b(n+5)     has period 3.

So W is built from a period-5 and a period-3 quantity, and has period 15 = lcm(5, 3).
J(n) is Pallister's period-5 quantity (his J(n+3)). K(n) is a new closed form of his period-3
quantity: K(n) = (a(n+20) + a(n)) / a(n+10).

Both periodicities, and the identity, are derived from the recurrences through short exact
identities of the form "a(n) Y = X + Z" (rows of Pallister's kernel-vector strips), for example

    a(n) b(n+6) = a(n+12) + a(n+6) i(n+3)     a(n) c(n+6) = i(n+8) + b(n+5) i(n+3)
    a(n) g(n+6) = b(n+8) + d(n+4)             a(n) i(n+7) = a(n+14) + c(n+5)
    a(n) i(n+4) = a(n+8) + g(n+3)             a(n) g(n+4) = h(n+3) + i(n+5).

Each such row identity follows from an earlier one by Pallister's kernel lemma (if two
consecutive rows have equal 2×2 minors and the earlier row's middle entry is nonzero, the
kernel vector carries over), where each minor is a mutation relation or an earlier row
identity. The chain was found by a computer search over a library of candidate rows and then
written out as 77 Lean lemmas. Then:

* period 5: J(n+5) = J(n) from the first two rows above (Pallister states this; his proof is
  omitted in the paper);
* "tricky lemma": a(n) a(n+13) − i(n+6) = J(n) J(n+1) − 1;
* period 3: K(n+3) = K(n) from the middle rows (a short argument that is new; Pallister's
  route went through the ratio form);
* the key identity for W, then period 15, then the conjecture.

## What Lean checks

File `lean/PallisterE8.lean` (1,524 lines, Lean 4.36.0, Mathlib v4.36.0), no `sorry`; all three main
theorems depend only on the standard axioms (propext, Classical.choice, Quot.sound).

* `E8 K`: nine sequences ℤ → K in a field, satisfying the nine recurrences, never zero.
* `E8.pallister_period2`: the conjecture for every `E8 K`.
* `E8.J_period`, `E8.Kq_period`, `E8.tricky`, `E8.key`, `E8.W_period`: the steps above.
* `E8Gen.pallister_cluster`: the literal statement. The frieze is built in the field
  ℚ(x0, ..., x8) from the initial cluster (x0, ..., x8) at time 0, running the recurrences
  forwards and backwards; every frieze variable is shown to be a nonzero subtraction-free
  rational function, so the orbit is an `E8` and the conjecture holds identically.
* `E8Gen.pallister_real`: the same for every real frieze with positive initial values.

Nothing is assumed beyond the recurrences as printed in the paper.

## Numerical check

`check.py` (exact rational arithmetic, three random sets of positive integer initial values,
n = 0..23) confirms the conjecture, that K̃ is not constant, the periods of J and K, the
ratio form of K, the key identity and the period of W. Output in `check-output.txt`.

## What is not covered

* Pallister's companion conjecture for the affine E7 quiver is proved separately, in
  [pallister-e7-conjecture](../pallister-e7-conjecture/writeup.md).
* The proof is specific to E8 and its chain of identities was found by computer search; it
  does not explain the tube structure in general.

## Earlier work and search for earlier claims

Keller and Scherotzke (arXiv 1004.0613) proved constant-coefficient linear recurrences for all
affine friezes; Pallister found the periodic-coefficient relations of periods 5 and 3 for E8
and conjectured the period-2 one. No proof of the conjecture was found in: GitHub repository,
issue and pull-request searches (arXiv id, author, topic words), large collections of
AI-written results (including Z. He's catalogue of 13,730 titles), DataCite/Zenodo,
web search, Pallister's later paper (arXiv 2105.11682, types Ã and D̃ only) and recent papers on
affine friezes (arXiv 2603.21157, 2604.10365).
