# Which automaton sizes occur for periodic sequences when the base and the period share factors

**AI-assisted proof (Claude)**

## The question

S. Kreczman, L. Prigioniero, E. Rowland and M. Stipulanti, "Magic numbers in periodic sequences" (WORDS 2023, LNCS 13899; arXiv 2304.03268), study the *k-rank* of a periodic integer sequence s: the number of distinct sequences in its k-kernel

  ker_k(s) = { (s(k^e n + j))_{n ≥ 0} : e ≥ 0, 0 ≤ j < k^e },

which is the number of states of a minimal k-DFAO-type description of s. Writing Per(ℓ) for the integer sequences of least period ℓ, their Theorem 1 gives the set {rank_k(s) : s ∈ Per(ℓ)} when gcd(k, ℓ) = 1. Their conclusion says:

> "for k-automatic and k-regular sequences with period length ℓ, we give a characterization provided that k and ℓ are coprime. For such sequences, the general case looks more intricate ... we are currently working on the generalization ... to the case where no condition on k and ℓ is specified."

We settle two further families of cases. The general case stays open.

## Results

Write ord_b(k) for the multiplicative order of k modulo b (ord_1(k) = 1).

**Theorem A (the k-part of the period divides k).** Let k ≥ 2 and ℓ = ab with 1 < a, a | k and gcd(b, k) = 1. Then {rank_k(s) : s ∈ Per(ℓ)} is exactly

  { 1 + b_1 d_1 + … + b_r d_r : 1 ≤ r ≤ a, b_i | b, d_i | ord_{b_i}(k), lcm(b_1, …, b_r) = b, and not (r = 1 and b = 1) }.

This covers every squarefree ℓ that shares a factor with k. (With a = 1 the same shape gives the authors' Theorem 1, {b d : d | ord_b(k)}.)

**Theorem B (the period is a power of k).** For k ≥ 2 and m ≥ 1, {rank_k(s) : s ∈ Per(k^m)} is the full interval [m + 2, 1 + k + k² + … + k^m].

Examples outside both theorems show that the general answer is not an interval and not of the Theorem A shape: for k = 2, ℓ = 12 the set is [5, 22] ∪ {24, 27}; for k = 6, ℓ = 4 it is {5, 6, 8, 9} (computed by brute force over all set partitions of one period).

## How it was proved

*Theorem A.* For e ≥ 1, the residue k^e mod ℓ is 0 mod a, and the kernel is s together with the sequences n ↦ s(cn + y) for c in the powers of k and y mod ℓ. Splitting s by the Chinese remainder theorem into a fibres t_x : Z_b → Z, these sequences form a union of orbits of the affine group {z ↦ cz + w : c ∈ ⟨k⟩ ≤ Z_b^*} acting on the fibres. An orbit of a function of least period b′ has size b′d with d | ord_{b′}(k) (translations act freely, so the stabiliser embeds in the cyclic group ⟨k mod b′⟩), and every such size occurs, using the orbit-index functions from the authors' own construction. The least-period condition on s becomes: no nonzero shift of x ↦ t_x, and lcm of the fibre periods equal to b. Tagging the values of different orbits apart gives every value in the set.

*Theorem B.* Upper bound: every kernel element is some s(k^e n + j) with e ≤ m. Lower bound: a position where s is not k^{m−1}-periodic gives m distinct non-constant kernel elements, plus at least two constants. All values in between come from an induction over the k "children" n ↦ s(kn + d), with fresh values in the children so that their kernels do not overlap. The single exception to the plain induction, k = 2, m = 2, rank 6, is s = (0, 1, 2, 0).

The full hand proofs are in [proof.md](proof.md).

## Lean

`lean/PeriodicRank.lean` (Lean 4.36.0 with Mathlib, one file) proves both theorems in full:

- `PerRank.theoremB (k m) (hk : 2 ≤ k) (hm : 1 ≤ m) : {d | ∃ s, LeastPeriod s (k ^ m) ∧ rankK k s = d} = Set.Icc (m + 2) (∑ e ∈ Finset.range (m + 1), k ^ e)`
- `PerRank.theoremA (k a b) (hk : 2 ≤ k) (ha : 1 < a) (hak : a ∣ k) (hb : 0 < b) (hkb : k.Coprime b) : {d | ∃ s, LeastPeriod s (a * b) ∧ rankK k s = d} = Rset k a b`, where `Rset k a b` is the set in Theorem A written with `Fin r`-indexed lists `bs`, `ds`, `orderOf (k : ZMod (bs i))` and `Finset.univ.lcm bs = b`.

Sequences are functions ℕ → ℤ, `LeastPeriod s ℓ` means ℓ > 0 is a period and no smaller positive period exists, `kerK` is the set above and `rankK` its cardinality (`Set.ncard`; finiteness is proved). Both theorems depend only on the standard axioms propext, Classical.choice and Quot.sound; no `sorry`, no `native_decide`. It is in `lean/` and compiles on its own with `lake env lean PeriodicRank.lean` inside a Mathlib v4.36.0 checkout.

## Earlier claims

- We found no earlier claim for either theorem (searched 1 January 2027).
- The three works citing the paper do not treat the question: Kreczman's PhD thesis (Liège, 2026) says it leaves the periodic-sequences paper out; the other two are Zenodo preprints on word ranks of automata and on circulant ranks.
- No follow-up by the four authors on the non-coprime case was found in their 2023–2026 arXiv and Zenodo listings or on Rowland's research page.
- Also searched: GitHub code, issue and README searches for the arXiv id, the title, the authors and "k-rank"; the public collections of AI-written results we know of (one catalogue mentions the paper only while treating Davies's reversal problem); Z. He's preprint index; DataCite.

## Rerunning the checks

In `scripts/`: compile `rb.c` (`gcc -O2 -o rb rb.c`); `./rb k ℓ` lists the k-ranks over Per(ℓ) by brute force, and `bash cmp.sh` compares it with the formulas of the theorems (`formula.py`) for k ≤ 12, ℓ ≤ 12 (about a minute; 96 cases agree).
