# A language with a rational commutative characteristic series whose complement's series is not rational

**AI-assisted proof (Claude)**

## The question

For a language L over {a, b}, the *commutative characteristic series* c(L) is the commutative series whose coefficient at a^i b^j is the number of words of L with i letters a and j letters b. Carpi, D'Alessandro, Ibarra and McQuillan, "Relationships between bounded languages, counter machines, finite-index grammars, ambiguity, and commutative regularity" (Theoret. Comput. Sci., 2021, doi 10.1016/j.tcs.2020.10.006; arXiv 2212.03359), Section 9, first question:

> Does there exist a language with a rational characteristic series, whose complement does not have a rational characteristic series?

A closely related problem appears in Section 7 of Carpi and D'Alessandro (IJFCS 32, 2021, doi 10.1142/S0129054121500192): rational series whose coefficients are bounded by the multinomial coefficients (their condition (13)) but which are not the characteristic series of a regular set.

## The answer

**Yes.** There is a language L over {a, b} such that c(L) is rational and c(complement of L) is not. The same c(L) is a rational series satisfying (13) that is not the commutative characteristic series of any regular language. Both statements are proved in Lean.

The series in the paper have coefficients in N ∪ {∞}. Characteristic series are finite-valued, and a finite-valued rational series over N ∪ {∞} is rational over N: lift it to a noncommutative automaton and keep only the states that lie on some path of non-zero weight from an initial state to a final state. A weight ∞ on such a path would give some word, and hence its commutative class, the coefficient ∞. So no ∞ remains. So it is enough to work over N, and the Lean file defines "rational" as the commutative image of an N-weighted finite automaton. The Lean file also proves this reduction (`CRS.cratE_iff`, over Mathlib's `ℕ∞`) and states the main theorems over `ℕ∞`; there it avoids path trimming: every `∞` entry is replaced by 0, and an induction shows that no word of finite weight used such an entry.

## Construction

Let a\_n = Re (1+2i)^n and b\_n = Im (1+2i)^n, so a\_0 = 1, a\_1 = 1, a\_{n+2} = 2a\_{n+1} − 5a\_n, and a\_n² + b\_n² = 5^n. Put h(0) = 0 and h(n) = 2a\_n² for n ≥ 1, so h(n) ≤ 2·5^n ≤ 16^n.

- **The regular set J.** Encode bit 0 as ab and bit 1 as ba. J is the set of encodings of bit strings whose length is a multiple of 4. J is accepted by a 13-state deterministic automaton. It meets the Parikh class (4n, 4n) in exactly 16^n words and meets no other class.
- **The language.** For each n choose K\_n ⊆ J ∩ class(4n, 4n) with exactly h(n) words. Let K be the union of the K\_n and L the complement of K.

So c(K) is h(n) at (4n, 4n) and 0 elsewhere. K can be chosen decidable, for example by taking the first h(n) words of J ∩ class(4n, 4n) in lexicographic order, so the example does not depend on a choice. (The Lean proof only needs some subset of the right size.) We make no claim about where L or K sits in the Chomsky hierarchy; in particular, context-freeness is not claimed.

## Why c(L) is rational

c(L) at (4n, 4n) equals #class − h(n) = #(class minus J) + (16^n − h(n)). Elsewhere it equals #class = #(class minus J). So c(L) is the sum of two commutative images:

1. The deterministic automaton for the complement of J.
2. An automaton that gives the single word (ab)^{4n} the weight f(n) = 16^n − h(n) and every other word weight 0.

Part 2 needs f to be N-rational. Writing the 9×9 nonnegative integer matrix G (below) with x = e\_0 and y = (1,1,0,1,1,3,0,2,1) gives x G^n y = f(n) for every n ≥ 0. Behind it is the identity

16^{n+1} − 2a\_{n+1}² = 4·16^n + 12(16^n − 13^n) + 5^n + u M^n v,

where M is the circulant with rows (3,4,6,0), (0,3,4,6), (6,0,3,4), (4,6,0,3), u = (0,0,1,7) and v = (3,0,2,1). The eigenvalues of M are 13, 5 and −3 ± 4i = (1 ± 2i)². Rows of G:

    0  4  1  0  1  0  0  1  7
    0 16  0  0  0  0  0  0  0
    0  0 16 36  0  0  0  0  0
    0  0  0 13  0  0  0  0  0
    0  0  0  0  5  0  0  0  0
    0  0  0  0  0  3  4  6  0
    0  0  0  0  0  0  3  4  6
    0  0  0  0  0  6  0  3  4
    0  0  0  0  0  4  6  0  3

The automaton of part 2 has states (phase in Z/8, coordinate of G). It reads a at even phases and b at odd phases, and it applies G each time the phase wraps from 7 to 0.

## Why c(complement of L) = c(K) is not rational

Suppose c(K) is the commutative image of an automaton (u, μ, v) with nonnegative integer weights. Summing over all words of length m gives u N^m v, where N = μ(a) + μ(b). By construction this is h(n) if m = 8n and 0 otherwise. So 2a\_n² = u P^n v for n ≥ 1, where P = N^8.

- **Shift bound.** For a nonnegative integer matrix P, the zero patterns of the powers P^n repeat. So there are n\_0 and p ≥ 1 with the same pattern at n\_0 and n\_0 + p. Comparing entries then gives a constant C with u P^{m+p} v ≤ C · u P^m v for all m ≥ n\_0. This uses only pigeonhole, not Perron–Frobenius.
- **Contradiction.** Write θ = arccos(1/√5), so that a\_n = √5^n cos nθ and b\_n = √5^n sin nθ.
  - Working mod 5, a\_n ≡ 2^{n−1} and b\_n ≡ 2^n for n ≥ 1. So no a\_n is 0, and no b\_n with n ≥ 1 is 0.
  - Hence θ/π is irrational: otherwise some b\_{2d} would vanish.
  - Therefore nθ mod π comes arbitrarily close to π/2 with n arbitrarily large. Negative multiples are handled because cosine is even, and small n are excluded because no cos nθ is 0.
  - For such n, a\_n² is tiny compared with 5^n, while a\_{n+p} = a\_n a\_p − b\_n b\_p has |a\_{n+p}| comparable to √5^n |b\_p|. This contradicts a\_{n+p}² ≤ C a\_n².

**Corollary.** If c(L) = c(R) for a regular R, then c(complement of R) = #class − c(L) = c(K), and the complement of R is regular. Then c(K) would be rational, which is impossible. Every characteristic series is bounded by the multinomial coefficients, so c(L) satisfies (13).

## Lean

File: `lean/RationalComplement.lean`, 1120 lines. It compiles in about 11 seconds with Lean 4.36 and Mathlib, uses only the standard axioms (propext, Classical.choice, Quot.sound), and has no sorry and no native\_decide.

- `CRS.main : ∃ L : Set (List Bool), CRat (charSeries L) ∧ ¬ CRat (charSeries Lᶜ)`
- `CRS.main_regular`: the same L also satisfies charSeries L p ≤ #(words with Parikh vector p) for every p, and charSeries R ≠ charSeries L for every language R accepted by a deterministic finite automaton.
- `CRS.card_classWords`: the class of p has (p.1 + p.2 choose p.1) words.
- `CRS.mainE`, `CRS.main_regularE`: the same statements with rationality over ℕ ∪ {∞} (`CRatE`: commutative image of an ℕ∞-weighted automaton), by `CRS.cratE_iff`: a finite-valued series is ℕ∞-rational exactly when it is ℕ-rational.

Definitions:

- `charSeries L p` is the number of words of L with Parikh vector p.
- `CRat S` means: there are a finite type ι, vectors u, v : ι → ℕ and matrices μ(a), μ(b) over ℕ with S(p) = Σ over words w with Parikh vector p of u · μ(w) · v.

Main lemmas:

- `no_shift_bound`: the density argument.
- `shift_bound`: the pigeonhole bound for nonnegative integer matrices.
- `r0_add_h`: (G^n y)\_0 + h(n) = 16^n.
- `run_iff`: the automaton for J.
- `col`: the weights of the phase automaton.
- `CRat.add`: rational series are closed under sums.

`scripts/check_matrix.py` checks the matrix identity numerically.

## Earlier claims

We searched GitHub (issues, code, READMEs and the usual collections), Z. He's index, DataCite, isitsolved, OpenAlex (title searches and the papers citing both sources) and the journal versions, and found no earlier answer. Of the citing papers, only the IJFCS 2021 paper was read; it still treats the related problem as open.

## Context

The obstruction is the classical one for N-rational sequences. By Berstel's theorem (see Berstel–Reutenauer, *Noncommutative Rational Series with Applications*; Soittola and Béal–Perrin for the converse direction), the dominant roots of an N-rational sequence are a positive real number times roots of unity. For 2a\_n², the dominant roots are 5 and (1 ± 2i)² = −3 ± 4i, all of modulus 5, but (−3 ± 4i)/5 is not a root of unity. The sequence 16^n − 2a\_n² escapes the obstruction because its only dominant root is 16. The Lean proof uses its own elementary version of the obstruction (the shift bound plus density).
