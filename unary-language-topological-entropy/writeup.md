# Every value in [0, 1] is the topological entropy of a unary language

**AI-assisted proof (Claude)**

## Question

F. Starke, *Exploring the topological entropy of formal languages* (arXiv 1801.07321; Theoret. Comput. Sci. 849, 2021), Conjecture 3.11: for a one-letter alphabet Σ, the entropy function η maps the set of all languages over Σ onto [0, 1]. The paper proves this kind of surjectivity (onto [0, ∞]) for alphabets with at least two letters, proves η ≤ 1 for one letter (Theorem 3.9), and says of the conjecture "Unfortunately, we were not able to prove this conjecture".

Definitions (from the paper). For a language L and n ≥ 0, words u, v are Θ_n(L)-equivalent if uw ∈ L ⇔ vw ∈ L for every word w with |w| ≤ n. Then η(L) = limsup log₂(ind Θ_n(L)) / n.

## Result

**Theorem.** The conjecture is true. For every h ∈ [0, 1] there is a unary language L with η(L) = h, and the limsup is a limit.

## Proof

A unary language is the same as an infinite binary word x = x₀x₁x₂…, with x_i = 1 when the word of length i is in L. Two words of lengths i and i' are Θ_n-equivalent exactly when x has the same factor of length n+1 at positions i and i'. So ind Θ_n(L) = p_x(n+1), the number of different factors of x of length n+1.

**The word.** Let b(i) = ⌊ih⌋. As h ≤ 1, b(i+1) − b(i) is 0 or 1. Call i *free* if it is 1. Let y be a binary word that has all 2^m possible factors of length m, for every m. Put x_i = y_{b(i)} if i is free, and x_i = 0 otherwise. So the letters of y are written, in order, on the free positions, which have density h.

**Few patterns of free positions.** Fix N. For j ≤ N, b(i+j) − b(i) = b(j) + [j ∈ A_i], where A_i is the set of j ≤ N with {ih} + {jh} ≥ 1. If {ih} ≤ {i'h} then A_i ⊆ A_{i'}. So the sets A_i form a chain, A_i is determined by its size, and there are at most N+2 of them. The pattern of free positions in the window i, …, i+N−1 is determined by A_i.

**Upper bound.** The factor of x of length N at i is determined by A_i and the factor of y of length b(N)+1 at b(i). So p_x(N) ≤ (N+2)·2^{b(N)+1}.

**Lower bound (h > 0).** The window has at least b(N) free positions. So A_i and the factor of x of length N at i determine the factor of y of length b(N) at b(i). Every q ≥ 0 is b(i) for some i, so all 2^{b(N)} factors of y occur, and 2^{b(N)} ≤ (N+2)·p_x(N). For h = 0 the bound p_x(N) ≥ 1 is enough.

With N = n+1 and Nh − 1 < b(N) ≤ Nh, both bounds give log₂ ind Θ_n(L) = nh + O(log n). Dividing by n gives η(L) = h. ∎

A concrete y: for q ≥ 1 write q = 2^e + j with 0 ≤ j < 2^e and let y_q be the j-th binary digit of e.

## Lean check

`UnaryEntropy.lean` (Lean 4.36.0, Mathlib v4.36.0) proves the whole theorem. Nothing is assumed; no `sorry`; only the standard axioms.

- `theta`, `ind`, `entropy`: the paper's definitions, for any alphabet, with the entropy in the extended reals.
- `conjecture_3_11`: for every one-letter alphabet, the range of `entropy` over all languages is exactly [0, 1]. This includes the paper's Theorem 3.9.
- `entropy_lang`: the entropy of the language above is h.

`check.py` counts factors of the word by computer for six values of h and compares them with the two bounds.

## Earlier work

No earlier proof of the conjecture was found (web, arXiv, Zenodo/DataCite including deleted records, GitHub; 27 December 2026). The link to infinite words makes the statement unsurprising to specialists in symbolic dynamics, where systems with any given entropy have long been known to exist. Only the arXiv version of the paper was read.
