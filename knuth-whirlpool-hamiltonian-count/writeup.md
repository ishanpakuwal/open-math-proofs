# Counting Hamiltonian whirlpool permutations (Knuth's problem (a))

**AI-assisted proof (Claude)**

## The question

D. E. Knuth, *Whirlpool permutations* (5 May 2020, revised 6 December 2024), [cs.stanford.edu/\~knuth/papers/whirlpool.pdf](https://cs.stanford.edu/~knuth/papers/whirlpool.pdf).

An m×n *whirlpool permutation* fills an m×n array with 1, …, mn so that every 2×2 block of adjacent cells is a *vortex*: read around the block, clockwise or counterclockwise and starting at the right corner, its entries increase. The plain counts are OEIS A334516 to A334519.

Knuth lists, under "Among the problems I thought of but cannot solve are:",

> (a) Enumerate m × n whirlpool permutations for which every pair of consecutive elements is horizontally or vertically adjacent.

He notes these form a subset of the m×n Hamiltonian rook paths. Call them *Hamiltonian whirlpools*, and write H(m,n) for their number. Then H(m,n) = H(n,m) by transposition.

## What this note proves

**Theorem 1 (every fixed height).** For every fixed m, the generating function Σₙ H(m,n) zⁿ is rational. It equals uᵀ(I − zT)⁻¹v for an explicit 0–1 transfer matrix T. The rows and columns of T are indexed by at most m!·3^{m+1} "column profiles".

**Theorem 2 (explicit cases).** These are obtained from Theorem 1 by exact computation.
- H(1,1) = 1, and H(1,n) = 2 for n ≥ 2.
- H(2,n) = 2n² − 2n + 4 for n ≥ 2, with H(2,1) = 2. This is also the number of all directed Hamiltonian paths in the 2×n ladder (OEIS A137882, A271649). So every Hamiltonian path of a 2×n grid, in either direction, is a whirlpool.
- For n ≥ 3, H(3,n) = (49/8)·2ⁿ + 2^{n/2}(3n − 15)/2 when n is even, and H(3,n) = (49/8)·2ⁿ − 2^{(n−1)/2}(7n + 29)/4 when n is odd. The generating function is

  Σ H(3,n) zⁿ = 2z(1 + 6z − 8z² − 2z³ − 6z⁴ + 6z⁵ − 2z⁶) / ((1 − 2z)(1 − 2z²)²).

  The first values are 2, 16, 24, 92, 132, 404, 628, 1640, 2768, 6512, 11696, 25760, …
- For 4×n:

  Σ H(4,n) zⁿ = 2z(1 + 9z − 23z² − 13z³ + 29z⁴ + 14z⁵ − 26z⁶ + 12z⁷ + 3z⁸ − 21z⁹ + 5z¹⁰ + 9z¹¹ − 7z¹² + 2z¹³) / ((1 − 2z − 2z² + 2z³ − z⁴)² (1 − z − 3z² − z³ + z⁴)).

  The first values are 2, 28, 92, 360, 1148, 3732, 11404, 34544, 101972, 297576, 856272, 2440440, …

  Both quartic factors are irreducible over ℚ. The smallest root in absolute value is ρ ≈ 0.3939155, a root of the squared factor. So H(4,n) ∼ c·n·ρ⁻ⁿ, with ρ⁻¹ ≈ 2.53862.

None of the 3×n or 4×n sequences is in the OEIS.

**How this answers (a).** Knuth asks to enumerate H(m,n) in general. Theorems 1 and 2 answer the question completely for every fixed number of rows, and in closed form for up to four rows, the third and fourth being new. They give no single formula in both m and n. The method decides the m×n count for any fixed m by a finite computation. Our programs reach m = 4; m = 5 needs a C version of the same transfer matrix.

## Proof of Theorem 1

A Hamiltonian whirlpool is the same thing as a directed Hamiltonian path p₁, …, p_{mn} in the m×n grid graph such that the labelling pₜ ↦ t is a whirlpool. "Time" below means this label.

**Column profiles.** Fix a column j and list its m cells in time order, c₁, …, c_m. This list is σⱼ. The time-gaps are: before c₁, between cᵢ and cᵢ₊₁, and after c_m.

The path moves at most one column per step, so it cannot go from a column left of j to a column right of j without visiting column j. Hence each gap is spent entirely to the left of column j (type L), entirely to the right (type R), or is empty (type E). The profile of column j is (σⱼ, gⱼ) with gⱼ ∈ {E, L, R}^{m+1}. An internal E-gap means cᵢ and cᵢ₊₁ are consecutive in time, so they are vertically adjacent.

**Compatibility of neighbouring profiles.** Split column j's sequence at its R-gaps into blocks A₁, A₂, … (the "column-j world" pieces). Split column j+1's sequence at its L-gaps into blocks D₁, D₂, …

Along the path, every visit to column j+1 or beyond that starts from column j or earlier must pass directly from a column-j cell to the column-(j+1) cell in the same row, and conversely. So in time the A-blocks and D-blocks alternate. The first is an A-block unless column j's first gap is R, and column j+1's first gap is L exactly when an A-block comes first. The same holds at the end.

Two profiles are *compatible* when:
- the block counts and end types fit this alternation;
- each junction (last cell of a block, first cell of the next) is a horizontal step in one row;
- the resulting merged time order of the 2m cells makes every 2×2 block between columns j and j+1 a vortex.

All three are finite checks on the two profiles (`compatible` in [scripts/tm.py](scripts/tm.py)).

**Encoding.** Map a Hamiltonian whirlpool to its word of profiles (σ₁,g₁) … (σₙ,gₙ). By the above, the word satisfies:
- the first letter has no L;
- the last letter has no R;
- internal E-gaps are vertical steps;
- consecutive letters are compatible.

**Decoding (the map is a bijection onto these words).** Given such a word, build sequences S₁, …, Sₙ by induction.
- S₁ is σ₁, with a placeholder at each R-gap.
- Sⱼ lists the cells of columns ≤ j in a linear order, with column j in order σⱼ and placeholders exactly at column j's R-gaps.
- To get Sⱼ₊₁, replace the placeholders of Sⱼ in order by the blocks D₁, D₂, … of column j+1. Each block keeps its own R-gaps as new placeholders. Compatibility makes the counts match, and the alternation puts column j+1's cells in order σⱼ₊₁.
- Every L-gap of column j+1 then contains a nonempty piece of Sⱼ, and every R-gap of column j+1 is a placeholder.

Sₙ has no placeholders, so it is a linear order of all mn cells. Two consecutive cells of Sₙ are either consecutive within a column across an E-gap (vertically adjacent) or a block junction (horizontally adjacent). So Sₙ is a Hamiltonian path. Its profiles are the given letters, and its 2×2 blocks are vortices because each block lies between two neighbouring columns, where compatibility checked it.

The same induction run on any Hamiltonian whirlpool reproduces its own time order, so the word determines the path. Hence H(m,n) is the number of words of length n accepted by a finite automaton:
- the states are profiles;
- an edge joins each pair of compatible profiles;
- the start states have no L, the accepting states have no R.

So H(m,n) = uᵀTⁿ⁻¹v, and the generating function is rational with denominator dividing det(I − zT). ∎

## How Theorem 2 was computed, and the checks

[scripts/gf.py](scripts/gf.py):
1. Builds T over all profiles and keeps the profiles reachable from a start state that can also reach an accepting state: 34, 122 and 446 of them for m = 2, 3, 4.
2. Computes 2·|states| + 10 terms.
3. Runs Berlekamp–Massey over ℚ.

Since H(m,n) satisfies a linear recurrence of order at most |states|, this many terms determine the minimal recurrence exactly. The generating function reproduces every computed term ([scripts/gf_output.txt](scripts/gf_output.txt)).

Independent checks:
- [scripts/h.c](scripts/h.c), a brute-force depth-first search over Hamiltonian paths, agrees for 2×n with n ≤ 10, 3×n with n ≤ 16 (n = 16 gives 405632, predicted by the 3×n formula before it was computed) and 4×n with n ≤ 10.
- [scripts/vort.py](scripts/vort.py) confirms that our vortex test reproduces Knuth's whirlpool counts 8, 84 and 5904 for 2×2, 2×3 and 3×3.
- The symmetry H(m,n) = H(n,m) holds in the data (H(3,4) = H(4,3) = 92, H(2,4) = H(4,2) = 28).

## Limits

- No formula in m and n jointly. m ≥ 5 has not been computed.
- Theorem 1 is checked in Lean (next section). Theorem 2 (the explicit m ≤ 4 formulas) is exact rational arithmetic in Python, not a formal proof.
- Knuth's problems (b) and (d) are not addressed.

## Lean check of Theorem 1

[lean/Whirlpool.lean](lean/Whirlpool.lean) (2,689 lines, one file; Lean 4 with Mathlib) proves Theorem 1 completely. It uses only the standard axioms (propext, Classical.choice, Quot.sound). It has no sorry, native_decide or bv_decide.

What is defined:
- `IsHW f`: a bijection f from times {0, …, mn−1} to the cells of the m×n grid such that consecutive times are grid neighbours and every 2×2 block of the label matrix f⁻¹ is a vortex (`Vortex`: the four labels, read clockwise from the top left, increase cyclically in one of the two directions).
- `H m n`: the number of such f.
- `Letter m`: a finite alphabet of column profiles (rank of each row, direction of the step leaving each cell, where the path starts relative to the column).
- `Compat`: the pair test for neighbouring profiles, stated as the existence of an interleaving of the 2m cells of the two columns with the junction, end and vortex conditions. `Valid`: a word whose letters are each consistent, whose first letter has no left moves, whose last letter has no right moves, and whose neighbouring letters pass `Compat`.

What is proved:
- `card_HW_eq_card_words`: for m, n ≥ 1, H(m,n) equals the number of valid words of length n. This is the bijection, in three parts: the profiles determine the path (`Phi_injective`); the profiles of every Hamiltonian whirlpool form a valid word (`valid_Phi`); and every valid word comes from a Hamiltonian whirlpool (`isHW_fW`, `Phi_fW`). The last part builds the path by following the step directions and proves, by induction on time, that it visits every cell once and that in each pair of neighbouring columns its time order is the interleaving in the pair test.
- `H_eq_matrix_power`: H(m, k+1) = uᵀ Aᵏ v for the transfer matrix A of the pair test.
- `H_linear_recurrence`: for every m ≥ 1 there are d and integer coefficients c₀, …, c_{d−1} with H(m, k+1+d) = Σ cᵢ H(m, k+1+i) for all k ≥ 0 (Cayley–Hamilton). So the generating function in n is rational for every fixed m.

The Lean alphabet is larger than the hand proof's (it lets ranks be any function and filters by injectivity), so the recurrence it gives has large order. The minimal recurrences for m ≤ 4 in Theorem 2 come from the Python computation.

## Earlier claims

None found. Searched: the OEIS (the 3×n and 4×n terms give no match, and the whirlpool entries A334516 to A334519 do not treat the Hamiltonian case), web and MathOverflow searches for "whirlpool permutation" and Knuth's problem, GitHub issue, code and README searches (Knuth's own CWEB programs whirlpool-count and whirlpool2n count all whirlpools, not the Hamiltonian ones), indexes of AI-written preprints and results, and DataCite (Zenodo). Knuth's revision of 6 December 2024 still lists (a) as open.
