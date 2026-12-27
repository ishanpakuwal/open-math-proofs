# Counting cds-sortable permutations (Holmes–Plummer conjecture)

**AI-assisted proof (Claude)**

**Source.** K. L. M. Adamyk, E. Holmes, G. R. Mayfield, D. J. Moritz, M. Scheepers, B. E. Tenner, H. C. Wauck, *Sorting permutations: games, genomes, and cycles*, arXiv:1410.2353 (2014; v4 2017; Discrete Math. Algorithms Appl. 2017). Conjecture 8.1 (Holmes and Plummer) states that #{cds-sortable elements of S_{2k+1}} = (k+1)(2k)!. The paper says "a general formula is not known". OEIS A249165 gives the data (14 terms) and no formula.

## Result

**Theorem.** Let a(n) be the number of cds-sortable permutations in S_n.

- For odd n = 2k+1, a(n) = (k+1)(2k)!. *This is the Holmes–Plummer conjecture.*
- For even n, a(n) = (n−1)! (n² + 3n − 2) / (2(n+2)). The paper knows of no conjecture for this case.

The proof is by hand and elementary (Step 3). A second route uses Stanley's published formula for the number of cycles of (n-cycle)·w. The formulas agree with the brute-force count for n ≤ 10 (`checks/count.py`) and with all 14 terms of OEIS A249165.

## Proof

Write N = n+1 and work on {0, 1, ..., n}. For π = [a_1 ... a_n] (inverse-image notation, as in the paper), set:
- X = (0 1 ... n);
- Y_π = (a_n a_{n−1} ... a_1 0);
- C_π = Y_π X (maps compose from right to left).

**Step 1 (the paper's criterion).** By the paper's Theorem 2.18, π is cds-sortable iff 0 and n lie in different cycles of C_π. The map π ↦ Y_π is a bijection from S_n onto the set 𝒴 of all N-cycles on {0, ..., n}. So a(n) is the number of N-cycles Y for which 0 and n lie in different cycles of YX.

**Step 2 (one transposition).** Let X' = X∘(0 n). Then X' fixes 0 and is the n-cycle (n 1 2 ... n−1). Multiplying YX on the right by the transposition (0 n) merges the cycles of 0 and n if they are different, and splits their common cycle if not. So c(YX') = c(YX) − 1 in the first case and c(YX) + 1 in the second. Here c counts cycles.

Let D = a(n) and S = (N−1)! − D. Then
 D − S = E := Σ_{Y∈𝒴} c(YX) − Σ_{Y∈𝒴} c(YX'), so D = ((N−1)! + E)/2.

**Step 3 (elementary evaluation of E, no characters).** This is the main route; Stanley's formula is given afterwards as a second route.

*(a) Indicator of N-cycles.* For σ ∈ S_N,
 [σ is an N-cycle] = Σ_{A ⊆ {1..n}, σ(A) = A} (−1)^{|A|} sgn(σ|_A).
The invariant sets A ⊆ {1..n} are the unions of cycles of σ that avoid 0. Each such cycle, of length l, contributes a factor 1 + (−1)^l(−1)^{l−1} = 0. So the sum is 1 if every cycle meets 0, that is if σ is an N-cycle, and 0 otherwise.

*(b)* For any Z ∈ S_N,
 Σ_{Y N-cycle} c(YZ) = Σ_{A ⊆ {1..n}} T(A, Z), where T(A,Z) = (−1)^{|A|} Σ_{α ∈ S_A, β ∈ S_B} sgn(α) c(αβZ)
and B = {0..n} \ A.

*(c) Sum over α (|A| = a ≥ 2).* Put τ = βZ and let τ_A be the first-return map of τ on A. The return map of ατ on A is ατ_A, so
 c(ατ) = c(ατ_A) + #(cycles of τ missing A).
The second term cancels because Σ_α sgn α = 0. Substituting α' = ατ_A, the first term gives sgn(τ_A) Σ_{α'∈S_A} sgn(α') c(α') = sgn(τ_A)·(d/dq)(q)_a at q = 1, which is sgn(τ_A)(−1)^a (a−2)!.

*(d) Sum over β.* Suppose two points p, q ∈ B have Z-preimages x_1, x_2 in A. Then β ↦ β∘(p q) is a fixed-point-free involution of S_B, and it changes τ into τ∘(x_1 x_2). That changes τ_A into τ_A∘(x_1 x_2) and flips the sign, so T(A,Z) = 0. Otherwise at most one point of A is sent by Z into B. Then the walk out of A returns through the unique b_0 ∈ B with Z(b_0) ∈ A, so τ_A does not depend on β, and
 T(A,Z) = (N−a)! (a−2)! sgn(τ_A).

*(e) Z = X and Z = X'.* The terms with a = 0 and a = 1 are equal for X and X'. For a = 0 both are Σ_{σ∈S_N} c(σ). For a = 1 the sum is over the σ with σ(y) = x for a fixed y ≠ x, which by conjugation does not depend on x and y. For 2 ≤ a ≤ N−1, the sets that count are the intervals of the cycle (for X, those inside {1..n}), and on each of them τ_A is an a-cycle, of sign (−1)^{a−1}:
- X has N−a intervals of size a inside {1..n};
- X' (an n-cycle on {1..n}) has N−1 intervals of size a for a ≤ N−2, and one (the whole set) for a = N−1, the same as X.

Hence
 E = Σ_{a=2}^{N−2} [(N−a) − (N−1)] (−1)^{a−1} (a−2)! (N−a)! = Σ_{a=2}^{N−2} (−1)^a (a−1)! (N−a)!
  = (N−1)! Σ_{m=1}^{N−3} (−1)^{m+1} / C(N−1, m).

*(f)* Let M = N−1 = n.
- If M is odd, Σ_{m=0}^{M} (−1)^m / C(M,m) = 0 by the pairing m ↔ M−m. So Σ_{m=1}^{M−2} (−1)^{m+1}/C(M,m) = 1/M, which gives E = (N−2)! and a(n) = ((N−1)! + (N−2)!)/2 = (k+1)(2k)!.
- If M is even, Σ_{m=0}^{M} (−1)^m/C(M,m) = 2(M+1)/(M+2), which gives E = (N−2)!(N−3)/(N+1) and the even formula.

E was checked against this sum for N ≤ 13. 

**Second route (Stanley's formula).**
 For λ ⊢ N, let P_λ(q) = Σ_{w of type λ} q^{c((0 1 … n)·w)}. Stanley (arXiv:0901.2008, Theorem 3.1, equation (5)) gives
 P_λ(q) = z_λ^{−1} Σ_{i=0}^{N−1} c_i (q+N−1−i)_N, where Σ c_i t^i = Π_j (1 − t^{λ_j}) / (1 − t)
and (x)_N = x(x−1)…(x−N+1).

Fix w_0 of type λ. Counting the pairs (Y, w) in two ways gives Σ_{Y∈𝒴} c(Y w_0) = (|𝒴| / |K_λ|) P_λ'(1).
- For λ = (N): c_i = 1 for all i, and z = N.
- For λ = (N−1, 1): c_0 = 1 and c_{N−1} = −1, z = N−1, and |𝒴|/|K_λ| = (N−1)/N.

Write f_m(q) = (q+m)\_N. The sum over i in the first case runs over m = N−1−i from 0 to N−1, and the second case contributes −f\_{N−1} + f_0. Combining:
 E = (1/N) [ Σ_{m=1}^{N−2} f_m'(1) + 2 f_0'(1) ].

For 0 ≤ m ≤ N−2, exactly one factor of f_m vanishes at q = 1, so f_m'(1) is the product of the other factors:
 f_m'(1) = (m+1)! · (−1)^{N−2−m} (N−2−m)!.
Hence
 E = ((−1)^N / N) [ T + (N−2)! ], with T = Σ_{m=0}^{N−2} (−1)^m (m+1)! (N−2−m)! = (N−1)! Σ_{j=1}^{N−1} (−1)^{j−1} / C(N−1, j).

**Step 4 (the alternating sum).** Let M = N−1 = n and A = Σ_{j=0}^{M} (−1)^j / C(M, j).
- If M is odd, the terms j and M−j cancel, so A = 0.
- If M is even, A = 2(M+1)/(M+2). This is the classical identity Σ_{j=0}^{M} (−1)^j / C(M,j) = ((M+1)/(M+2))(1 + (−1)^M).

So T = (N−1)! (1 − A).

- **n odd (N even):** A = 0, so T = (N−1)! and E = (N−1)!/N + (N−2)!/N = (N−2)!. Then a(n) = ((N−1)! + (N−2)!)/2 = (N−2)! · N/2. With n = 2k+1 (N = 2k+2) this is (2k)!(k+1). ∎
- **n even (N odd):** T = −(N−1)!(N−1)/(N+1), so E = −(1/N)[(N−2)! − (N−1)!(N−1)/(N+1)] = (N−2)!(N−3)/(N+1). Then a(n) = (N−2)!/2 · (N² + N − 4)/(N+1) = (n−1)!(n² + 3n − 2)/(2(n+2)). ∎

**Remark.** Equivalently, for odd n the probability that a uniform π ∈ S_n is cds-sortable is (k+1)/(2k+1). Stanley's Theorem 2.1 concerns two *random* N-cycles and a fixed pair of points. Here one cycle is fixed (X) and the pair (0, n) is adjacent in it, so that theorem does not apply directly.

## Checks (separate from the proof)

`checks/count.py` checks Step 1's criterion by brute force for n ≤ 10 and gets 1, 1, 4, 13, 72, 390, 2880, 21672, 201600, 1935360. These equal both formulas and the paper's Table 2. The formulas also give a(11) = 21772800 and a(12) = 253756800, matching OEIS A249165.

## Lean check

**Complete: the whole theorem is proved in Lean from the paper's definitions, with nothing assumed.** Lean 4.36.0 and Mathlib v4.36.0. There is no `sorry`, and `#print axioms` shows only `propext`, `Classical.choice` and `Quot.sound`. The proof is 2,785 lines in `lean/` (modules `Cds.*` and `Cnt.*`).

What Lean states:
- **cds, from the paper's pointer definition** (`Cds/Main.lean`). A permutation is a framed word `u : Perm (Fin (n+1))` with `u 0 = 0`. Pointers, alternation and the block swap are defined literally from the positions of the letters. `Sortable u` means that some sequence of cds operations reaches the identity.
- **Theorem 2.18** (`Cds.sortable_iff`): for n ≥ 1, `Sortable u ↔ ¬ SameCyc0n u`. Here `SameCyc0n u` says that 0 and n lie in the same cycle of C_π = Y_π X, with C_π(a) = u(u⁻¹(a+1) − 1). Lemma 2.7, termination and the classification of stuck words are all proved.
- **The count** (`Cnt/Count.lean`), where `D n` is the number of words `u` with `u 0 = 0` and `Sortable u`:
  - `cds_count_odd : D (2k+1) = (k+1)·(2k)!` for every k ≥ 0 (the Holmes–Plummer conjecture);
  - `cds_count_even : 2(n+2)·D n = (n−1)!·(n² + 3n − 2)` for even n ≥ 2.

The Lean proof follows the elementary route of Step 3: the indicator identity, the first-return identity, the signed cycle sum (−1)^a (a−2)!, the β-sum and the interval count. Then come the bijection between words and full cycles, the ±1 change of the cycle count under a transposition, and the telescoping sum. Stanley's formula is not used.

Build: in `lean/`, run `lake exe cache get`, `lake build` and `lake env lean Check.lean`, which prints the axioms. `Cds/Arith.lean` needs about 2.5 minutes and `Cds/Pos.lean` about 3 minutes, because of large case splits.

## Earlier claims

Searched 2026-12-27:
- GitHub READMEs, code and issues (arXiv id, "context directed swap", "cds-sortable", Holmes Plummer);
- the large collections of AI-written results;
- Z. He's catalogue;
- DataCite / Zenodo (three queries);
- the web, including OEIS A249165.

No earlier proof found. The [LODA](https://loda-lang.org/) project, which searches by machine for short programs that reproduce OEIS sequences, has listed a [program for A249165](https://github.com/loda-lang/loda-programs/blob/main/oeis/249/A249165.asm) since 2022. Its current version gives the same values as our two formulas for every n up to 59, so in effect it already contained the right answer for even n too, as a guess fitted to the known terms. It states no formula and no proof.

The follow-up papers (arXiv:1811.11937 on strategic pile sizes, 1904.03287, 2011.00706) do not count the sortable permutations, and 1811.11937's open questions leave it open. Holmes–Plummer's own note [11] in the source paper has not been seen. Bóna–Flynn (arXiv:0811.0740) and Stanley (arXiv:0901.2008) treat the related averages for block interchanges, not this count.

The separation-probability papers were also checked: Féray–Rattan (arXiv:1211.6630), Bernardi–Du–Morales–Stanley (arXiv:1202.6471), Desai (arXiv:2612.04448) and Chen (arXiv:1909.13388, 1910.03571). All of them treat two random permutations with fixed points, so a pair that is adjacent in a fixed cycle never arises, and none of them contains this count.
