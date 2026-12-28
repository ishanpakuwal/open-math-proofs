# The even-slope chocolate-bar conjecture of Miyadera, Manabe and Nakamura is true

**AI-assisted proof (Claude)**

## The question

R. Miyadera, H. Manabe and S. Nakamura, *Previous Player's Positions of Impartial Three-Dimensional Chocolate-Bar Games*, arXiv:2205.11884 (2022), Conjecture 1.

A three-dimensional chocolate bar with ceiling f is a position (x, y, z) of natural numbers with y ≤ f(x, z). A move does one of three things:

- It cuts x to some u < x, and y becomes min(y, f(u, z)).
- It cuts y to some v < y.
- It cuts z to some w < z, and y becomes min(y, f(x, w)).

The player who cannot move loses. The authors proved that for f(x, z) = ⌊(x+z)/k⌋ with k = 4m+3, the P-positions (losing positions for the player to move) are exactly those with x ⊕ y ⊕ z = 0, where ⊕ is the Nim sum. For even k, they conjectured the following.

**Conjecture 1.** Let a, m ≥ 0 and k = 2^(a+2) m + 2^(a+1). Restrict to x, z ≤ B, where B = (2^(2a+2) − 2^(a+1)) m + 2^(2a+1) − 1. Then (x, y, z) is a P-position if and only if x ⊕ y ⊕ z = 0.

Google DeepMind's Lean library of formalized papers (formal-papers, `PaperLib/Combinatorics/ImpartialGame/ChocolateBar.lean`) states this as `Digraph.ManabeEvenSlopeConjecture` and lists it as open. Its formalization of the paper proves only the family a = 0 (k = 4m+2).

## Result

**Theorem.** Conjecture 1 holds for all a, m ≥ 0.

The bound on x and z cannot be raised. For every pair (a, m) we computed with B ≤ 120 (a ≤ 2), allowing x or z to be B+1 already gives two failures, for example (B, 2^(a+1) − 1, B+1) when a = 0. This sharpness is a computer check only (`check.py`); it is not part of the Lean proof.

## Proof idea

Write K = 2^(a+1) and q = 2m+1, so that k = Kq. Set M = (K−1)m + K/2 − 1. Then B = KM + K − 1 and q(K−1) = 2M + 1.

**Splitting each pile.** Write x = KX + x', with high part X and low part x' < K, and similarly z = KZ + z'. Then x ≤ B exactly when X ≤ M. Let c ∈ {0, 1} be the carry of x' + z' (c = 1 when x' + z' ≥ K). Then

> f(x, z) = ⌊(X + Z + c)/q⌋ ≤ ⌊(2M+1)/q⌋ = K − 1.

So in the box, y < K. The Nim sum is therefore zero exactly when X = Z and x' ⊕ y ⊕ z' = 0.

The theorem then follows from two claims, by induction on x + y + z.

**(A) From a zero position, every move leads to a nonzero position.**

- A move of y keeps x and z, so the Nim sum changes.
- A move of x to u ends at Nim sum zero only if u has the same high part X. Then u' < x', and the clamped height y'' = ⌊(2X + c')/q⌋ is below y.
  - This forces c' = 0 and c = 1. It also forces y = ⌊(2X+1)/q⌋ = y'' + 1, so q·y = 2X + 1, and y is odd.
  - From x' ⊕ z' = y and u' ⊕ z' = y − 1 we get u' = x' − 1, so x' + z' = K.
  - But x' + z' has the parity of x' ⊕ z' = y, which is odd, while K is even. This is a contradiction.
- Moves of z are symmetric.

**(B) From a nonzero position, some move reaches a zero position.**

- *Different high parts, say X > Z.* The x pile can drop to any u = KZ + l with l < K. Try three targets in turn:
  - Keep y, with l = y ⊕ z'.
  - Clamp to h = ⌊2Z/q⌋, with l = h ⊕ z'.
  - Clamp to h + 1, with l = (h+1) ⊕ z'.

  If all three fail, then h is even, v = h ⊕ z' is odd and v + z' = K. Two numbers that add up to 2^n − 1 have Nim sum 2^n − 1, so h + 1 = K − 1. Then 2Z + 1 = q(K−1) = 2M + 1, so Z = M, which contradicts Z < X ≤ M.
- *Equal high parts.* Only the low parts move.
  - If y ≤ ⌊2X/q⌋, no clamping can bite, and the ordinary Nim move works.
  - Otherwise y = ⌊(2X+1)/q⌋ is odd, and c = 1. If x' ⊕ z' < y, move y. If not, Nim chooses a pile, say x, with u = y ⊕ z' < x'. Use u if its carry is 1. Otherwise use u ⊕ 1 = (y−1) ⊕ z', which clamps y to y − 1.
  - Both fail only if u + z' = K − 1. Then u ⊕ z' = K − 1, so y = K − 1, which is impossible because x' ⊕ z' > y and x' ⊕ z' < K.

## Lean verification

`lean/ChocolateBarEvenSlope.lean` (658 lines, Lean 4.36.0 with Mathlib) proves the whole statement, with nothing assumed.

- **Main theorem:** `ChocoEven.manabeEvenSlopeConjecture : ChocoEven.ManabeEvenSlopeConjecture`. `#print axioms` gives `[propext, Classical.choice, Quot.sound]`.
- **Definitions:** `IsPPosition`, `chocolateBarMoveSet`, `chocolateBarDigraph` and `ManabeEvenSlopeConjecture` are copied word for word from PaperLib. Only the well-foundedness proof is our own; it is a proof of a proposition, so it does not affect the statement.
- **Main lemmas:**
  - `main_normalized`: the theorem in the parameters K = 2^b, q odd, q(K−1) = 2M+1.
  - `claimA_core`: claim (A).
  - `highB_core`, `lowB_core` and `pileB_core`: claim (B).
  - `xor3_eq_zero_iff`: the split into high and low parts.
  - `xor_of_add_eq`: a + b = 2^n − 1 implies a ⊕ b = 2^n − 1.
  - `add_eq_xor_add_and`: a + b = (a ⊕ b) + 2(a ∧ b).
  - `isPPosition_iff_of_invariant`: the induction.

`check.py` computes the P-positions straight from the rules and compares them with the Nim sum, inside the box and one step outside it.

## Earlier claims and context

- **Searches.** We searched for an earlier proof of the general statement before the Lean work. The searches covered GitHub (repositories, code, issues and pull requests, including the large collections of AI-assisted proofs), DataCite and Zenodo records, a catalogue of 13,700 AI-assisted preprint titles, and the web. We found no proof of the general statement.
- **Related work by others.**
  - Google DeepMind's formalization proves the a = 0 family and lists the general conjecture as open.
  - The LuminaBench solved-conjectures repository proves the paper's other conjecture, Conjecture 2 (k = 4m+1), in a corrected form (6 December 2026). That is a different statement.
  - Result 932 of the muhammadsqlan/math-with-ai collection classifies, with Lean, the losing positions of height two (y = 2) for every even k. This overlaps with the smallest heights covered here; our statement covers all heights allowed by the conjecture.
  - The facebookresearch/atlas-lean project formalizes several chocolate-bar results. We saw none on this conjecture.
- **What was not checked.** We did not find a journal version of arXiv:2205.11884, and we did not search the authors' later papers in detail beyond titles.
