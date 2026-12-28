# The planar basis on minimal kinematics: a conjecture of Cachazo and Early

**AI-assisted proof (Claude)**

**Source.** F. Cachazo and N. Early, *Minimal Kinematics: An All k and n Peek into Trop⁺G(k,n)*, arXiv:2003.07958, SIGMA 17 (2021), 078, Section 9, Conjecture 9.1.

**Result.** The conjecture is true for all n and all 1 ≤ k ≤ n−1. This is a mathematical statement from physics: it gives the values of the planar poles of generalized scattering amplitudes at a special family of kinematic points.

## Statement

Labels are 1,…,n. For a k-element subset J, Early's planar basis element is

η_J(s) = −(1/n) Σ_I s_I · min( L₁(e_I − e_J), …, L_n(e_I − e_J) ), with L_j(x) = x_{j+1} + 2x_{j+2} + … + (n−1)x_{j−1} (indices cyclic).

The minimal kinematics has parameters x₁,…,x_{n−1}. Its only nonzero invariants are, with indices modulo n−1,

- s_{i,…,i+k−1} = x_i − x_{i+k−1},
- s_{i,…,i+k−2,n} = x_{i+k−1} − x_{i−1}.

Split J into maximal cyclic intervals and join to each one the gap before it. This cuts the circle 1,…,n into blocks. Take the block containing n, and let I be its interval, with s elements. Then

- I_a is the interval of k − s labels starting right after I,
- I_b = J \ I.

**Theorem (Conjecture 9.1).** On the minimal kinematics, η_J = Σ_{i∈I_a} x_i − Σ_{i∈I_b} x_i. Moreover i < j for every i in I_a \ I_b and j in I_b \ I_a. If J is itself a cyclic interval, then η_J = 0.

Example from the paper: n = 9, J = {2,4,7,8} gives I_a = {3,4,5} and I_b = {4,7,8}.

**Two small slips in the paper.** The formula for I_a is printed as "{i₀, i₀+1, …, k − s}"; it means the interval of length k − s starting at i₀, as the sentence before it says. In the example (k,n) = (2,6), J = {2,5}, the paper lists I_a = {3,4} and I_b = {4,5}, while its definition gives {3} and {5}. The difference x₃ − x₅ is the same.

## Proof

Write P_I(j) for the number of elements of I in {1,…,j}.

1. **The minimum is a maximum of counting functions** (essentially Early and Lam, see below). If v has coordinate sum 0, then L_{j+1}(v) = L_j(v) + n·v_j. So, for |I| = |J|, min_j L_j(e_I − e_J) = L₁(e_I) − L₁(e_J) − n·h(I), where h(I) is the maximum over 0 ≤ j < n of P_J(j) − P_I(j).

2. **Collect the coefficient of x_a.** Let D be the k−1 labels before a, and U the k−1 labels after a, both cyclically in 1,…,n−1. The parameter x_a occurs in exactly four invariants, those of D∪{n}, D∪{a}, U∪{n}, U∪{a}, with signs +, −, −, +. The L₁ terms cancel. The coefficient of x_a in η_J is therefore [h(D∪n) − h(D∪a)] − [h(U∪n) − h(U∪a)].

3. **Each bracket is 0 or 1.** Replacing n by a lowers P_J − P by 1 at every j ≥ a and leaves it unchanged for j < a. So h drops by 1 when the maximum for D∪{n} is reached only at places j ≥ a, and otherwise stays the same.

4. **Decide the two brackets.** This is elementary counting with P_D, P_U and P_J.
   - If n ∉ J, let p be the smallest element of J. The D bracket is 1 exactly when a < p + k. The U bracket is 1 exactly when a < p or a ∈ J.
   - If n ∈ J, let q be the largest label not in J. The D bracket is 1 exactly when a + (n−1−q) ≤ k−1. The U bracket is 1 exactly when a < q and a ∈ J.

5. **Compare.** Let f be the first label after the interval I. In both cases the D bracket is 1 exactly when a < f or a ∈ I_a, and the U bracket is 1 exactly when a < f or a ∈ I_b. No element of I_a or I_b is below f, so the difference of the brackets is 1 on I_a minus 1 on I_b.

6. **Order.** I_a = [f, f+k−s), and every element of I_b is at least f. So an element of I_b outside I_a is at least f+k−s, which exceeds every element of I_a. If J is a cyclic interval, then I_b is empty. Since |I_a| = |I_b|, so is I_a. ∎

## Lean

`lean/PlanarBasis.lean` proves the whole statement (Lean 4.36.0, Mathlib 4.36.0), with nothing assumed and only the standard axioms propext, Classical.choice and Quot.sound.

- `planar_basis_MK`: the formula for η_J.
- `noncrossing`: the order statement.
- `frozen`: η_J = 0 for cyclic intervals.
- `Ia_Ib_basic`: I_a and I_b lie in 1,…,n−1 and have the same size.

There n = N+1. `sMK` is the minimal kinematics, written as a sum so that nothing is lost if two of the listed sets coincide. `fst` is the label f and `blk` is the interval I, both described directly through J.

## Check

`check.py` (exact arithmetic, a few seconds) tests the theorem for every J in 19 cases (k,n) up to n = 9. It builds I_a and I_b from the paper's block decomposition, confirms that the Lean description gives the same sets, and reproduces the paper's worked examples.

## Credit and scope

The statement, the planar basis and the minimal kinematics are due to Cachazo and Early. Step 1 is not new: N. Early and T. Lam, *Noncrossing Duality and the Geometry of Positive Tropical Linear Spaces* (arXiv:2604.25212), Theorem 3.10, show that the planar basis element agrees, up to terms that vanish by momentum conservation, with a matroid corank function, the largest deficit over cyclic prefixes. They do not evaluate it on the minimal kinematics. The amplitude formula of the same paper is proved in a companion write-up, [The minimal-kinematics amplitude formula of Cachazo and Early](../minimal-kinematics-amplitude-formula/writeup.md); the two belong together. Their conjecture that the amplitudes at the planar-basis point are multidimensional Catalan numbers is not treated here; Early (arXiv:2106.07142) settles it according to its abstract. We found no earlier proof of Conjecture 9.1. The search covered GitHub, DataCite and Zenodo records, Early's later papers and the text of 19 of the 21 papers that OpenAlex lists as citing the source. The two not read are a University of Michigan thesis (doi 10.7302/7359) and the introduction of a Springer book.
