# Self-complementary rotation classes of set partitions (Callan–Smiley 2005, Concluding Remark 2)

**AI-assisted proof (Claude)**

## The question

D. Callan and L. Smiley, *Noncrossing partitions under rotation and reflection*, arXiv:math/0510447 (2005). For a set
partition π of [n] let R(π) be its image under i ↦ i+1 (mod n) and C(π) its complement under i ↦ n+1−i. A rotation
class A = {R^i π} is self-complementary if C(A) = A. They proved (Theorem 2) that for noncrossing partitions, the
self-complementary rotation classes are as many as the self-complementary partitions. The abstract says: "We
conjecture that the 'equinumerous' result also holds for arbitrary partitions of [n]". Concluding Remark 2 states it.

**Theorem.** For every n ≥ 1, the number of self-complementary rotation classes of set partitions of [n] equals the
number of self-complementary set partitions of [n]. The same holds for partitions with exactly b blocks, for every b.

## Earlier records (credit)

The equality was already implicit in the OEIS in 2008, with no proof given there. The formula
A084708(n) = (A080107(n) + A084423(n))/2 (W. Meeussen and V. Jovovic, 28 Nov 2008) is equivalent to it, because
achiral bracelets = 2·bracelets − necklaces. A304972 (R. A. Russell, 2018) is titled "achiral color patterns (set
partitions) for a row or loop of length n", counted by number of colours. In 2018 R. A. Russell's entries A304972–A304976, A305008 and A305750 count "achiral color patterns (set partitions) for a row or loop of length n" by number of colours, so they state the equality and its refinement by number of blocks, again without a proof. We found no written proof, in the OEIS entries or elsewhere. Related: Berikkyzy, Harris, Pun, Yan and Zhao (arXiv 2308.14183) count symmetric set partitions but do not treat rotation classes; Gil and Lopez (arXiv 2203.10589) relate their symmetric arc diagrams to A304972; Callan's 2011 talk "Two observations on set partitions and pattern-avoiding permutations" does not treat the question. Unread: I. Gessel's MathOverflow answer (30 Jan 2018), linked from A304972 (MathOverflow could not be reached from here), and Zenodo record 25121263 ("Gap reflection and exact-one pattern classes in set partitions"; title only). Callan and Smiley's wish for a "transpose" bijection that proves it stays open.

## Proof

**Step 1 (orbit count over a coset).** Let a group G of order n act on a finite set X, and let c be a permutation of
X with cGc⁻¹ = G. Then the number of G-orbits O with cO = O equals (1/n) Σ_{g∈G} |Fix(cg)|.
Take an orbit O and x ∈ O. If cO ≠ O, then no cg fixes a point of O. If cO = O, then c⁻¹x ∈ O, and the g with
gx = c⁻¹x form a coset of Stab(x), of size n/|O|. Summing over x ∈ O gives n.

Apply this with X the set partitions of [n], G = ⟨R⟩ and c = C (CRC⁻¹ = R⁻¹). The maps C R^j, 0 ≤ j < n, are the n
reflections of the n-gon acting on partitions. So (number of self-complementary rotation classes) = average over the
n reflections ρ of |Fix(ρ)|.

**Step 2 (reflection types).** Conjugate permutations fix the same number of partitions. If n is odd, every
reflection is conjugate to C, so the average is |Fix(C)|. If n = 2t is even, half the reflections are conjugate to C
(no fixed points, t two-cycles) and half to a reflection V with 2 fixed points and t−1 two-cycles. So it suffices to
prove N(t,0) = N(t−1,2), where N(t,f) is the number of set partitions fixed by an involution with t two-cycles and f
fixed points.

**Step 3 (N(t,0) = N(t−1,2)).**
*Bijective form.* Compare the two-cycle (a a′) with the two fixed points p, q; everything else is shared.
(i) If a and a′ lie in one block, that block is invariant. Replace a, a′ by p, q, and conversely.
(ii) Otherwise the block of a is S ∪ {a} and that of a′ is σS ∪ {a′}, where S picks exactly one point from each of k
two-cycles. (A fixed point, or both points of a pair, in the block of a would force that block to be invariant.) On
the other side, p and q lie in different invariant blocks T ∪ {p} and U ∪ {q}, where T and U are unions of two-cycles
and together use the same k two-cycles. Fix a representative in each two-cycle. Send a two-cycle to T if S contains
its representative, and to U otherwise. Both sides have 2^k choices, the rest of the partition is unchanged, and the
number of blocks is preserved.
*Generating function check.* Σ N(t,f) xᵗ y^f/(t! f!) = exp(e^{x+y} − 1 + (e^{2x} − 1)/2). Its ∂/∂x and ∂²/∂y² are
F·(e^{x+y} + e^{2x}) and F·(e^{2(x+y)} + e^{x+y}), which agree at y = 0. With a variable u per block, F = exp(u(e^{x+y} −
1) + u²(e^{2x} − 1)/2) gives the refinement by number of blocks. ∎

## Computer check

check.py lists all set partitions and counts both sides for n ≤ 11: 1, 2, 3, 7, 12, 31, 59, 164, 339, 999, 2210
(OEIS A080107).

## Lean

Complete for the main statement. `lean/` holds a Lean 4 + Mathlib proof of the theorem for every n ≥ 1
(`SC.main`; axioms propext, Classical.choice, Quot.sound; no sorry, no native_decide; 746 lines). The refinement by number of blocks is by hand only (Step 3 preserves the number of blocks), not in Lean. To build, run `lake exe cache get` and `lake build` in `lean/`.

Statement in Lean: set partitions of ZMod n are equivalence relations (Bool-valued),
rotation is x ↦ x + 1 and complement is x ↦ 1 − x (the labels 1..n read mod n, so
i ↦ n + 1 − i). A rotation class O is self-complementary when the complement of every
partition in O lies in the rotation orbit of that partition. The theorem says the number
of such classes equals the number of partitions fixed by the complement.

Route: coset Burnside over the n reflections x ↦ a − x (Step 1); reflections in the same
parity class are conjugate by a rotation (Step 2; for odd n all are); for even n = 2m, the
general lemma in `Core.lean` (the bijective form of Step 3: an involution σ with exactly two
fixed points p, q fixes as many partitions as swap(p,q)·σ) applied to σ = x ↦ −x, p = 0, q = m,
and then swap(0,m)·σ is conjugate to x ↦ 1 − x since both are fixed-point-free involutions.
