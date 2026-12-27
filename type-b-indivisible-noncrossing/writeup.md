# Type B k-indivisible noncrossing partitions: proof of two conjectures of Mühle, Nadeau and Williams

**AI-assisted proof (Claude)**

## The conjectures

H. Mühle, P. Nadeau and N. Williams, *k-indivisible noncrossing partitions*, arXiv:1904.05573 (Séminaire Lotharingien de Combinatoire 81 (2020), B81j), Section 8.2.

Fix k, n ≥ 1 and N = kn. Let s₀, s₁, …, s_{N−1} be the simple reflections of the hyperoctahedral group B_N, with (s₀s₁)⁴ = 1. Group the factors of the Coxeter element c = s₀s₁⋯s_{N−1} into n blocks of k:

  t = (s₀⋯s_{k−1}) · (s_k⋯s_{2k−1}) ⋯ (s_{N−k}⋯s_{N−1}).

- **Conjecture 8.2.** The Hurwitz orbit of t contains k^{n−1} nⁿ elements.
- **Conjecture 8.3.** Call the elements that occur as prefixes of the factorizations in this orbit the *type B_n k-indivisible noncrossing partitions*. There are 2·C(nk+n−1, n−1) of them. With the absolute order restricted to them, the zeta polynomial is Z(q) = q·C(nk(q−1)+n−1, n−1).

(The formulas in the arXiv PDF are typeset as stacked binomials. The reading above is the only one that agrees with k = 1, the classical type B case, and with the computer data below.)

## Result

**Theorem.** Both conjectures are true for all k, n ≥ 1. Moreover:

1. The type B_n k-indivisible noncrossing partitions are exactly the w ≤_T c such that both w and its Kreweras complement w⁻¹c are "1 mod k". This means every paired cycle has length ≡ 1 (mod k), and every balanced cycle has half-length ≡ 0 (mod k).
2. The Hurwitz orbit of t is the set of all minimal factorizations of c into n such factors of rank k. It is the set of maximal chains of the poset.
3. The number of elements of rank kl is (1/k)·Ran(l,1−k,N)·Ran(n−l,1−k,N), where Ran(r,p,s) = s/(rp+s)·C(rp+s, r). The Möbius number is Z(−1) = (−1)ⁿ C(2nk−1, n−1).

For k = 1 everything is classical: the Hurwitz orbit of reflection factorizations is the Deligne–Bessis count nⁿ, and NC^B(n) has C(2n,n) elements and zeta polynomial C(nq,n). So assume k ≥ 2 below.

## Notation

B_N acts on ±[N]. Place the 2N points on a circle in the cyclic order of c = (1 2 … N −1 −2 … −N). Positions are taken in Z/2N, and c is the rotation by one step.

A cycle of w ∈ B_N either comes with a disjoint negative copy (a *paired* cycle) or equals its own negative (a *balanced* cycle). Write pc(w) for the number of pairs of paired cycles and bc(w) for the number of balanced cycles.

- **Reflection length.** ℓ_T(w) = N − pc(w), since a paired cycle of length m contributes m − 1 and a balanced cycle of half-length α contributes α.
- **Length in S_{2N}.** As a permutation of 2N points, ℓ_A(w) = 2N − 2pc − bc = 2ℓ_T(w) − bc(w).
- **Sign character.** sgn(w) = (−1)^{#{i>0 : w(i)<0}} is a homomorphism B_N → {±1}, and sgn(w) = (−1)^{bc(w)}.

**Standard facts used.**

- NC^B(N) = [e,c] in the absolute order.
- Its elements are the centrally symmetric noncrossing partitions, each cycle increasing in the circular order.
- For y ≤_T c, the interval [e,y] is the product over the cycles of y: a pair of paired cycles of length m gives the lattice NC(m), and a balanced cycle of half-length α gives NC^B(α). If x ≤_T y, then x⁻¹y restricted to each cycle of y is the Kreweras complement of x restricted to it.

Call w *1 mod k* when every paired cycle of w has length ≡ 1 and every balanced cycle has half-length ≡ 0 (mod k). An *atom* is a 1-mod-k element of rank k. An atom is either a pair of (k+1)-cycles or a balanced cycle of half-length k. The blocks of t are atoms: the first is the balanced cycle (1 2 … k −1 … −k), and the others are pairs of (k+1)-cycles.

Let P = {w ≤_T c : w and w⁻¹c are both 1 mod k}.

**Lemma 0 (one balanced cycle).** If c = v₁⋯v_r with ℓ_T additive, then exactly one v_i has a balanced cycle, and it has exactly one.

*Proof.* Subadditivity of ℓ_A gives 2N − 1 = ℓ_A(c) ≤ Σ(2ℓ_T(v_i) − bc(v_i)) = 2N − Σ bc(v_i). The sign character gives Σ bc(v_i) ≡ bc(c) = 1 (mod 2). □

## Lemma A (closure)

*If z = xy ≤_T c with ℓ_T(z) = ℓ_T(x) + ℓ_T(y), and x and y are 1 mod k, then z is 1 mod k.*

*Proof.* We have x ≤_T z, and y = x⁻¹z. Take a paired cycle C of z, of length m. On C, x is a noncrossing partition π and y is its Kreweras complement. Then Σ_{π}(|B|−1) + Σ_{K(π)}(|B|−1) = m − 1. Every term is ≡ 0, so m ≡ 1.

Now take a balanced cycle D of z, of half-length α. On D, x and y form a Kreweras pair in NC^B(α), and their ranks add up to α. By Lemma 0 applied inside D, exactly one of the two has a zero block. The rank is Σ_pairs(|B|−1) + (half-size of the zero block), and every term is ≡ 0, so α ≡ 0. □

## Lemma G (gap characterization)

For w ∈ NC^B(N) and a position a, let gap_w(a) ∈ [1, 2N] be the distance from a forward to w(a). Call the gap *long*, δ_w(a) = 1, if gap_w(a) > N. A paired cycle has exactly one long gap: the one containing its negative. A balanced cycle has none.

**Identity (I).** Let K = w⁻¹c. For every position a, δ_w(a) + δ_K(K⁻¹(a)) = 1. Moreover gap_K(K⁻¹(a)) = 2N + 1 − gap_w(a).

*Proof.* Let b = w(a). Then K(b−1) = w⁻¹(b) = a, so K⁻¹(a) = b − 1. The two gaps g = b − a and h = a − b + 1 lie in [1, 2N] and are ≡ 1 in sum (mod 2N), so g + h = 2N + 1. Hence h > N exactly when g ≤ N. □

**Lemma G.** *Let k | N and w ∈ NC^B(N). Then w ∈ P if and only if gap_w(a) + δ_w(a) ≡ 1 (mod k) for every position a.* Call the right-hand condition GC(w).

*Proof.*

**(⇐)** Assume GC(w). For a paired cycle, the gaps add up to 2N ≡ 0; one gap is long (≡ 0) and the others are ≡ 1, so the length is ≡ 1. For a balanced cycle, there are no long gaps, and half of its gaps add up to N ≡ 0, so the half-length is ≡ 0. So w is 1 mod k.

By (I), gap_K(b−1) + δ_K(b−1) ≡ 2 − (gap_w(a) + δ_w(a)), using 2N ≡ 0. So GC(w) at a is equivalent to GC(K) at w(a) − 1, and therefore GC(w) ⟺ GC(K). So K is 1 mod k as well.

**(⇒)** Let ε(a) = gap_w(a) + δ_w(a) − 1 ∈ Z/k.

- *Sum over a cycle B of w.* The sum is 2N + #long − |B| ≡ 0, both for paired cycles (|B| ≡ 1, one long gap) and for balanced cycles (|B| = 2α, α ≡ 0, no long gap).
- *Sum over a cycle D of K.* Write D as x₀, x₁ = K(x₀), …. From w(x_{j+1}) = x_j + 1 we get Σ_{a∈D} gap_w(a) ≡ |D| (mod 2N). By (I), Σ_{a∈D} δ_w(a) = |D| − (number of long K-gaps in D) ≡ 0. So the sum of ε over D is ≡ 0.

Now form the bipartite graph whose vertices are the cycles of w and of K, with one edge for each position, joining the cycle of w and the cycle of K that contain it. It is connected, because ⟨w, K⟩ contains c. It has 2N edges and cyc(w) + cyc(K) = 2N + 1 vertices: by additivity, ℓ_A(w) + ℓ_A(K) = 2N − (bc(w) + bc(K)) = 2N − 1. So the graph is a tree.

An edge function on a tree whose sum at every vertex is 0 vanishes: peel off leaves one at a time. So ε ≡ 0. □

The analogous statement in type A, for a cycle of length m ≡ 1 (mod k), says that a noncrossing partition with all cyclic gaps ≡ 1 has a 1-mod-k Kreweras complement. It follows the same way, since gap_K = m + 1 − gap_w ≡ 1. This is part of Theorem 1.1 of Mühle–Nadeau–Williams.

## Lemma C (deltas of chains)

*If x ≤_T y with x, y ∈ P, then x⁻¹y is 1 mod k.*

*Proof.* By Lemma G, GC holds for x and for y. Work cycle by cycle in y, where x⁻¹y is the Kreweras complement of x.

*Paired cycle C of y,* of length m ≡ 1. Its gaps are ≡ 1, except the long one, which is ≡ 0. For a ∈ C, let γ(a) be the number of steps along C from a to x(a). The x-arc from a to x(a) is a union of consecutive C-gaps. It contains the long C-gap if and only if it contains −a: the long gap contains all of −C, and every other C-gap contains no point of −C. That is the case if and only if δ_x(a) = 1. Hence gap_x(a) ≡ γ(a) − δ_x(a), and GC(x) gives γ(a) ≡ 1. By the type A statement above, the Kreweras complement of x inside C is 1 mod k.

*Balanced cycle D of y,* of half-length α ≡ 0. All its gaps are ≡ 1 and none is long. Measured in steps along D, the gaps of x are congruent to its c-gaps, and longness is the same: −a ∈ D. So GC holds for x inside NC^B(α), and Lemma G (⇐) gives that the Kreweras complement inside D is 1 mod k. □

## Lemma B (multichains are factorizations)

(q−1)-multichains x₁ ≤ ⋯ ≤ x_{q−1} in P correspond bijectively to factorizations c = v₁⋯v_q with ℓ_T additive and every v_i 1 mod k. The correspondence is v_i = x_{i−1}⁻¹x_i, with x₀ = e and x_q = c.

*Proof.* Given a multichain, the v_i are 1 mod k by Lemma C. Conversely, each partial product v₁⋯v_m and each complement v_{m+1}⋯v_q is 1 mod k by Lemma A applied repeatedly, so x_m ∈ P. □

## Counting: proof of the formulas of Conjecture 8.3 for P

We use the type B decomposition numbers of Krattenthaler and Müller (*Decomposition numbers for finite Coxeter groups and generalised non-crossing partitions*, Trans. AMS 362 (2010), Theorem 7(i)). They count minimal factorizations c = c₁⋯c_d in B_N in which c_i has combinatorial type T_i. Here A_r stands for a pair of paired cycles of length r+1, and B_α for a balanced cycle of half-length α. If T_j = B_α ∗ ∏A_r^{m_r^{(j)}} and the other T_i have no B-part, with Σ rk T_i = N, the number is

  N^{d−1} · C(N − rk T_j; m^{(j)}) · ∏_{i≠j} 1/(N − rk T_i) · C(N − rk T_i; m^{(i)}),

where C(M; m₁, m₂, …) = M!/(m₁! m₂! ⋯ (M − Σm)!). By Lemma 0, only this case occurs.

Fix ranks kρ₁, …, kρ_q of the factors, with Σρ_i = n, and let M_i = N − kρ_i. A 1-mod-k factor has A-parts A_{jk} only and possibly one B_{ka}.

- *Non-B factor.* Summing over its types gives (1/M_i)·[x^{ρ_i}](1−x)^{−M_i} = (1/M_i)·C(M_i+ρ_i−1, ρ_i) = R(ρ_i), where R(ρ) := Ran(ρ, 1−k, N)/N = (M+ρ−1)!/(ρ! M!).
- *B factor.* Summing over a = 1, …, ρ_j and its A-parts gives Σ_{b<ρ_j} C(M_j+b−1, b) = C(M_j+ρ_j−1, ρ_j−1) = ρ_j·R(ρ_j).

So the number of multichains with rank jumps (ρ₁, …, ρ_q) is

  N^{q−1} · (Σ_j ρ_j) · ∏_i R(ρ_i) = (1/k) ∏_i Ran(ρ_i, 1−k, N).

Raney's convolution, Σ_{ρ₁+⋯+ρ_q=n} ∏ Ran(ρ_i, p, r_i) = Ran(n, p, Σr_i), then gives

  Z(q) = (1/k) Ran(n, 1−k, qkn) = (q/X)·C(nX, n) = q·C(nX−1, n−1), with X = k(q−1) + 1.

This is the conjectured zeta polynomial. Further consequences:

- Z(2) = 2C(nk+n−1, n−1) elements.
- Rank sizes (1/k) Ran(l,1−k,N) Ran(n−l,1−k,N).
- Maximal chains (ρ = (1, …, 1)): (1/k)Nⁿ = k^{n−1}nⁿ.
- Möbius number Z(−1) = (−1)ⁿ C(2nk−1, n−1).

## Hurwitz transitivity: proof of Conjecture 8.2, and the prefix set equals P

Let F(w) be the set of minimal factorizations of w into atoms. The Hurwitz moves (…, a, b, …) ↦ (…, b, b⁻¹ab, …) and (…, a, b, …) ↦ (…, aba⁻¹, a, …) preserve products, atoms and minimality.

So the orbit O of t lies in F(c). By Lemma B, F(c) is the set of maximal chains of P, so |F(c)| = k^{n−1}nⁿ. It remains to show that F(c) is a single orbit. Three tools:

**(a) Moving a factor.** Any factor can be moved to the front or to the end without changing it. The first kind of move, applied at positions 1, 2, …, n−1 in turn, sends (t₁, …, t_n) into (t₂, …, t_n, c⁻¹t₁c). Doing this n times conjugates the whole tuple by c⁻¹, so orbits are closed under conjugation by powers of c.

**(b) Type A pieces.** If w has only paired cycles, then F(w) is one orbit. Atoms in different cycles commute, and on commuting atoms the move is a plain swap, so the factors of different cycles can be shuffled freely. On a single cycle of length jk+1, transitivity is Theorem 5.1 of Mühle–Nadeau–Williams, which they derive from Lando–Zvonkin, Theorem 5.4.11.

**(c) Main step.** Take f ∈ F(c). By Lemma 0 it has exactly one balanced atom b. Move b to the front, so f ∼ (b, f′) with f′ ∈ F(b⁻¹c).

Let p₁ < ⋯ < p_{2k} be the support positions of b, with gaps g_i = p_{i+1} − p_i, where g_{i+k} = g_i. A direct computation gives b⁻¹c = ∏ R_i, where R_i is the increasing cycle (p_i, p_i+1, …, p_{i+1}−1). Each g_i ≡ 1 (mod k), because b⁻¹c is 1 mod k by Lemma A. Write g_i = 1 + k e_i, so Σ_{i≤k} e_i = n − 1.

Suppose e_i ≥ 1. Let p be the atom (p_i, p_i+1, …, p_i+k) together with its negative. Then p⁻¹R_i is the cycle (p_i+k, …, p_{i+1}−1) of length g_i − k, so p is the first factor of some element of F(b⁻¹c). By (b), we may assume f′ starts with p.

The move (b, p) ↦ (p, p⁻¹bp) replaces b by a balanced atom whose support point p_i (and −p_i) has moved forward by k. This moves k from gap i to gap i−1. Repeating, all the e's can be gathered into one gap. The balanced atom then has k consecutive support positions, so it is c^s b₀ c^{−s} for some s, where b₀ = s₀⋯s_{k−1}.

By (a), conjugate the tuple to make the balanced atom b₀ in front. The rest lies in F(b₀⁻¹c), and b₀⁻¹c is the single paired cycle (k, k+1, …, N) with its negative, so by (b) the rest can be brought to (s_k⋯s_{2k−1}, …). Hence f ∼ t, and O = F(c). □

**The prefix set equals P.** Prefixes of elements of O are in P by Lemma A. Conversely, take w ∈ P. Both w and w⁻¹c are products of atoms: split each paired cycle of length jk+1 into j atoms (type A maximal chains), and use t for a balanced cycle. Concatenating gives an element of F(c) = O with prefix w. So the elements of Conjecture 8.3 are exactly P, and the count and zeta polynomial computed above are the conjectured ones. □

## Computer checks

- **`check.py`** (output in `check_output.txt`) computes the Hurwitz orbit of t directly, for all k·n ≤ 10, and its prefix set. Orbit sizes, element counts and rank sizes agree with the formulas. For the cases with at most 400 elements, it also counts 2- and 3-multichains in the absolute order. These agree with Z(3) and Z(4), and every delta x⁻¹y is 1 mod k (Lemma C).
- **`gap_lemma_check.py`** (output in `gap_lemma_output.txt`) checks identity (I) and Lemma G on all of NC^B(N) for N ≤ 6, for every k dividing N.

## Status and credit

- **Proved:** Conjectures 8.2 and 8.3 of Mühle–Nadeau–Williams, together with the description of P and the rank sizes.
- **External results used:**
  - Krattenthaler–Müller, Theorem 7 (type B decomposition numbers).
  - Mühle–Nadeau–Williams, Theorem 5.1 (type A Hurwitz transitivity, from Lando–Zvonkin).
  - Standard facts on NC^B and Raney numbers.
- **Not done:** Conjecture 8.1 of the same paper (an EL-labeling of the type A poset) is not addressed here; it is treated by Ehrenborg and Hetyei (below).
- **Claimed earlier, by about three days.** [MathNotSlop](https://github.com/alexlegeartis/MathNotSlop/tree/main/results/combinatorics-and-graph-theory/muehle-nadeau-williams-type-b-indivisible-noncrossing) (23 December 2026) states proofs of both conjectures, 8.2 and 8.3, for all k and n. It has no Lean. We read the statements, not the proof. The proof here was found separately, and its counts are checked in Lean assuming one published theorem. Our search of 26 December 2026 (GitHub code search, Zenodo and the web) had missed it.
- **Related work.** R. Ehrenborg and G. Hetyei, *On the structure of the d-indivisible noncrossing partition posets*, arXiv:2407.08577 (v3, September 2026), study the type A poset. Their abstract says the bijection between maximal chains and parking functions gives an EL-labeling, which is what Conjecture 8.1 asks for. In the closing remarks of Section 9 they note that Mühle, Nadeau and Williams proposed a type B analogue, and say that "the authors are currently developing the analogous results for noncrossing partitions of these types". As of 26 December 2026 we found no type B paper of theirs on arXiv or by web search, so nothing there claims Conjectures 8.2 or 8.3.

## Lean check

`TypeBNoncrossing.lean` (Lean 4.36.0, Mathlib v4.36.0) compiles with no `sorry` and only the standard axioms (propext, Classical.choice, Quot.sound).

* **Checked:** the counts in Conjectures 8.2 and 8.3 for all k, n ≥ 1 (`TypeB.main`): the Hurwitz orbit of t has k^{n−1} nⁿ elements, there are 2·C(nk+n−1, n−1) prefixes, and the number of multichains x₁ ≤ ⋯ ≤ x_p is (p+1)·C(nkp+n−1, n−1), which is the zeta polynomial at q = p+1.
* **Assumed:** one cited theorem, Krattenthaler–Müller, Theorem 7(i). It is a visible hypothesis, `KrattenthalerMuller N`.
* **Proved from scratch in Lean:** transitivity of the Hurwitz action (`TypeB.transitive`, so Theorem 5.1 of Mühle–Nadeau–Williams is not needed), the correspondence between multichains and factorizations (`TypeB.chains_card`), and the Raney convolution. The route through Lemmas A, G and C is replaced by a count of ascents along the factors, so the Lean proof is not a line-by-line copy of the text above.
* **By hand:** the rank sizes and the Möbius number as separate statements, and the description in part 1 as a stand-alone theorem.
