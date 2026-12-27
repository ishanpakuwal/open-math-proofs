# Interval edge-colourings of K(1,m,n) use exactly m+n colours

**AI-assisted proof (Claude)**

## The question

An *interval t-colouring* of a graph is a proper edge-colouring with colours 1, …, t, all of them used, in which the colours at every vertex form a set of consecutive integers.

Grzesik and Khachatrian ("Interval edge-colorings of K_{1,m,n}", arXiv:1308.4431, Discrete Applied Mathematics 174 (2014) 140–145) proved that the complete tripartite graph K(1,m,n) has an interval colouring if and only if gcd(m+1, n+1) = 1. In the section "Future work" of the arXiv paper they stated:

> **Conjecture 2.** Graph K(1,m,n) has an interval t-coloring if and only if t = m+n and gcd(m+1, n+1) = 1.

## Status before this note

* Grzesik–Khachatrian, Theorem 6: if gcd(m+1,n+1) = 1 there is an interval (m+n)-colouring. Their Theorem 7: if gcd(m+1,n+1) > 1 there is no interval colouring at all.
* Any interval colouring has t ≥ Δ = m+n.
* Grzesik and Khachatrian ("On interval edge-colorings of complete tripartite graphs", CSIT 2013 proceedings) proved t ≤ m+n+1 and wrote that whether t = m+n+1 can occur "is still open". Khachatrian's PhD thesis (Yerevan, in Armenian; LaTeX source on GitHub, Hrant-Khachatrian/Interval-edge-colorings-of-graphs-PhD, section 1.5) proves W(K(1,m,n)) ≤ m+n+1. It also shows that in an (m+n+1)-colouring only one edge has the top colour, and it settles the case n = m+1. The general case is left open there.
* The same arXiv paper's Conjecture 4 is false, and this was already shown in Khachatrian's thesis: K(2n, 2n+1, 2n+2) has an interval colouring. A SAT check agrees in the smallest case, K(2,3,4), which has a 10-colouring.
* We found no later paper, GitHub repository or catalogue entry that settles the case t = m+n+1 (searches on 27 Dec 2026).

## Result

**Theorem.** For all m, n ≥ 1, K(1,m,n) has an interval t-colouring if and only if gcd(m+1, n+1) = 1 and t = m+n. So Conjecture 2 is true, and w(K(1,m,n)) = W(K(1,m,n)) = m+n whenever the graph is interval colourable.

Given the results above, it remains to show that there is no interval (m+n+1)-colouring when gcd(m+1,n+1) = 1. For completeness, the bound t ≤ m+n+1 is reproved below as well.

## Notation

Let w be the vertex of the part of size 1, A the part of size m and B the part of size n. Degrees: d(w) = m+n, d(a) = n+1 for a ∈ A, d(b) = m+1 for b ∈ B. In an interval colouring, S(v) denotes the set of colours at v. It is an interval [L(v), L(v)+d(v)−1]. Write α_a = L(a) and β_b = L(b).

If c is an interval t-colouring, then so is c'(e) = t+1−c(e) (reversal).

## Step 1: t ≤ m+n+1, and normalising S(w)

Let c be an interval t-colouring with t > m+n, and let S(w) = [s, s+m+n−1].

*Both ends of [1,t] cannot lie outside S(w).* Suppose s > 1 and s+m+n−1 < t. Colour 1 is then on an edge a₁b₁ with a₁ ∈ A, b₁ ∈ B. Since 1 is the smallest colour, S(a₁) = [1, n+1] and S(b₁) = [1, m+1]. Likewise colour t is on an edge a₂b₂ with S(a₂) = [t−n, t] and S(b₂) = [t−m, t]. The edge a₂b₁ has a colour in S(a₂) ∩ S(b₁) = [t−n, t] ∩ [1, m+1], so t ≤ m+n+1. But then S(w) ⊆ [2, t−1] ⊆ [2, m+n], and that interval has only m+n−1 elements, a contradiction.

So, after a reversal if needed, S(w) = [1, m+n] and colour t > m+n lies on an edge a₂b₂ with S(a₂) = [t−n, t] and S(b₂) = [t−m, t]. The colour-1 edge at w goes to a vertex x with 1 ∈ S(x).
* If x ∈ A, then S(x) = [1, n+1]. The edge xb₂ needs a colour in [1, n+1] ∩ [t−m, t], so t ≤ m+n+1.
* If x ∈ B, then S(x) = [1, m+1]. The edge xa₂ needs a colour in [1, m+1] ∩ [t−n, t], so t ≤ m+n+1.

Hence t ≤ m+n+1. **From now on, suppose t = m+n+1 and (after reversal) S(w) = [1, m+n].** Then every A-interval has length n+1 inside [1, m+n+1], so α_a ∈ [1, m+1]. Likewise β_b ∈ [1, n+1].

## Step 2: exactly one a has α_a = m+1

Let A₁ = {a : α_a = m+1} (so S(a) = [m+1, T] with T = m+n+1) and B₁ = {b : β_b = n+1} (so S(b) = [n+1, T]). Colour T is not at w. A vertex has colour T exactly when its interval ends at T, that is, when it is in A₁ ∪ B₁. Each such vertex has exactly one T-edge, and that edge joins A to B. So the T-edges form a perfect matching between A₁ and B₁. Since T is used, |A₁| = |B₁| = k ≥ 1.

The colour-1 edge at w goes to some x with 1 ∈ S(x).
* If x ∈ A, then S(x) = [1, n+1]. Every edge from x to B₁ has a colour in [1, n+1] ∩ [n+1, T] = {n+1}. The colours at x are distinct, so |B₁| ≤ 1.
* If x ∈ B, then S(x) = [1, m+1]. Every edge from x to A₁ has colour m+1, so |A₁| ≤ 1.

Either way **k = 1**. (This is also in Khachatrian's thesis.)

## Step 3: a parity identity

**Lemma.** For any interval colouring of a graph G, in the polynomial ring GF(2)[z],

  Σ_v z^{L(v)} [d(v)] = 0,  where [d] = 1 + z + … + z^{d−1}.

*Proof.* Σ_v Σ_{c ∈ S(v)} z^c counts every edge e twice, once at each end, so it equals 2 Σ_e z^{c(e)}, which is 0 mod 2. And Σ_{c ∈ S(v)} z^c = z^{L(v)} [d(v)]. ∎

For K(1,m,n) with S(w) = [1, m+n], put A'(z) = Σ_a z^{α_a − 1} and B'(z) = Σ_b z^{β_b − 1}. Dividing by z gives

  (★) [m+n] + A'(z)·[n+1] + B'(z)·[m+1] = 0 in GF(2)[z].

When every interval lies in [1, m+n+1], deg A' ≤ m and deg B' ≤ n.

**Lemma (uniqueness mod 2).** Suppose gcd(m+1, n+1) = 1, and (A'₀, B'₀) and (A'₁, B'₁) both satisfy (★) with deg A' ≤ m and deg B' ≤ n. Then either (A'₁, B'₁) = (A'₀, B'₀), or A'₁ = A'₀ + [m+1] and B'₁ = B'₀ + [n+1].

*Proof.* The differences D_A, D_B satisfy D_A·[n+1] = D_B·[m+1] (the field has characteristic 2). Over any field, gcd(z^p − 1, z^q − 1) = z^{gcd(p,q)} − 1. Since gcd(m+1, n+1) = 1, gcd(z^{n+1}+1, z^{m+1}+1) = z+1, so [n+1] = (z^{n+1}+1)/(z+1) and [m+1] are coprime. Hence [m+1] divides D_A. Since deg D_A ≤ m = deg [m+1], D_A ∈ {0, [m+1]}, and then D_B = D_A·[n+1]/[m+1] ∈ {0, [n+1]}. ∎

## Step 4: conclusion

Assume gcd(m+1, n+1) = 1 and suppose an interval (m+n+1)-colouring c₁ exists, normalised as in Step 1. By Grzesik–Khachatrian Theorem 6 there is also an interval (m+n)-colouring c₀. In c₀, S(w) = [1, m+n] automatically, and α_a ≤ (m+n) − n = m for every a.

Both colourings give solutions of (★) with the degree bounds. Compare the coefficients of z^m in A':
* in c₀ it is #{a : α_a = m+1} = 0;
* in c₁ it is k mod 2 = 1, by Step 2.

So the two solutions differ, and by the uniqueness lemma A'₁ = A'₀ + [m+1] and B'₁ = B'₀ + [n+1]. Evaluate at z = 1 in GF(2). A'₁(1) and A'₀(1) both equal the number of vertices of A, which is m. So [m+1](1) = m+1 ≡ 0 (mod 2). In the same way, B'₁(1) = B'₀(1) = n gives n+1 ≡ 0 (mod 2). Then 2 divides gcd(m+1, n+1), a contradiction.

Hence t ≠ m+n+1. Together with t ≥ m+n, Step 1, and Grzesik–Khachatrian Theorems 6 and 7, this proves the Theorem. ∎

## Remarks

* The integer form of (★) is just the statement that each colour is used once at every vertex whose interval contains it. Those counting conditions alone do allow "top" vertices: for (m,n) = (2,4), A-starts (3,3) and B-starts (1,4,5,5) satisfy them. In every such solution, however, k is even, which Step 2 rules out. Step 2 is the only place where the structure of the colouring beyond counting is used.
* The parity identity in Step 3 holds for interval colourings of any graph. It may be useful for other span questions, for example W(K(l,m,n)).

## Computer checks (independent of the proof)

* `sat_check.py`: a SAT encoding of interval t-colourings of K(1,m,n) (CaDiCaL via PySAT). For the ten pairs below, with m ≤ 3, n ≤ 8 and m + 1, n + 1 coprime, it found that the only feasible t in [m+n, m+n+min(m,n)+1] is m+n: (1,2), (1,4), (1,6), (1,8), (2,3), (2,4), (2,6), (2,7), (3,4), (3,6). The pair (3,8) is left out, because it takes much longer.
* `count_check.py`: lists every pair of start multisets that meets the counting conditions with S(w) = [1, m+n] and a top vertex present, for all coprime m < n with m ≤ 5, n ≤ 10. In every case the number k of top vertices is 2, never 1, as Step 3 predicts.

## Lean check

`IntervalK1mn.lean` (Lean 4.36.0, Mathlib v4.36.0, about 1,100 lines) proves the whole theorem with nothing assumed. There is no `sorry`, and `#print axioms IntervalK1mn.conjecture2` lists only `propext`, `Classical.choice` and `Quot.sound`.

The statement is for an actual graph and an actual edge colouring:

* `K1 m n` is a Mathlib `SimpleGraph` on `Option (Fin m ⊕ Fin n)`. The vertex `none` is w, `some (inl i)` is a_i and `some (inr j)` is b_j, and two vertices are adjacent exactly when they lie in different parts.
* `IsIntervalColouring G c t`, for `c : G.edgeSet → ℕ`, says that every colour is in [1, t], every colour in [1, t] is used, two edges at the same vertex with the same colour are equal (proper), and the colours at each vertex have no gaps.
* `conjecture2 (hm : 1 ≤ m) (hn : 1 ≤ n) (t : ℕ) : (∃ c, IsIntervalColouring (K1 m n) c t) ↔ Nat.Coprime (m + 1) (n + 1) ∧ t = m + n`.
* `colourable_iff` derives Grzesik–Khachatrian's main theorem: K(1,m,n) is interval colourable if and only if gcd(m+1, n+1) = 1.

What is checked:

* Grzesik–Khachatrian Theorem 6 (`construction`): an explicit interval (m+n)-colouring. Edge a_i b_j gets colour i+j+1. With N = m+n+2 and κ(x) = x·(n+1)⁻¹ mod N, the edge w a_i gets i+n+1 when κ(i) < κ(m) and i otherwise, and w b_j gets j when 2 ≤ κ(j) ≤ κ(m)+1 and j+m+1 otherwise. This formula is our own, not the paper's description, but it gives a colouring of the same kind.
* Grzesik–Khachatrian Theorem 7 (`no_colouring`): no interval colouring when gcd(m+1, n+1) > 1.
* Steps 1 to 4 above (`span`): t ≥ m+n, the reversal, t ≤ m+n+1, exactly one a with α_a = m+1, the parity identity in GF(2)[z] (by double counting), coprimality of [m+1] and [n+1] (by the Euclidean algorithm), and the final degree and evaluation argument against the colouring from Theorem 6.
* The link between the graph statement and the colour data used in the proof (`toIsIC`, `ofIsIC`).

Assumed: nothing. By hand: nothing in the theorem. The computer checks above are separate from the Lean proof.
