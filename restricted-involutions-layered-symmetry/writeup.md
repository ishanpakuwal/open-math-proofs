# Involutions avoiding 3412 and a layered pattern: symmetry in the layer sizes (Egge, Conjecture 6.10)

**AI-assisted proof (Claude)**

**Status: proved.** For all m ≥ 1 and all l_1, …, l_m ≥ 1, the generating function F_{[l_1,…,l_m]}(x) is symmetric in l_1, …, l_m. The proof is a transfer-matrix argument whose matrices commute for a structural reason. As a by-product it gives an explicit formula for F_{[l_1,…,l_m]}.

## The question

E. S. Egge, *Restricted 3412-avoiding involutions: continued fractions, Chebyshev polynomials and enumerations*, arXiv:math/0307050 (2003). The journal version was not read. The conjecture appears as Conjecture 6.10 and is also stated in the introduction.

I_n(3412, π) is the set of involutions of length n avoiding 3412 and π, and F_π(x) = Σ_n |I_n(3412, π)| x^n. The layered permutation [l_1, …, l_m] is

l_1 ⋯ 1, (l_1 + l_2) ⋯ (l_1 + 1), …,

that is, δ_{l_1} ⊕ δ_{l_2} ⊕ ⋯ ⊕ δ_{l_m}, where δ_l = l(l−1)⋯1 and ⊕ is the direct sum.

**Conjecture 6.10 (Egge).** For all m ≥ 1 and l_1, …, l_m ≥ 1, F_{[l_1,…,l_m]}(x) is symmetric in l_1, …, l_m.

Egge proved m = 2 (Theorem 6.8, F_{[k,l]} = F_{δ_{k+l}}) and checked m ≤ 4 with l_i ≤ 20, and m = 5 with l_i ≤ 11.

## Step 1: 3412-avoiding involutions as plane forests

By Egge's Proposition 2.8, every π ∈ I(3412) is uniquely a direct sum π = C_1 ⊕ ⋯ ⊕ C_r of components. Each component is either a fixed point 1 (a *leaf*) or a block A(σ) = (|σ|+2) σ^{+1} 1 with σ ∈ I(3412) (an *arc*, with child forest σ). So I(3412) is in bijection with plane forests whose nodes are leaves and arcs, and hence with Motzkin paths: a leaf is a flat step, and an arc is U (child path) D. The size of a leaf is 1 and the size of an arc is 2 plus the size of its children.

Define the *capacity* of a node: cap(leaf) = 1 and cap(A(σ)) = 2 + max(cap of the roots of σ), with max ∅ = 0.

**Lemma 1.** dec(π), the length of a longest decreasing subsequence, is the maximum capacity of a root of the forest of π.

*Proof.* A decreasing sequence, being ⊕-indecomposable, lies in one component. In A(σ) the first entry is the maximum and the last entry is the minimum, so dec(A(σ)) = 2 + dec(σ). ∎

**Lemma 2.** π contains [l_1, …, l_m] if and only if the forest of π has nodes u_1, …, u_m, pairwise non-nested and in left-to-right order, with cap(u_i) ≥ l_i.

*Proof.* We use induction on |π|. Since each δ_{l_i} is ⊕-indecomposable, an occurrence of δ_{l_1} ⊕ ⋯ ⊕ δ_{l_m} in C_1 ⊕ ⋯ ⊕ C_r splits the blocks into consecutive groups, each group lying in one component, with the groups in component order.

- **A group with one block δ_l lies in C.** This happens exactly when dec(C) ≥ l. Take u = the root of C.
- **A group with two or more blocks lies in C = A(σ).** The occurrence cannot use the first entry of A(σ): an occurrence that used it would start with it, and it is the maximum of A(σ), whereas the first entry of a layered pattern with at least two blocks is not its maximum. Symmetrically, the occurrence cannot use the last entry 1. So the group lies in σ^{+1}, and induction gives the nodes inside σ.

Conversely, group the nodes u_i by top-level component.

- **A component containing a single u_i.** Its root has capacity at least cap(u_i), because capacity increases toward the root. Lemma 1 then gives δ_{l_i} in that component.
- **A component containing at least two u_i.** These nodes are proper descendants of the root, since they are non-nested. Induction gives the group inside σ, and hence inside A(σ).

The direct sum of the groups is an occurrence of [l_1, …, l_m]. ∎

## Step 2: greedy scanning and a telescoping formula

Read the Motzkin path from left to right. Within a stretch of the path, call an arc *live* if it opened in that stretch. Scan for nodes of capacity at least l_1: a flat step if l_1 = 1, or the closing D of a live arc whose capacity is at least l_1. Take the first one, u_1. Then restart from that point, now counting only arcs opened after it, and look for capacity at least l_2; and so on.

By the usual exchange argument, this greedy scan finds u_1, …, u_m exactly when nodes as in Lemma 2 exist. The reason is that the greedy u_1 ends no later than any admissible u_1. Arcs still open at a cut point are ancestors of the node just found, so they may not be used again. This is why only live arcs count after a cut.

For l ≥ 1 and heights h, h′ ≥ 0, let Q(l)_{h,h′} be the generating function, by length, of path stretches that:

- start at height h,
- end at height h′ at the first completion of a live node of capacity at least l, and
- never go below 0.

Let W_h be the generating function of all paths from height h down to 0 that stay at or above 0, and let R(l)_h be the same for paths with no such completion. Splitting at the first completion gives W = R(l) + Q(l) W. Splitting a Motzkin path according to how many of u_1, …, u_m the greedy scan finds then gives

F_{[l_1,…,l_m]} = Σ_{j=0}^{m−1} [Q(l_1)⋯Q(l_j)(W − Q(l_{j+1})W)]_0 = W_0 − [Q(l_1) Q(l_2) ⋯ Q(l_m) W]_0.  (★)

**So the conjecture follows once the operators Q(l) commute.**

## Step 3: the operators Q(l) commute

Let E_l(x) be the generating function of Motzkin excursions all of whose components have capacity less than l. With half-integer heights, where a flat step at height y counts as y + ½, these are the excursions whose extended maximum height is below l/2. So:

- for l = 2r, E_l is the generating function of Motzkin paths of height at most r − 1;
- for l = 2r + 1, it is that of paths of height at most r with no flat step at height r;
- E_1 = 1, and E_l = 0 for l ≤ 0.

Let e_l = x E_l. Let c_1 = x + x², and c_l = x²(E_l − E_{l−2}) for l ≥ 2.

**Lemma 3.** Q(l)\_{h,h′} = c\_l E\_l Σ\_{g=0}^{min(h,h′)} e\_l^{(h−g)+(h′−g)}.

*Proof.* Look at the stretch up to the moment t_0 when the completing arc opens, or the completing flat step occurs if l = 1. Let g be the lowest level reached before t_0.

- **Descent.** Before reaching g, the path alternates complete live excursions, each of which closes, with D-steps that close arcs opened before the stretch. Every live arc that closes before the end has capacity below l, so each excursion block is counted by E_l. This part contributes E_l (x E_l)^{h−g}.
- **Climb.** From g the path climbs to h′ through arcs that are still open at t_0, with E_l blocks in between. This contributes (x E_l)^{h′−g}.
- **Completion.** Finally comes the completing node. For l ≥ 2 it is an arc whose interior is an E_l excursion of capacity at least l − 2, contributing x²(E_l − E_{l−2}). For l = 1 it is a flat step (x) or an empty arc (x²).

The level g, and hence the decomposition, is unique. ∎

In matrix form, with S the shift S_{h,h−1} = 1 on indices h ≥ 0,

Q(l) = c_l E_l · L(e_l) U(e_l), where L(e) = (I − eS)^{−1} has entries L(e)_{h,g} = e^{h−g} for g ≤ h, and U(e) = (I − eSᵀ)^{−1}.

Since SᵀS = I on the half-line (every index g ≥ 0 has a successor g + 1),

(L(e)U(e))^{−1} = (I − eSᵀ)(I − eS) = (1 + e²) I − e (S + Sᵀ).

For different e these inverses are polynomials in the single operator S + Sᵀ, so they commute. Hence the L(e)U(e) commute, and so do the Q(l). The entries are formal power series in x, every series involved has positive x-adic valuation off the diagonal (e has valuation 1), and S + Sᵀ is banded, so all products and inverses are well defined. By (★), F_{[l_1,…,l_m]} is invariant under every permutation of (l_1, …, l_m). ∎

The boundary at height 0 is the only subtle point. Commutation works because SᵀS = I exactly; SSᵀ is not the identity, since its (0,0) entry is 0.

## By-product: an explicit formula

F_{[l_1,…,l_m]}(x) = W_0 − [ ∏_{i=1}^m c_{l_i} E_{l_i} K(e_{l_i}) · W ]_0, where K(e) = ((1+e²)I − e(S+Sᵀ))^{−1}.

W_0 = M(x) is the Motzkin generating function, and E_l is a ratio of Chebyshev-type polynomials, which matches the Chebyshev expressions in Egge's paper.

## Checks

- formula_vs_bruteforce.py evaluates the formula of Lemma 3 and (★) with truncated matrices. It compares the result with a direct count of I_n(3412, [l_1,…,l_m]) for n ≤ 9, for 18 sequences including (1,2,3), (3,1,2), (2,3,1), (1,3,2), (3,3,1) and (1,1,1,2). All agree (formula_vs_bruteforce_output.txt). This tests Lemma 2, the greedy decomposition and Lemma 3 together.
- symmetry_bruteforce.py checks the symmetry directly by brute force for all 37 multisets of layer sizes with total at most 7 and at least two parts, for n ≤ 10. No asymmetry was found (symmetry_bruteforce_output.txt).

## Earlier claims

**Claimed earlier, twice.** [AIOvernight/egge-mansour-summand-symmetry](https://github.com/AIOvernight/egge-mansour-summand-symmetry) (20 October 2026) states a complete Lean proof of a more general theorem: the number of 3412-avoiding involutions of each length and number of 2-cycles that avoid a direct sum does not change when the summands are reordered, for any indecomposable summands, not only decreasing ones. Its README names this conjecture as a consequence. It also mentions a conference abstract of March 2026 by Burstein and Egge announcing a proof for ordinary permutations. [MathNotSlop](https://github.com/alexlegeartis/MathNotSlop/tree/main/results/combinatorics/egge-mansour-layered-symmetry) (22 December 2026) gives a written proof of this conjecture and of the version refined by 2-cycles, by polynomial interpolation. We read the README of the first and the written proof of the second. We did not check either proof in detail. The proof here was found separately and is checked in Lean.

Searched: GitHub code search, Zenodo, the 10m-u open-problems catalog, the kolinhuang0427 README, and web searches. The follow-ups by Egge–Mansour (arXiv:math/0401217), Mansour (math/0401218) and Barnabei–Bonetti–Silimbani (arXiv:0812.0463) do not settle it. These searches missed the two write-ups above.

## Lean check

EggeInvolutions.lean (Lean 4.36.0, Mathlib v4.36.0) compiles with no `sorry` and only the standard axioms (propext, Classical.choice, Quot.sound). The main theorem `Egge.conjecture_6_10` says: for every n, all layer sizes l_1, …, l_m ≥ 1 and every rearrangement of them, the number of involutions in S_n that avoid 3412 and [l_1, …, l_m] does not change. That is the coefficientwise form of the symmetry of F_{[l_1,…,l_m]}(x). Pattern containment is the usual one. 3412 and the layered permutation δ_{l_1} ⊕ ⋯ ⊕ δ_{l_m} are written out explicitly.

Checked in Lean, nothing assumed:
- Step 1. Proposition 2.8: every 3412-avoiding involution is the involution of a unique forest of leaves and arcs, and every such forest gives a 3412-avoiding involution. Lemma 1 and Lemma 2 (the layered permutation is contained if and only if the forest has non-nested nodes, left to right, with capacities at least l_1, …, l_m).
- The symmetry, by a shorter route than Steps 2–3 of the text. Let V_L(h) be the generating function of lists of h + 1 forests whose concatenation contains L. Split the first forest at its first root of capacity at least l_1. This gives V_L(h) = E·V_L(h−1) + u(h) and u(h) = c·E·V_{L'}(h) + x²E·u(h+1), where E counts forests with all capacities below l_1, c counts nodes of capacity at least l_1 whose children are in E, and L = l_1 :: L'. Hence the banded operator A_e g(h) = (1+e²) g(h) − e(g(h+1) + g(h−1)), with e = xE and f(h) = x^h V(h), satisfies A_e f_L = cE·f_{L'}. These operators commute and are injective, which gives invariance under every rearrangement. No greedy scan, no paths and no infinite matrices are needed. The closed forms of Lemma 3 and E_l are not used.

No error was found in the hand proof. Not in Lean: the explicit formula (by-product) and the computer checks.
