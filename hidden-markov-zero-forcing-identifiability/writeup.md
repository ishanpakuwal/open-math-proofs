# Burgarth's two hidden-Markov identifiability conjectures: the directed-cycle one is false, the penta-sun one is true

**AI-assisted proof (Claude)**

## Source

D. K. Burgarth, *Identifying combinatorially symmetric Hidden Markov Models*, Electronic Journal of Linear Algebra 34 (2018) 393–398, DOI 10.13001/1081-3810.3651; [arXiv:1709.02932](https://arxiv.org/abs/1709.02932). All references below are to Section 4 of the arXiv version.

**Setting.** We have a finite discrete-time Markov chain with transition matrix P, which is row stochastic. We observe it only on a set A of states. By Lemma 1, the observations give exactly the numbers (Pⁿ)ᵢⱼ for all i, j ∈ A and all n ≥ 0. The chain is *identified* from A if any two chains with the same zero pattern and the same observations are equal. Burgarth's main theorem says that if the chain is combinatorially symmetric and A is a zero forcing set of its graph, then the chain is identified.

Section 4 contains two conjectures:

1. **Directed cycle.** The chain moves on the directed cycle i → i+1, with self-loops. Burgarth writes: "We conjecture that the minimum number of vertices to be observed is actually S − 1."
2. **Penta-sun.** For the penta-sun H₅ (zero forcing number 3, maximum nullity 2): "We conjecture that the corresponding Markov chain can be uniquely identified using nodes {9, 10}." He gives only evidence for this: a reduction to 8 polynomial equations, and exact checks on 10,000 random chains.

## Results

**Theorem 1 (directed cycle; the conjecture is false for every S ≥ 4).** Let S ≥ 3. Observing A identifies every chain on the directed cycle if and only if no two cyclically consecutive states are both hidden. Two consequences follow:

- Every identifying set has |A| ≥ S/2.
- For S ≥ 4, the S − 2 states left after hiding states 1 and 3 identify every chain.

So the true minimum is ⌈S/2⌉, not S − 1. The two agree only when S = 2 or S = 3.

**Theorem 2 (penta-sun; the conjecture is true).** Take any row-stochastic P whose off-diagonal pattern is the graph H₅ and whose edge entries are positive in both directions; the diagonal is arbitrary. Observing only the two leaves 9 and 10 identifies P uniquely. This holds for every such chain, not just for generic ones.

Theorem 2 also answers Burgarth's other question, whether a combinatorially symmetric chain can be identified from fewer states than its zero forcing number: yes, since H₅ needs only 2 observed states while its zero forcing number is 3.

## Proofs

### Theorem 1

Write dᵢ = Pᵢᵢ. Row stochasticity gives Pᵢ,ᵢ₊₁ = 1 − dᵢ > 0.

**Identifying direction.** Suppose every hidden state h has both neighbours h − 1 and h + 1 observed.

- For an observed state a, the case n = 1 gives d\_a.
- For a hidden state h, the case n = 2 at the entry (h − 1, h + 1) gives (P²)\_{h−1,h+1} = (1 − d\_{h−1})(1 − d\_h). We already know d\_{h−1}, and the factor 1 − d\_{h−1} is nonzero, so this determines d\_h.

**Non-identifying direction.** Suppose two consecutive states h and h + 1 are both hidden. Take the chain P with diagonal entries 1/3 at h, 2/3 at h + 1 and 1/2 elsewhere, and let Q be the same chain with the two hidden diagonal entries swapped. Let T be the identity matrix except in row h + 1, where T(h+1, h) = −1 and T(h+1, h+1) = 2. Then:

- QT = TP, so QⁿT = TPⁿ for every n.
- T agrees with the identity on the rows and columns of A.

Hence (Qⁿ)\_{ab} = (Pⁿ)\_{ab} for all a, b ∈ A, although P ≠ Q.

**Counting bound.** If A identifies, then h ↦ h + 1 maps the hidden states injectively into A, so S − |A| ≤ |A|.

**Attaining ⌈S/2⌉ (by hand, not in Lean).** Observe the even-numbered states, and also state S − 1 when S is odd.

### Theorem 2

Number the states as in Burgarth's Figure 1. The pentagon is 2–3–4–8–7, and the leaves are 1 (on 2), 6 (on 3), 5 (on 4), 9 (on 7) and 10 (on 8).

**Step 1 (Burgarth's Lemma 2, used four times).** The observations on {9,10} determine those on A′ = {2, 4, 7, 8, 9, 10}. The hidden states are then 1, 3, 5 and 6. Among hidden states the only edge is 3–6.

**Step 2 (first-return kernels).** Let E be the projection onto A′ and F = I − E. Define K\_m = E P F (F P F)^m F P E. Splitting each path at its first step and at its first return to A′ gives

E Pⁿ⁺² E = (EPE)(EPⁿ⁺¹E) + Σ\_{m=0}^{n} K\_m (E P^{n−m} E).

By strong induction, the observations therefore determine every K\_m. Write B for the hidden 2 × 2 block on {3, 6} and c\_m = (B^m)₃₃. Since FPF is block diagonal, three entries of K\_m are:

- K\_m(2,4) = P₂₃ P₃₄ c\_m,
- K\_m(2,2) = P₂₁ P₁₂ P₁₁^m + P₂₃ P₃₂ c\_m,
- K\_m(4,4) = P₄₅ P₅₄ P₅₅^m + P₄₃ P₃₄ c\_m.

**Step 3 (the block {3, 6}).** Let x = P₃₆P₆₃ > 0. Then c₀ = 1, c₁ = P₃₃, c₂ = P₃₃² + x and c₃ = P₃₃³ + 2P₃₃x + xP₆₆. Hence the entries K\_m(2,4) for m = 0, …, 3 determine P₂₃P₃₄, P₃₃, x and P₆₆. Row stochasticity then gives P₆₃ = 1 − P₆₆ and P₃₆ = x/P₆₃.

**Step 4 (the key uniqueness lemma).** Suppose a p^m + b c\_m = a′ p′^m + b′ c\_m for m = 0, …, 3, with a, a′ > 0. Then a = a′, p = p′ and b = b′.

*Proof.* Let q be the characteristic polynomial of B. Applying the recurrence of c\_m to the four equations removes b, giving a q(p)(p − p′) = 0. There are two cases.

- \*p = p′.\* The equations for m = 0, 1, 2 force b = b′, since x > 0.
- \*q(p) = 0.\* Then q(p′) = 0 as well. If p ≠ p′, the two numbers are the two eigenvalues of B, so (p − P₃₃)(p′ − P₃₃) = q(P₃₃) = −x < 0: the eigenvalues interlace the corner entry P₃₃. But the equations for m = 0 and m = 1 give a(p − P₃₃) = a′(p′ − P₃₃), and the left and right sides would then have opposite signs. This is impossible.

The positivity of a and a′ is essential. This is presumably why Burgarth's equations looked as if they had several solutions, of which only one is feasible.

**Step 5 (reading off the entries).** Step 4 applied to K(2,2) and to K(4,4) gives P₂₁P₁₂, P₁₁, P₂₃P₃₂, P₄₅P₅₄, P₅₅ and P₄₃P₃₄. Row 3 gives P₃₂ + P₃₄ = u, a known positive number. Then:

- P₂₃ = (P₂₃P₃₂ + P₂₃P₃₄)/u,
- this gives P₃₂ and P₃₄, and from P₄₃P₃₄ also P₄₃,
- rows 2, 1, 4 and 5 give the remaining entries.

## Lean

The file is [lean/BurgarthHMM.lean](lean/BurgarthHMM.lean): 784 lines, Lean 4.36.0 with Mathlib. It has no sorry and no native\_decide. `#print axioms` lists only propext, Classical.choice and Quot.sound.

What the formal statements cover:

- **Chains.** P is a real matrix that is row stochastic, zero off the pattern and positive on every edge. The observations on A are `SameData A P Q`: (Pⁿ)ᵢⱼ = (Qⁿ)ᵢⱼ for all n and all i, j ∈ A.
- **Directed cycle (Theorem 1):**
  - `HMMCycle.identifies_iff` is the exact criterion, for S ≥ 3;
  - `HMMCycle.conjecture_false` gives, for S ≥ 4, a set of S − 2 states that identifies every chain;
  - `HMMCycle.card_bound` gives S ≤ 2|A|.
- **Penta-sun (Theorem 2):** `PentaSun.identifiable`. States are numbered 0–9 (Burgarth's state s is our s − 1), and the observed set {8, 9} is Burgarth's {9, 10}.
- **General lemmas:** `HMMGen.lemma2` (Burgarth's Lemma 2), `HMMGen.first_return`, `HMMGen.K_eq` and `PentaSun.decomp_unique`.
- **Not in Lean:** the construction showing that ⌈S/2⌉ observed states suffice.

## Checks

[scripts/check.py](scripts/check.py) (numpy) checks four things numerically:

- the swap example gives identical observations;
- swapping diagonal entries at two non-adjacent hidden states changes the observations;
- the hidden diagonal entries are recovered from K₀ and K₁;
- for a random H₅ chain, the reconstruction of P₃₃, P₆₆ and P₃₆P₆₃ from K(2,4) matches the true values.

## Earlier work and claims search

No earlier proof or refutation was found. The search covered:

- a code search for the arXiv id;
- issue searches;
- README searches by id, author and topic;
- indexes of AI-written preprints and results;
- DataCite (Zenodo);
- catalogues of AI-written solutions to listed open problems;
- all five works citing the journal version, among them N. Kamčev's thesis (ETH 2018) and its zero forcing papers, which do not treat these questions.

Notes on related work:

- **cct1123/markov-thermodynamic-identifiability** cites Burgarth's zero-forcing theorem as prior art, but it does not treat the Section 4 conjectures.
- **Related settings.** Recovering a realization from a transfer function, the device used in Step 2, is standard in the identifiability of linear compartmental models and of networked systems. One example is van Waarde, Tesi and Camlibel, arXiv:1803.05247, which studies a different setting: symmetric state matrices with excited and measured nodes.

**Not read:** the published ELA version; the arXiv version was used.
