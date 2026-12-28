# The weighted column sum rule for web mixing matrices

**AI-assisted proof (Claude)**

**Source.** E. Gardi, J. M. Smillie, C. D. White, *On the renormalization of multiparton webs*, arXiv:1108.1357, JHEP 09 (2011) 114, conjecture (5.1).

**Conjecture (now proved).** Let W be a web with n ≥ 2 connected pieces, R its web mixing matrix, and s(D) the number of ways in which the pieces of a diagram D can be shrunk to the origin one after the other (s(D) = 0 if this is impossible). Then, for every diagram E of W,

> Σ_D s(D) R(D,E) = 0.

**Result.** The rule holds for every web. More is true: s is a common left eigenvector of the matrices from which R is built (theorem below). The case n = 1 has to be left out, since there R = (1) and s = 1.

**Background.** Webs are groups of Feynman diagrams that appear together in the exponent of scattering amplitudes with soft gluons. Members of a web differ only in the order in which gluons attach to the Wilson lines. The matrix R decides which combinations of colour and kinematic factors survive. The rule expresses the cancellation of the leading divergences. The 2011 paper derived it from renormalisation for webs made of single gluons, checked it in many examples, and conjectured it for all webs. This is a mathematical statement from physics, about matrices defined by finite counting.

## Definitions

A web has a finite set V of attachments. Each attachment v lies on a Wilson line and belongs to one of n connected pieces. A diagram D is a choice of order, from the origin outwards, of the attachments on each line.

- **s(D)** is the number of total orders p of the pieces such that, whenever two different pieces meet on a line, every attachment of the earlier piece is closer to the origin. This is the paper's s(D): the diagram is maximally reducible exactly when at least one such order exists, and then these orders are the possible shrinking sequences (the linear extensions of its poset, as in arXiv:1310.3127, Section 6.1). Otherwise the count is 0, as the paper requires.
- **Reconstruction.** Given a colouring c of the pieces by colours 1, …, k, rec(D, c) is the diagram in which, on each line, attachments are sorted by colour, and those of equal colour keep their order from D.
- **f(D,E,k)** is the number of colourings of D that use all k colours and have rec(D, c) = E.
- **R(D,E) = Σ_{k=1}^{n} ((−1)^{k−1}/k) f(D,E,k).** This is the closed formula for the mixing matrix used by Dukes, Gardi, Steingrímsson and White (arXiv:1301.6576).

## Theorem

Let surj(n,k) be the number of maps from n pieces onto k colours. For every web, every k and every diagram E,

> Σ_D s(D) f(D,E,k) = surj(n,k) · s(E).

**Proof.** The left side counts triples (D, p, c) where p is a shrinking order for D, c is onto, and rec(D, c) = E. For an order p and a colouring c, let lex(c, p) be the order of the pieces that compares colours first and uses p to break ties.

*Step 1. D is determined by (p, c), and the condition becomes a condition on lex(c, p).* If p is a shrinking order for D and rec(D, c) = E, then different pieces are ordered in D by p. Two attachments of the same piece have the same colour, so they are ordered in D as in E. So D is the diagram that stacks the pieces in the order p and keeps the inner order of each piece from E. Also lex(c, p) is a shrinking order for E. Conversely, if lex(c, p) is a shrinking order for E, then this stacked D has p as a shrinking order, and rec(D, c) = E.

So the left side is the number of pairs (p, c), with c onto, such that lex(c, p) is a shrinking order for E.

*Step 2. Every order is hit equally often.* For an order q, let T(q) be the number of pairs (p, c), with c onto, such that lex(c, p) = q. Renaming the pieces by a permutation e turns lex(c, p) into the renamed order, so T(q) does not change when q is renamed. Any two total orders differ by a renaming, so T is constant. Summing over all n! orders q gives n! · T = n! · surj(n,k), so T = surj(n,k).

The pairs in Step 1 therefore number surj(n,k) for each of the s(E) shrinking orders of E. ∎

**Corollary (the conjecture).** Σ_D s(D) R(D,E) = s(E) · Σ_{k=1}^{n} ((−1)^{k−1}/k) surj(n,k), and the last sum is 0 for n ≥ 2. To see this, write surj(n,k) = k! S(n,k) with S the Stirling numbers of the second kind. As S(n,k) = k S(n−1,k) + S(n−1,k−1), the k-th term is a_k − a_{k−1} with a_k = (−1)^{k−1} k! S(n−1,k). The sum telescopes to a_n − a_0 = 0, because S(n−1,n) = 0 and S(n−1,0) = 0. ∎

**Identical gluons.** In a web, two gluons that join the same lines are not distinguished. Let G be the group of relabellings that keep the lines and carry pieces to pieces; the diagrams of the web are the orbits of G on labelled diagrams. A relabelling that fixes a diagram fixes every attachment, because it preserves a finite total order on each line. So every orbit has exactly |G| members. The unlabelled R(D,E) is the sum of the labelled R(D,E′) over the labellings E′ of E, and s does not depend on the labelling. The labelled rule, summed over the labellings of E, is therefore |G| times the unlabelled one.

## Lean

`lean/WebMixing.lean` (Lean 4.36.0, Mathlib v4.36.0) proves all of this with nothing assumed. Only the standard axioms propext, Classical.choice and Quot.sound are used.

- `Diagram`, `Order`, `Shrinks`, `s`, `recon`, `f`, `R`: the definitions above.
- `sum_s_mul_f`: the theorem.
- `weighted_column_sum`: the sum rule with labelled pieces.
- `weighted_column_sum_unlabelled`: the sum rule for webs in which identical pieces are not distinguished. The sum runs over orbits. `s_relabel` and `R'_relabel` show that each term does not depend on the chosen labelling.

Lean starts from the combinatorial formula for R. It does not derive that formula from quantum field theory.

`check.py` tests both identities exactly on 14 webs, including webs with three-gluon vertices, gluons with both ends on one line, and identical gluons. All hold (`check_output.txt`).

## Earlier work

- Gardi, Smillie and White (arXiv:1108.1357) stated the conjecture, and explained it by renormalisation for webs of single-gluon exchanges.
- Dukes, Gardi, McAslan, Scott and White, *Webs and posets* (arXiv:1310.3127), Section 6, proved it for the webs (1, 1, …, 1, n), and for the webs (1, 2, …, 2, 1) with an even number of gluons. They wrote that "a full combinatorial proof for arbitrary webs remains elusive". The reading of s(D) as the number of linear extensions of a poset is theirs.
- Erdoğan and Sterman (arXiv:1411.4588) discuss the cancellation of the matching subdivergences in coordinate space.
- Agarwal, Pal, Srivastav, Tripathi and coauthors still call the rule a conjecture, checked case by case, in arXiv:2102.03598, 2204.05936, 2212.06610, 2305.17452, 2411.07872 and 2503.22376 (June 2025).
- Brandhuber and coauthors (arXiv:2609.40291) relate the mixing matrices to posets and the Magnus expansion, and mention only that they are idempotent. A public Lean file by Google DeepMind (formal-papers-2026) covers that relation, not the sum rule.
- Gardi's review (arXiv:1401.0139) says the property "has not yet been proven in general". Laenen, Larsen and Rietkerk (arXiv:1505.02555) state it and trace it to the renormalisation of webs. The 2021 review by Agarwal, Magnea, Signorile-Signorile and Tripathi (arXiv:2112.07099, eq. (5.92)) lists it as a "(conjectured) column sum rule", as a needed ingredient for the cancellation of subdivergences, whose all-order proof it calls "still lacking".
- *Multiple Soft-Gluon Emission in QCD: Non-Abelian Exponentiation at Tree Level* (arXiv:2612.24704, December 2026), Appendix D.1, notes that every row and every column of the matrix of the first Eulerian idempotent sums to zero. That is the special case in which all the gluons attach to one common line and each has a line of its own at the other end, so that s(D) = 1 for every diagram.
- White, *New web mixing matrices from posets* (arXiv:2612.15126, December 2026) computes more matrices and does not mention a proof.

We found no earlier proof. The search covered GitHub issues, READMEs and code, DataCite and Zenodo records, web search, the lists of papers that OpenAlex gives as citing the 2011 and 2013 papers, and the text of about 170 related papers. Two theses, by Harley and by Almelid, could be read only in part. A thesis on webs from unitarity cuts and a 2025 article on the building blocks of exponentiated colour factors (doi 10.1140/epjs/s11734-025-02001-3) were not read.
