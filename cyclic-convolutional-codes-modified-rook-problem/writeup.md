# The modified rook problem of Gluesing-Luerssen and Tsang is solvable: it is Hall's 1952 theorem

**AI-assisted proof (Claude)**

## The question

H. Gluesing-Luerssen and F.-L. Tsang, *A matrix ring description for cyclic convolutional codes*, arXiv 0708.1343 (2007); Advances in Mathematics of Communications 2(1) (2008) 55–81.

The paper reduces the existence of σ-cyclic convolutional codes with prescribed Forney indices to a combinatorial question (Problem 4.5, "Modified Rook Problem"). Let D̂ be the n × n matrix with entries D̂\_ab = b − a mod n (eqs. (4.2), (4.3)). Given r₁, …, r\_k in {0, …, n − 1}, not necessarily distinct, can one find the r\_l in D̂ in pairwise different rows and pairwise different columns? That is, are there distinct i₁, …, i\_k and distinct j₁, …, j\_k with D̂\_{i\_l j\_l} = r\_l?

The authors write that they are "not able to provide a proof of the solvability for general numbers", express their "strong belief that the problem can be solved for all given data r₁, …, r\_{n−1}", report a Maple check for all n ≤ 10, and prove the cases k ≤ (n+1)/2 (Theorem 4.10) and at most two distinct residues (Theorem 4.11). The journal abstract still says: "It is our strong belief that the rook problem is always solvable, and we present solutions in particular cases." By their Theorem 4.8, solvability for all r₁, …, r\_{n−1} gives a k-dimensional σ-CCC in F[z]ⁿ for every 1 ≤ k ≤ n − 1 and every list of Forney indices ν₁, …, ν\_k.

## The answer

**Theorem.** Problem 4.5 is solvable if and only if k ≤ n − 1, or k = n and r₁ + ⋯ + r\_n ≡ 0 (mod n). In particular it is solvable for every r₁, …, r\_{n−1}, as the authors believed, and so (by their Theorem 4.8) σ-CCCs exist for every dimension 1 ≤ k ≤ n − 1 and every list of Forney indices.

Since D̂\_ab = b − a in ℤ/n, the problem asks for distinct i\_l with i\_l + r\_l also distinct. This is a classical theorem:

**Hall (1952).** Let G be a finite abelian group of order n and a₁, …, a\_n ∈ G with a₁ + ⋯ + a\_n = 0. Then there are enumerations b₁, …, b\_n and c₁, …, c\_n of G with c\_l − b\_l = a\_l for all l. (M. Hall Jr., *A combinatorial problem on abelian groups*, Proc. Amer. Math. Soc. 3 (1952) 584–587; it settled a conjecture of G. Cramer.)

For k ≤ n − 1, pad r₁, …, r\_k with zeros to n − 1 terms, add r\_n = −(r₁ + ⋯ + r\_{n−1}), apply Hall's theorem and keep the first k pairs. For k = n the sum condition is necessary because Σ j\_l − Σ i\_l = 0 when both are permutations, and sufficient by Hall. For k > n there are not enough rows.

So the open problem is a restatement of a 1952 theorem. We found no paper that points this out: not the arXiv or journal versions (journal abstract read; full journal text not read), and none of the 23 works citing the journal version (titles checked through OpenAlex). The case k ≤ (n+1)/2 proved in the paper's Theorem 4.10 is also the case Kézdy and Snevily proved for the related Snevily conjecture.

## The proof of Hall's theorem used

We prove the form with |G| − 1 terms: every a₁, …, a\_{m} (m = |G| − 1) has injective i with i\_l + a\_l injective. Starting from all a\_l = 0 (any injection), change one entry at a time. The exchange step: given a realization i of a, an index u and a new value ρ for a\_u, let w be the point not in the range of i, v the value not in the range of i + a, c\_u = i\_u + a\_u and K = ρ + w + i\_u. Define the bijection H⁻¹ of G sending v to i\_u, c\_u to w, and any other value y to the point i\_l with i\_l + a\_l = y; put φ(p) = H⁻¹(K − p). Follow q₀ = i\_u, q\_{t+1} = φ(q\_t) until the first M ≥ 1 with q\_M ∈ {i\_u, w} (it exists because φ is a permutation of a finite set). The points q₁, …, q\_{M−1} are distinct and are points of indices other than u. The new realization moves each chain index from q\_t to q\_{t−1} and puts u at w; then the chain indices take the values K − q\_t, u takes K − i\_u, and K − q\_{M−1} lies in {v, c\_u}, so all values stay distinct. This is Hall's alternating argument written as an orbit of one permutation. The case of |G| terms then follows by a sum argument.

## Lean

`HallRook.lean` (464 lines, Lean 4 with Mathlib, sha256 e2389c8ca77c89cf08148cf0fe4c93782cce1d32ee8e8a221763acbfc3970b62) proves everything above with no `sorry`; `#print axioms` shows only propext, Classical.choice and Quot.sound. It compiles in a few seconds.

- `HallRook.change`: the exchange step, for any finite abelian group.
- `HallRook.realizable_all`: |G| − 1 terms are always realizable.
- `HallRook.realizable_of_lt`: fewer than |G| terms are always realizable.
- `HallRook.realizable_full_iff`: Hall's theorem, |G| terms are realizable iff they sum to 0.
- `HallRook.Dhat` is the paper's matrix, `Dhat n a b = if a ≤ b then b − a else n + b − a` with rows and columns numbered 0, …, n − 1 (the paper uses 1, …, n; only differences matter).
- `HallRook.modified_rook`: for r\_l < n, Problem 4.5 is solvable iff k < n, or k = n and (Σ r\_l) mod n = 0.
- `HallRook.modified_rook_le`: the case the paper needs, every k ≤ n − 1.

The step from the rook problem to codes (the paper's Theorem 4.8) is the authors' result and is not formalized. Mathlib and Google DeepMind's formal-papers library (its complete-mapping and zero-sum files) contain no proof of Hall's 1952 theorem. The Lean 4 repository [mathdiscoveries/ryser-latin-transversals](https://github.com/mathdiscoveries/ryser-latin-transversals) cites Hall's paper but, as its README says, formalizes only the necessity direction, not Hall's sufficiency theorem. We found no other formal proof (Lean, Isabelle or Coq).

`chain_simulation.py` ran the exchange chain on 20,000 random instances for each n ≤ 13; it always finished within n − 2 steps.

## Earlier claims

Searched: GitHub issues, code and READMEs (arXiv id, author names, "modified rook problem", "cyclic convolutional", "Forney indices"); indexes of AI-written preprints and results; DataCite; OpenAlex title search; the 23 OpenAlex citers of the journal version; Gómez-Torrecillas and Sánchez-Hernández arXiv 2507.05022. Nothing treats this problem. Not read: Tsang's 2008 dissertation "Skew rings, convolutional codes and discrete systems", the full journal text, and S. Szabo's 2009 Ohio University thesis (it cites the paper).

The open problem is a restatement of M. Hall's 1952 theorem. What is new here is noticing this, plus the Lean proof. Hall's theorem itself is classical.
