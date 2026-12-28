# Tied rogue-taxon placements have equal Robinson–Foulds distance

**AI-assisted proof (Claude)**

## The question

Cueto and Matsen, "Polyhedral geometry of phylogenetic rogue taxa" (arXiv 1001.5241, Bull. Math. Biol. 73 (2011)), Section 4 (end of the simulation discussion), study balanced minimum evolution (BME) when a taxon n+1 is added to a tree metric on a fixed lower tree t with n taxa. For an upper tree s on n+1 taxa they define the \*reduced weight\* ν^s ∈ R^{3n−3} (their eq. (5)): (ν^s)\_e = Σ ω^s\_ij over pairs i, j ≤ n whose path in t uses edge e, and (ν^s)\_i = ω^s\_{i,n+1}, with the Pauplin weights ω^s\_ij = 2^{−p\_ij(s)} (up to a constant factor). Several upper trees can share one reduced weight, and so one cone of the reduced fan. They write:

> "We have observed in the example presented here that when there are these multiple trees, the Robinson-Foulds distance between the lower tree and these multiple upper trees (restricted to the lower taxa) for a given cone are equal. It would be interesting to know if this is true in the general case."

(They also note that the quartet distance can differ.)

## Result

**Theorem.** Let t be a binary tree on [n], and s, s′ binary trees on [n+1] with ν^s = ν^{s′}. Then s|[n] and s′|[n] display exactly the same splits of t. In particular RF(s|[n], t) = RF(s′|[n], t).

So the answer to the question is yes, in a stronger form: it is the \*set\* of shared splits that agrees, not only its size.

## Proof

**Lemma (split lemma).** Let T be a binary tree on a leaf set N, and X|Y a bipartition of N with both parts nonempty. Put g\_T(X,Y) = Σ\_{i∈X, j∈Y} 2^{1−p\_ij(T)}, where p\_ij is the number of edges on the path from i to j. Then g\_T(X,Y) ≥ 1, with equality exactly when X|Y is a split of T.

For splits with both parts of size at least 3, this is equivalent to Lemma 6.1 of Forcey, Keefe and Sands, "Split-facets for balanced minimal evolution polytopes and the permutoassociahedron" (arXiv 1608.01622), via the Kraft equalities Σ\_{j≠i} 2^{1−p\_ij} = 1. A short self-contained proof by induction on |N|:

- Kraft: removing leaf i, the rest of T is a rooted binary tree hanging from i's neighbour, and leaf j sits at depth p\_ij − 1; Kraft's equality gives Σ\_{j≠i} 2^{1−p\_ij} = 1. So g = 1 when |X| = 1 or |Y| = 1, and every such bipartition is a (trivial) split. This covers |N| ≤ 3.
- |N| ≥ 4: T has a cherry {a, b} with common neighbour w. Let T′ be T with a, b removed and w made a leaf. For j ∉ {a, b}, p\_aj = p\_bj = p\_wj(T′) + 1.
  - If a, b are on the same side, say X: replacing a, b by w gives X′ = X − {a,b} + {w} and g\_T(X,Y) = g\_{T′}(X′,Y), since 2^{1−p\_aj} + 2^{1−p\_bj} = 2^{1−p\_wj(T′)}. Also X|Y is a split of T iff X′|Y is a split of T′. Induction.
  - If a ∈ X, b ∈ Y: with X′ = X − a, Y′ = Y − b, g\_T(X,Y) = 2^{−1} + ½ Σ\_{j∈X′∪Y′} 2^{1−p\_wj(T′)} + Σ\_{i∈X′, j∈Y′} 2^{1−p\_ij} = 1 + Σ\_{i∈X′, j∈Y′} 2^{1−p\_ij}, using Kraft for w in T′. This is 1 iff X′ or Y′ is empty, i.e. iff X|Y is trivial, and those are exactly the splits of T separating a from b. ∎

**Proof of the theorem.** Write L = [n] and x = n+1. For a split A|B of t (an edge e of t), a standard fact about restrictions: A|B is a split of s|L iff A∪{x} | B or A | B∪{x} is a split of s. By the lemma this holds iff

  g\_s(A, B) + Σ\_{j∈B} 2^{1−p\_xj(s)} = 1  or  g\_s(A, B) + Σ\_{i∈A} 2^{1−p\_xi(s)} = 1.

Up to a common constant factor, g\_s(A,B) is the coordinate (ν^s)\_e, and 2^{1−p\_xi(s)} is (ν^s)\_i. So whether s|L displays the split of e is a function of ν^s. Hence s|L and s′|L display the same splits of t when ν^s = ν^{s′}. Both restrictions and t are binary trees on L, each with n − 3 nontrivial splits, so RF = 2(n − 3 − #shared) is equal too. (Here RF is the size of the symmetric difference of the split sets; the paper's δ\_RF is half of it, which changes nothing.) ∎

## Checks (computed)

The scripts are in `scripts/` and are run from inside that folder.


- `check_ties.py` (run as `python3 check_ties.py 7 3`, the number of taxa of the upper trees and the number of lower trees): for every upper tree s on n+1 = 6, 7, 8 taxa (8 taxa: all 10,395 upper trees, two lower trees), group by ν^s; in every group the shared-split sets with t agree. For n+1 = 7: 135–147 multi-tree groups per lower tree; for n+1 = 8: 1,758.
- `check_split_lemma.py`: the lemma for random trees with 4–10 leaves and all bipartitions (exact fractions). The smallest value on a non-split was always 3/2.
- `check_paper_example.py`: the paper's pair (1,((((2,3),(4,7)),6),5)) and (1,((((2,6),(4,7)),3),5)) over t = (((1,2),5),((3,4),6)) has equal ν and RF 6 for both (the paper reports that their quartet distances differ).

## Lean

`lean/Rogue.lean` (626 lines, Mathlib) proves the theorem in full, with nothing assumed, and uses only the standard axioms `propext`, `Classical.choice` and `Quot.sound`. Upper trees are stored rooted at the rogue taxon x, as binary trees with disjoint leaf labels. Path lengths p\_ij and p\_ix are computed from the tree, and the reduced weight is the paper's eq. (5) with ω\_ij = 2^(1−p\_ij). The split set of a tree on L is the set of pairs {A, L \ A} over its clades A ≠ L (trivial splits included; every tree on L has them, so the RF distance is unchanged), and RF is the size of the symmetric difference. The headline theorem `Rogue.rf_equal` says: if s, s′ and the lower tree t are well-formed trees on the same taxa L with |L| ≥ 2, and ν^s and ν^{s′} agree on the edge coordinates of t and on the coordinates ν\_i, then RF(s|L, t) = RF(s′|L, t). Along the way it proves `split_lemma`, `cueto_matsen` (the same shared splits), `clades_card` (2n − 1 clades) and `splits_card` (2n − 3 splits).

## Earlier work

- The lemma is the split-face inequality of Forcey, Keefe and Sands (Lemma 6.1 of arXiv 1608.01622). The clade faces go back to Haws, Hodge and Yoshida (arXiv 1004.2073, which cites Cueto–Matsen). The theorem is a short corollary of the lemma.
- No earlier answer to the Cueto–Matsen question was found (search of 28 December 2026). The search covered GitHub issues, READMEs and code, several collections of AI-written results, and the works that OpenAlex lists as citing the paper. Of these, the full text of Forcey–Keefe–Sands, Haws–Hodge–Yoshida, pplacer, arXiv 1104.1080, 1610.08148 and 2101.02751, the 2021 discrete coalescent trees paper, the 2013 rogue-taxa companion paper and the 2024 Systematic Biology paper on tree instability after taxon addition were read; none treats the question. Several other citing works, mostly on balanced minimum evolution algorithms, were seen by title only.
