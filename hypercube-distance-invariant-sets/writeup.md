# A distance invariant set in the 6-cube that is not strongly distance invariant

**AI-assisted proof (Claude)**

## The questions

D. S. Krotov, *On calculation of the interweight distribution of an equitable partition*, J. Algebraic Combin. 40 (2014) 373–386, [arXiv:1303.0002](https://arxiv.org/abs/1303.0002). The section "Open problems" asks:

> **Problem.** Does there exist a distance invariant set of vertices of an $`n`$-cube that is not strongly distance invariant?

> **Problem.** Do there exist two distance invariant sets of vertices of an $`n`$-cube with the same distance distributions but different triangle distributions?

Definitions, as in the paper. A set $`C`$ of vertices of the $`n`$-cube is *distance invariant* if, for $`v \in C`$, the number of $`x \in C`$ with $`d(v,x) = w`$ does not depend on $`v`$, for every $`w`$. It is *strongly distance invariant* if, for $`v \in C`$, the number of pairs $`(x,y) \in C \times C`$ with prescribed $`d(v,x)`$, $`d(v,y)`$, $`d(x,y)`$ does not depend on $`v`$. (Krotov indexes these numbers by $`r_1,r_2,r_3`$ with $`d(v,x)=r_1+r_2`$, $`d(v,y)=r_1+r_3`$, $`d(x,y)=r_2+r_3`$. That is a one-to-one reindexing.) The paper notes that the two properties agree for cells of equitable partitions, so only other sets can answer the first question.

## Result

Both answers are **yes**, already in dimension 6.

Write vertices of the 6-cube as binary words. Let

$`C_1 = \{000100,\ 000111,\ 001000,\ 010011,\ 010101,\ 011001,\ 100000,\ 100011,\ 101001\}`$,

$`C_2 = \{000000,\ 000011,\ 000101,\ 011000,\ 011011,\ 011101,\ 101000,\ 101011,\ 101101\}`$.

**Theorem.**
1. $`C_1`$ is distance invariant, but not strongly distance invariant.
2. $`C_1`$ and $`C_2`$ are both distance invariant, and they have the same distance distribution. Their triangle distributions differ. ($`C_2`$ is strongly distance invariant.)

**Why.** All distances inside $`C_1`$ are 2 or 4. Every vertex of $`C_1`$ has 4 others at distance 2 and 4 at distance 4, so $`C_1`$ is distance invariant. Let $`G`$ be the graph on $`C_1`$ joining vertices at distance 2; it is 4-regular. For $`v \in C_1`$, the number of pairs $`(x,y)`$ with $`d(v,x)=d(v,y)=d(x,y)=2`$ is twice the number of triangles of $`G`$ through $`v`$. That number is 2 for $`v = 000100`$ and 3 for $`v = 000111`$, so the interweight distribution depends on $`v`$.

$`C_2 = \{000, 011, 101\} \times \{000, 011, 101\}`$ has the same distances (each vertex: 4 at distance 2, 4 at distance 4). Its distance-2 graph is the $`3 \times 3`$ rook's graph, with exactly 2 triangles at each vertex. So $`C_1`$ has 8 triangles with all sides 2 and $`C_2`$ has 6. As ordered triples, which is how the Lean file counts them, that is 48 against 36.

**Smallest dimension.** An exhaustive computer search (`scripts/d5.c`, about 2 minutes) finds no distance invariant set in the $`n`$-cube that fails strong distance invariance for $`n \le 5`$. It checks every set containing the zero word, which is enough because translations preserve both properties. So 6 is the smallest dimension for the first question. This search is not in Lean.

## Lean

`lean/DistanceInvariant.lean` (Mathlib) checks the theorem with `decide` and `decide +kernel`, without `native_decide`:
- `Dinv.problem1`
- `Dinv.problem2`
- `Dinv.C₂_strong`

The axioms are the standard three (propext, Classical.choice, Quot.sound). The file takes about 30 s. In the file, a vertex is a natural number below 64 whose bits are the letters, and the distance is the number of differing bits.

## How it was found

The search ranged over unions of orbits of small groups of cube automorphisms (`scripts/orb.py`). A set that is a single orbit of a group acting transitively on it is automatically strongly distance invariant, so the search looked at unions of two or more orbits. `scripts/p2.py` lists all distance invariant 9-sets of even-weight words of length 6 that contain the zero word and share this distance distribution. There are two triangle distributions: 540 sets like $`C_1`$, none of them strongly distance invariant, and 90 like $`C_2`$, all of them strongly distance invariant.

## Earlier claims

Checked:
- Papers citing the source (OpenAlex): Bespalov–Krotov–Matiushev–Taranenko 2021; Krotov–Potapov 2020; Damasco–Frettlöh 2021; Kim–Park–Choi 2019; Potapov 2026 (arXiv 2609.09225, full text searched); Krotov–Vasil'eva 2023.
- Krotov–Vasil'eva 2023 ("On strong distance invariance of some Steiner quadruple systems", REDUNDANCY 2023) gives sets that are distance invariant but not strongly distance invariant in the *Johnson* graph. By its abstract, it does not treat the cube.
- Web search, OpenAlex title search, GitHub issue and README searches, and Z. He's index found nothing. GitHub code search (the arXiv id, "strongly distance invariant", "triangle distribution", and isitsolved/journal) found nothing.
