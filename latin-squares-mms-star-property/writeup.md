# Every Latin square of order 6 has the MMS star property

**AI-assisted proof (Claude)**

## The conjecture

F. Ihringer and K. Meagher, *Miklós–Manickam–Singhi conjectures on partial geometries*, Des. Codes Cryptogr. 86 (2018) 1311–1327, [arXiv:1606.06275](https://arxiv.org/abs/1606.06275), section on orthogonal arrays with three rows:

> **Conjecture.** Any Latin square of order $`6`$ has the MMS star property.
>
> **Conjecture.** Any Latin square of order $`7`$ has the strict MMS star property.

A Latin square $`L`$ of order $`n`$ gives the orthogonal array OA$`(3,n)`$, a partial geometry with parameters $`(2, n-1, 2)`$:
- The $`3n`$ points are the row indices, the column indices and the symbols, kept as three disjoint sets.
- The $`n^2`$ lines are the cells $`\{r_i, c_j, s_{L(i,j)}\}`$.
- Each point lies on $`n`$ lines, so a star has $`n`$ lines.

Take a *zero-sum weighting*: real weights on the points with total 0. A line's weight is the sum of the weights of its three points. The *MMS star property* says that every zero-sum weighting has at least $`n`$ lines of nonnegative weight. (The paper's definition sentence says "positive". The surrounding text, the MMS conjecture itself and the zero weighting all show that "nonnegative" is meant.)

The paper settles orders 2 to 5. Orders $`n \ge 8`$ follow from its general bound. It proves that the four main classes of order 6 with a $`3\times 3`$ subsquare fail the *strict* property, and it poses the two conjectures above.

## Result

**Theorem.** Every Latin square of order 6 has the MMS star property: every zero-sum weighting of the 18 points of its OA(3,6) has at least 6 lines of nonnegative weight.

So the first conjecture is true. The second one (order 7) is not settled here; see the last section.

## Proof

**Reduction to fractional perfect matchings.** Let $`T`$ be a set of lines. Suppose there are nonnegative numbers $`\lambda_\ell`$, supported on lines outside $`T`$, with $`\sum_{\ell \ni p} \lambda_\ell = 1`$ for every point $`p`$. Call this a *fractional perfect matching avoiding $`T`$*. Then no zero-sum weighting makes every line outside $`T`$ negative: summing $`\lambda_\ell\,\mathrm{wt}(\ell)`$ gives $`\sum_p \mathrm{wt}(p) = 0`$, while every term would be negative. The converse also holds, by Motzkin's transposition theorem, but it is not needed.

So it is enough to show the following for each square: **for every set $`T`$ of 5 lines, some fractional perfect matching avoids $`T`$.** Then a weighting with at most 5 nonnegative lines is impossible (take $`T`$ to contain them).

**Reduction to 12 squares.** Permuting rows, columns or symbols, and permuting the roles of rows, columns and symbols (conjugation), gives an isomorphism of the partial geometry. So the property depends only on the main class. There are exactly 12 main classes of Latin squares of order 6. This is classical (Fisher and Yates 1934), and `scripts/classes.py` reproduces it: it picks one reduced square for each of the 12 values of a paratopy invariant found among all 9,408 reduced squares. Completeness is also checked without that invariant or the literature: `scripts/paratopy.py` confirms that the 12 stored squares are pairwise not paratopic, computes their autoparatopism group orders (432, 144, 72, 8, 1296, 48, 24, 240, 24, 16, 24, 648), and finds that the class sizes $`6\cdot(6!)^3/|\mathrm{Aut}|`$ add up to 812,851,200, which is exactly the number of Latin squares of order 6. So no main class is missing.

**Certificates.** For each of the 12 representatives, `scripts/cert6.json` (written by `scripts/cert.py`) lists a family of fractional perfect matchings. There are 35 to 164 per class, 1,090 in all, each with rational weights and at most 16 lines. The family has the property that **no 5 lines meet the support of every matching in it.**

`scripts/verify.py` is independent of the search that produced the family. It checks in exact rational arithmetic that:
- each entry is a Latin square;
- each matching has positive weights summing to exactly 1 at every point;
- for every one of the $`\binom{36}{5} = 376{,}992`$ sets $`T`$ of 5 cells, some matching in the family avoids $`T`$.

This gives the theorem. It runs in about 10 seconds.

A floating-point MILP run (`scripts/mms.py`) over all 9,408 reduced squares also gives a minimum of exactly 6 nonnegative lines for every square. It served only as a cross-check.

## The strict property and order 7

*Which definition.* The paper defines the strict property as "for any zero-sum weighting there exists a point for which all the lines through it have nonnegative weight". Read literally, this fails for **every** Latin square of order 6, not just the four with a $`3\times 3`$ subsquare. An MILP finds a zero-sum weighting in each of the 12 classes in which every star has a negative line. The intended meaning is probably the usual MMS equality case: at least $`n`$ nonnegative lines, with exactly $`n`$ only for a star.

*Order 7 under the usual meaning.* The property holds for the cyclic square. It also held in every random square of order 7 sampled so far, where the minimum over weightings that are not a star was at least 8. This is floating-point evidence only. A proof would need the same kind of certificate for all 147 main classes, with $`T`$ ranging over the non-star sets of 7 lines.

## Earlier claims

Checked:
- OpenAlex citers of the arXiv and journal versions: arXiv 2612.12625 (the set version of the MMS conjecture), a 2021 survey, and a 2021 paper constructing a partial geometry pg(5,5,2).
- The 2019 correction, which only fixes the name of the conjecture.
- OpenAlex title search for "Manickam–Miklós–Singhi", including the 2026 proofs of the set version (arXiv 2611.41040, 2612.40513) and related Zenodo records, none of which treats partial geometries or Latin squares.
- GitHub issue, README and code searches for the arXiv id, "MMS star property" and the authors' names: no claim found.

## Rerunning the checks

```
python3 scripts/verify.py scripts/cert6.json 6 5               # certificates, about 10 s
python3 scripts/paratopy.py scripts/reps6.json                    # completeness of the 12 classes, about 4 s
```
