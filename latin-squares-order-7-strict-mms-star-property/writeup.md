# Every Latin square of order 7 has the strict MMS star property

**AI-assisted proof (Claude)**

## The conjecture

F. Ihringer and K. Meagher, *Miklós–Manickam–Singhi conjectures on partial geometries*, Des. Codes Cryptogr. 86 (2018) 1311–1327, [arXiv:1606.06275](https://arxiv.org/abs/1606.06275), section on orthogonal arrays with three rows:

> **Conjecture.** Any Latin square of order $`7`$ has the strict MMS star property.

A Latin square $`L`$ of order $`n`$ gives the orthogonal array OA(3, n): its $`3n`$ points are the rows, the columns and the symbols, and each of the $`n^2`$ cells $`(i,j)`$ is a line through row $`i`$, column $`j`$ and symbol $`L_{ij}`$. A *weighting* gives each point a real weight with total $`0`$; a line's weight is the sum over its three points. A *star* is the set of $`n`$ lines through one point (a whole row, column or symbol class). The MMS star property says that every weighting has at least $`n`$ lines of nonnegative weight.

The companion conjecture for order 6 (the plain star property) is settled separately, in [latin-squares-mms-star-property](../latin-squares-mms-star-property/).

## Result

**Theorem.** For every Latin square of order 7 and every zero-sum weighting, at least 7 lines have nonnegative weight, and if exactly 7 do, they form a star.

This is the usual meaning of "strict" in MMS problems (equality only for stars), and under it the conjecture is true.

**The literal definition fails.** The paper defines the strict property as "for any zero-sum weighting there exists a point for which all the lines through it have nonnegative weight". Read that way, the conjecture is false: `scripts/lit7.json` gives an integer zero-sum weighting of the cyclic square of order 7 in which every point lies on a line of negative weight (it has 16 nonnegative lines), and `scripts/literal7.py` checks this exactly. (The same happens for all 12 main classes of order 6, as noted in the order-6 write-up.)

## Proof

**Duality.** Let $`\lambda \ge 0`$ be a fractional perfect matching: weights on cells such that the cells through each point have weights adding up to exactly 1. For any zero-sum weighting $`w`$, $`\sum_c \lambda_c\, \mathrm{wt}(c) = \sum_p w_p = 0`$. So if every cell in the support of $`\lambda`$ had negative weight, the sum would be negative, a contradiction. Hence the set $`N`$ of nonnegative lines meets the support of every fractional perfect matching.

So it is enough to give, for each square, a family of fractional perfect matchings such that **every set of at most 7 cells that meets every support is a star.** Then $`N`$, which meets every support, has at least 7 elements, and if it has exactly 7 it is a star.

**Reduction to 147 squares.** The property is invariant under permuting rows, columns and symbols and under permuting their roles, so it depends only on the main class. `scripts/reps7.json` lists 147 squares. `scripts/check7.py` checks, without using any classification from the literature, that:
- they are pairwise not paratopic (a paratopy invariant, the multiset over all six conjugates of the cycle types of $`r_b r_a^{-1}`$ for pairs of rows, already separates all 147);
- their autoparatopism group orders, computed directly, give $`\sum 6\cdot(7!)^3/|\mathrm{Aut}| = 61{,}479{,}419{,}904{,}000`$, which is exactly the number of Latin squares of order 7 (McKay and Wanless, 2005).

So every main class is represented. (This also reproduces the known count of 147 main classes.) The squares were found by a Jacobson–Matthews random walk (`scripts/gen7.py`) plus random squares with a prescribed autoparatopism (`scripts/sym7.py`) for the five classes with the largest groups.

**Certificates.** `scripts/cert7.json` (6.6 MB, written by `scripts/cert7b.py`) gives, for each of the 147 squares, 32,751 fractional perfect matchings in all, with rational weights and at most 19 cells each.

`scripts/verify7.py` is independent of the builder. In exact rational arithmetic it checks that each square is Latin and each matching has positive weights summing to exactly 1 at every point. It then runs an exhaustive branching search over sets of at most 7 cells: at each node it takes a support not yet met and branches on its cells (forbidding, in later branches, the cells already tried). Every hitting set of size at most 7 contains a leaf of this search, and the checker asserts that every leaf meeting all supports is a star. It visits about 32 million nodes in all and takes about 7 minutes.

No square of order 7 fails, so the theorem follows.

## Earlier claims

Same searches as for the order-6 result: OpenAlex citers of the arXiv and journal versions, the 2019 correction (name fix only), OpenAlex title search for Manickam–Miklós–Singhi, GitHub issue, README and code searches for the arXiv id, "MMS star property" and the authors' names. No claim about either conjecture was found.

## Rerunning the checks

```
python3 scripts/check7.py scripts/reps7.json          # completeness of the 147 classes, about a minute
python3 scripts/verify7.py scripts/cert7.json 7       # certificates, about 7 minutes
python3 scripts/literal7.py scripts/lit7.json         # the literal reading fails, instant
```
