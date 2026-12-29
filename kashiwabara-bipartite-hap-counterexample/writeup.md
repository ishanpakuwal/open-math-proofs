# Kashiwabara's conjecture fails for every complete bipartite league K\_{k,k} with k ≥ 5

**AI-assisted proof (Claude)**

**Lean status:** complete for every k ≥ 5, with one combined theorem (`not_B_factorizable` in `lean/HAPAll.lean`); standard axioms only.

## The question

In a round robin with a fixed home-away pattern (HAP) table, each team is told for every day whether it plays at home or away. Two teams can meet on a day only if one is at home and the other away. Briskorn (Oper. Res. Lett. 36 (2008), and his 2007 work) gave a linear-programming necessary condition for a HAP table to admit a schedule and conjectured that it is also sufficient.

Kashiwabara, "Scheduling partial round robin tournaments subject to home away pattern sets", Electron. J. Combin. 16 (2009) R55 (arXiv 0809.3682), extended the question to leagues where only the pairs of a regular graph G must meet. He called G *B-factorizable* if, for every HAP table, the relaxation P(G, HA) has an integral point whenever it is non-empty (his Corollary 9). He proved that K\_{3,3} and K\_{4,4} are B-factorizable, partly by computer, and stated:

> Conjecture 21. Every complete bipartite graph K\_{k,k} is B-factorizable.

The relaxation P(G, HA) has one variable x(e, d) ≥ 0 for each pair e of G and each day d. It requires x(e, d) = 0 when both teams of e are at home or both are away on day d, Σ\_d x(e, d) = 1 for every pair, and Σ\_{e ∋ v} x(e, d) = 1 for every team v and day d. Its integral points are exactly the schedules. On each day the allowed pairs form a bipartite graph (home against away), so a fractional point is the same as Kashiwabara's monoid condition v ∈ N̄(PM(V)).

## Result

**Theorem.** K\_{k,k} is not B-factorizable for every k ≥ 5. With Kashiwabara's results for k ≤ 4 (K\_{1,1} and K\_{2,2} are immediate), K\_{k,k} is B-factorizable exactly when k ≤ 4. So Conjecture 21 is false, and k = 5 is the smallest counterexample.

Status of the proof:

- k = 5: full Lean (`HAPBipartite.lean`).
- k ≥ 10: full Lean, by a padding construction from the k = 5 table (`HAPPad.lean`).
- k = 6, 7, 8: full Lean, explicit tables (`HAP6.lean`, `HAP7.lean`, `HAP8.lean`).
- k = 9: full Lean, explicit table, through an LRAT refutation checked by the Lean kernel (`HAP9.lean`). It is also checked by an exact computer search (`check_6_9.py`).
- `HAPAll.lean` puts everything together: `not_B_factorizable : ∀ k ≥ 5, Counterexample k`.

The k = 5 example is described first.

Left teams a1, …, a5 each play every right team b1, …, b5 once, over five days. The table gives the teams at home on each day (each day has five home teams):

| Day | Home teams |
|---|---|
| 1 | a3, a5, b1, b2, b4 |
| 2 | a1, a4, a5, b1, b2 |
| 3 | a1, a2, a3, b1, b4 |
| 4 | a1, a3, a4, b2, b3 |
| 5 | a1, a3, a5, b4, b5 |

- **A fractional schedule exists.** On each day take two perfect matchings of the allowed pairs, each with weight 1/2. Every pair then gets total weight 1 (see `y` in the Lean file, which is twice this point). So P(K\_{5,5}, HA) is non-empty, and the point has all coordinates in {0, 1/2, 1}.
- **No schedule exists.** There is no integral point.

The example was found by random search over HAP tables (`h.py`; the first one appeared after about 700 random balanced tables). The same search, 4,000 random tables each, found no counterexample for prisms with 5 to 8 sides (only 8 to 179 of those tables had a fractional schedule), for the complete graphs K\_8 and K\_10, or for K\_{6,6} (uniform random tables rarely have a fractional schedule; the K\_{6,6} example below was found differently).

The fractional point is half-integral, so this example is consistent with Kashiwabara's Conjecture 27 (that 2v is always realizable).

## Proof

On day d the home teams split the left side into S\_d (left home teams) and the right side into a set of the same size, T\_d (right away teams). The day's allowed pairs are S\_d × T\_d together with their complements, so each day has 2!·3! = 12 perfect matchings.

A schedule is a 5 × 5 Latin square D, with D(i, j) the day on which a\_i meets b\_j: every row and every column uses each day once. The only extra condition is that the pair (a\_i, b\_j) is allowed on day D(i, j). There are 12 allowed matchings per day, and each schedule picks one per day, pairwise disjoint. An exhaustive check of the 12^5 choices (`v.py`) finds none.

## Every k ≥ 10: padding

Let m ≥ 5. Add m new left teams s ∈ Z\_m, m new right teams t ∈ Z\_m and m new days e ∈ Z\_m to the k = 5 table. Home bits:

| | old day d | new day e |
|---|---|---|
| old left team a\_i | as in the k = 5 table | home |
| old right team b\_j | as in the k = 5 table | home |
| new left team s | home | home iff (e − s) mod m ≥ 5 |
| new right team t | away | away |

Each day has 5 + m home teams out of 2(5 + m).

- **No schedule.** On a new day all old teams are at home, so an old pair (a\_i, b\_j) can only meet on an old day. A schedule of the padded table would then restrict to a schedule of the k = 5 table, which does not exist.
- **A fractional schedule.** Let x0 be the k = 5 point. Put x(a\_i, b\_j, d) = x0(i, j, d) on old days; x(a\_i, t, e) = 1/m on every new day e; x(s, b\_j, e) = 1 on the single new day e = s + j (j = 0, …, 4); x(s, t, d) = 1/m on every old day d, and x(s, t, e) = 1/m on each new day e with (e − s) mod m ≥ 5. Each new left team s then has weight 1 on every day: on old days from the m new right teams; on new days either from one old right team (when (e − s) mod m < 5) or from the m new right teams. Every pair gets weight 1, and every right team on every day gets weight 1 (on a new day e, an old right team b\_j is used by exactly the new left team s = e − j, and a new right team t gets 5 · 1/m from the old left teams plus (m − 5) · 1/m from the new left teams).

This gives every k = 5 + m ≥ 10.

## k = 6, 7, 8, 9

These tables were found by growing the k = 5 table one step at a time. Each step adds one left team, one right team and one day: the old teams get random bits on the new day (keeping the day balanced), and the new teams get complementary random bits on the old days. A step was kept when the table still had a fractional schedule and no schedule. The tables are in `tables_6_9.json` and in the Lean files. Exact fractional points have denominators 2, 14, 36 and 12 for k = 6, 7, 8, 9 (`frac.py`: an LP vertex, rounded to rationals and then checked exactly). `check_6_9.py` checks for each table that every day is balanced, that the rational point is exact, and, by an exhaustive row-by-row search, that no schedule exists; its output is `check_6_9.txt`.

## Lean

`HAPBipartite.lean` (165 lines, sha256 79ba60d02cc371449e2cab6e2cfb76a61bd396ea4bf3a68fc79f248a61dea7ad) compiles in about 27 s with Lean 4 and Mathlib. It uses only the standard axioms and has no sorry.

- `HAP.P` is the table, and `HAP.balanced` checks that each day has five home teams.
- `HAP.frac_feasible` gives the explicit point x = y/2. It shows that x is non-negative, vanishes on disallowed pair-days, and that every pair, every left team on every day and every right team on every day sum to 1.
- `HAP.no_integral` shows there is no ℕ-valued point satisfying the same equations.
  - It first extracts the Latin square.
  - It then uses `HAP.no_latin`, a pruned search over the allowed rows checked by `decide +kernel`. This is kernel evaluation and adds no axiom.

`HAPPad.lean` (397 lines, sha256 2fd90d1cfda6c53979cfacd02ed84586202e3983cc4721bfccf29cfcf313abcd, about 30 s) repeats the k = 5 file and adds, for every m with `5 ≤ m`:

- `HAP.pad_balanced`: every day of the padded table has 5 + m home teams;
- `HAP.pad_frac`: the fractional point above satisfies all the constraints;
- `HAP.pad_no_integral`: no ℕ-valued point exists (this part holds for every m ≥ 1).

`HAP6.lean`, `HAP7.lean`, `HAP8.lean` (154, 160 and 166 lines; sha256 d523170798bdf2226081b7991d471b274c99e97ef2d6e5f77c5f7922fdf65ebe, 4af6c3150b3aa176fd3e79577064e32b2eb9ff64d0a1edcdce8d39ff7bfa9ad5, 6acf6e62fde9eedc6c042aa2809bb9a08f985aa59fa69a0b1c65ecf615dae708; about 7, 31 and 45 s) state `balanced`, `frac_feasible` and `no_integral` exactly as for k = 5. They were generated by `gen2.py`. All files use only the standard axioms and have no sorry.

`HAP9.lean` (224 lines, sha256 515b70ba0c584640cdc65e0a94cf66be19c53911640cbc0cde27041a340f67ea, about 13 s) states the same three theorems for k = 9. The row search used for k ≤ 8 ran out of memory in the kernel here, so k = 9 uses a SAT refutation. `HAP9.allClauses` lists 9,307 clauses on the Boolean variables "a\_i meets b\_j on day d": at least one day per game, at least one opponent per team and day, at most one in each case, and no game on a day where it is not allowed. `hap9.cnf` is the same formula in DIMACS form and `hap9.lrat` a 79-step LRAT refutation, both written by `gen_lrat_9.py` (a small DPLL with unit propagation). Mathlib's `fromLRATAux` turns the certificate into a kernel-checked proof `HAP9.refuted`, and `HAP9.ctx_eq` checks by `rfl` in the kernel that the certificate's formula equals `allClauses`. `HAP9.no_latin` shows that a Latin-square schedule would satisfy every clause. The two data files must sit next to the Lean file. It uses only the standard axioms.

`HAPAll.lean` (1,163 lines, sha256 c95a2abc0287bb6a1cfcb2e54edabb4d37e680711db8c718ed2a3fb74d74e77b, about 1.5 min; needs `hap9.cnf` and `hap9.lrat` beside it) contains all the files above in one file. It defines `Counterexample k`: a type of size k indexing the left teams, the right teams and the days; home bits with k home teams per day; a non-negative rational point satisfying all constraints; and no ℕ-valued point. It then proves `counterexample_5` to `counterexample_9`, `counterexample_pad` (k = 5 + m, m ≥ 5) and `not_B_factorizable (k) (hk : 5 ≤ k) : Counterexample k`. `#print axioms not_B_factorizable` lists only `propext`, `Classical.choice` and `Quot.sound`.

## Earlier claims

- **Briskorn's original conjecture** (complete graphs, Kashiwabara's Conjectures 5 and 6) was refuted on 23 Dec 2026 by P. Garcia-Milà, "A 26-team counterexample for home-away pattern sets", Zenodo 10.5281/zenodo.25568263 (an AI-assisted note, Eureka Notes). Its full text treats only the complete round robin on 26 teams. From Kashiwabara it cites Conjectures 5 and 6 and his partial leagues of degree 3 and 4, not Conjecture 21, and it never discusses complete bipartite leagues. Its core, Vlach's 1986 transportation example, appears as six dates on which two teams of a 4-team group meet two teams of a 3-team group: part of K\_{4,3} inside the 26-team table, not a K\_{k,k} league.
- **Kashiwabara's own paper** already shows a cubic bipartite graph that is not B-factorizable (Example 24) and that the octahedron and the antiprisms on an even number of vertices are not B-factorizable, but leaves K\_{k,k} as Conjecture 21.
- **Searches that found nothing for complete bipartite graphs:** the EJC version of the source (Conjecture 21 still stated); all works citing it listed by OpenAlex (Van Bulck–Goossens 2020, Van Bulck 2022, Li 2024, Khalid 2023 and Garcia-Milà); a search for "home-away pattern" since 2020; papers on bipartite (interleague) tournaments, which treat travel distance only; GitHub code and issues; DataCite and Zenodo, including all of Garcia-Milà's December 2026 records; indexes of AI-written preprints and results; a web search.

## Files

- `lean/HAPBipartite.lean`: the Lean proof for k = 5.
- `scripts/h.py`: the random search.
- `scripts/v.py`: exact check of the fractional point and exhaustive check that no schedule exists.
- `scripts/check_output.txt`: the output of `v.py`.
- `lean/HAPPad.lean`, `lean/HAP6.lean`, `lean/HAP7.lean`, `lean/HAP8.lean`, `lean/HAP9.lean`: the Lean proofs for k ≥ 10 and k = 6 to 9.
- `lean/HAPAll.lean`: everything in one file, with the combined theorem.
- `lean/hap9.cnf`, `lean/hap9.lrat`, `scripts/gen_lrat_9.py`: the k = 9 formula, its LRAT refutation and the script that writes both (`python3 gen_lrat_9.py tables_6_9.json`).
- In `scripts/`: `tables_6_9.json`, `frac.py`, `gen2.py`, `check_6_9.py`, `check_6_9.txt`: the tables for k = 6 to 9, the fractional points, the Lean generator and the exact check.
