# Billiards with bombs: a periodic tunnel that works on three columns at once

**AI-assisted proof (Claude)**

## The question

E. Newkirk, *Billiards with bombs*, Experimental Mathematics (2015), doi 10.1080/10586458.2015.1050130; arXiv 1506.00683. A ball moves in the plane with the unit square grid as walls. It reflects off walls as in ordinary billiards, and every wall it hits is erased (the "single-wall bomb"). At the end of Section 7, after describing slope 146 (the ball "ducks back into the previous column partway through", period 122 collisions), the paper says:

> "It is an open question whether there is a possible periodic tunnel in which the particle works on more than two columns simultaneously - and, if such a tunnel exists, whether the particle actually tunnels from every starting location."

We found no earlier answer (see the last section).

## Result

**Theorem.** Take slope 11: the ball starts in the unit square heading right and up with direction (1, 11). From every starting location (each of the paper's 12 regions for this slope), the ball eventually digs one and the same periodic tunnel, up to mirror images. In this tunnel:

1. The motion repeats every 336 encounters (50 collisions), moved by (±2, ±6). The sign pattern depends on the start.
2. In every period the ball erases a wall in some column c, then one in column c + 2σ, then one in c + σ, then one in c again. Here σ = ±1 points back along the tunnel, and a column is a vertical strip [x, x+1] × ℝ, as in the paper's Definition 4.1. So at the moment the ball works on column c + 2σ, the column c + σ and the column c are both still being worked on: three columns at once.

**Meaning of "simultaneously".** The paper doesn't define it. We use this: a column is being worked on from the first to the last wall the ball erases in it, and we count how many of these time intervals overlap. This measure gives 2 for the paper's own example (slope 146), 1 for its simple tunnels (slopes 3 and 5/3), and 3 for slope 11.

**The tunnel is oblique.** It moves by (±2, ±6) per period. The paper's two-column example moves horizontally, by (−2, 0).

A table of one period (start 2: 50 collisions, with columns, rows and walls) is in `period_table_start2.md`. During a period the ball visits columns −11, −12, −13, −14, and after first reaching −13 it goes back to −11.

## How it is proved

**Model.** This follows Section 3 of the paper. Reflections only change signs, so the ball meets grid lines in the order given by the straight line of slope 11. That order is the cutting sequence H¹¹V, where H is a horizontal grid line and V a vertical one. The *phase* counts the H encounters since the last V; it is exactly the paper's number for the starting location (Definition 7.1, there for slope 146). At each encounter the ball meets the wall in front of it. If that wall is erased, the ball passes into the next cell. Otherwise it erases the wall and the matching velocity component changes sign. The start only matters through its phase: the ball always begins in the cell [0,1]², and starts on the 11 dividing lines hit a lattice corner, which the paper excludes too.

**Periodicity criterion** (Lean, `BB.periodic`, `BB.traj`). Suppose that at some time T the state after one more period of K encounters is the state at T moved by D. Suppose also that the erased/intact status of every wall w + rD, for w met during that period and r ≥ 0, is the same at time T as that of w + (r+1)D at time T + K. Then the motion repeats with period K and displacement D forever. The proof is by induction on periods. It uses one fact: K encounters commute with translation as long as the walls met have the same status (`BB.replicate`).

**Finite check.** The status condition is checked for small r by computer. For large r, both walls lie outside the box of everything touched so far.

## Verification

- Exact simulator and certificate in C, integer arithmetic (`code/`). They reproduce the paper's data: slope 3 gives period 6 and displacement (1,1); slope 5/3 gives the vertically flipping tunnel; slope 146 from the centre starts tunnelling after 156,126 collisions (the paper says between 150,000 and 160,000) with period 122. All 12 starts of slope 11 pass the certificate. Onsets range from 1,384 to 150,853 collisions (14,510 to 8.7 million encounters).
- Lean 4 + Mathlib, no `native_decide`, no extra axioms (`lean/`). The model (`BB/Model.lean`) states the rules above. The general periodicity criterion (`BB/Per.lean`) is proved by hand. Each start's kernel check (`decide +kernel`) runs a bitset simulation (`BB/Conc.lean`), proved equal to the model (`BB/Rep.lean`), in checkpointed chunks. `BB.tunnel_of_check` turns a passed check into the theorem `Tunnel p T a b o₁ o₂ o₃ o₄ c σ`, which contains both parts of the Theorem.
- Lean status: see the last section.

## Earlier work and what is unread

- We found no earlier answer (searched 1 January 2027).
- Searched: the README of MathNotSlop (Newkirk, bombs, Breakout), Z. He's preprint index, 12fn/open-math-progress and the other public collections of AI-written results we know of, GitHub issues, code and READMEs ("billiards with bombs", Newkirk, the arXiv id), isitsolved/journal, DataCite, OpenAlex (title searches, and Newkirk's other works: none on this topic). The only hit is the author's own Java simulator repository (enewkirk/billiards-with-bombs); it was not run.
- **Main risk, unread:** a 2016 Brown University repository text by the same author with the same title (doi 10.7301/z028061c). DataCite gives no abstract, and the repository answers automated requests with a human-verification page. It may go further than the paper. The author's research page doesn't mention an answer.
- Unread: the one OpenAlex citer of the journal version, "Survey lecture on billiards" (ICM 2022, doi 10.4171/icm2022/66).

## Rerunning the certificate

`gcc -O2 -o cert code/cert.c`, then `./cert 11 1 a 500 1000 160000 50 dx dy` for a start point (a/1000, 1/2) in each of the 12 regions, a ∈ {41, 125, 208, 291, 375, 458, 541, 625, 708, 791, 875, 958}. With the right signs (dx, dy) ∈ {±2} × {±6} it prints "state translate ok: 1" and "mismatches 0"; the expected output is in `code/cert_slope11_all_regions.txt`.

## Lean status: complete (all 12 starting locations)

- Complete in Lean, standard axioms only (`propext`, `Classical.choice`, `Quot.sound`), no `native_decide`, no `sorry`: all twelve starting locations **0 to 11**. `BB.slope11_tunnels (p) (hp : p < 12)` in `lean/BB/All12.lean` collects them. Each statement is `Tunnel p T a b o₁ o₂ o₃ o₄ c σ`: both the periodicity from encounter T on and the three-column pattern in every period.
- So both halves of the Theorem are complete in Lean: some start digs a periodic tunnel that works on three columns, and every one of the 12 starting locations does.
- How it's built: `lake env lean -o .lake/build/lib/lean/BB/<file>.olean BB/<file>.lean`, in import order: Model, Per, Conc, Rep, Generic, then R0/R2/R8, the chunk files Q<p>/C0..Cn with Q<p>/Main (starts 3, 5, 6, 7), the chunk files S<p>/KA, S<p>/P1..Pn with S<p>/Main (starts 1, 4, 9, 10, 11; 778 independent chunks, each a `decide +kernel` check), and All12. A full build takes many CPU hours: about 8 to 40 minutes of kernel time per starting location on top of the shared files, and one chunk can hold 3 to 5 GB. The `lean` folder holds the 1,050 source files that `BB/All12.lean` imports.
- What we rechecked separately: the core files (Model, Per, Conc, Rep, Generic) and two sample chunks (`S1/P1` and `S10/P88`, with their `KA` files) were rebuilt from these sources, and the axioms of `BB.tunnel_of_check` and the two chunks were printed (standard axioms only). The full chain up to `BB/All12.lean` was built once, not twice.
- The exact C certificate (`code/cert.c`, above) is an independent second check.
