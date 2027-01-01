# The diameter of Knuth's leaper graph on the (r+s) × 2s board: the asymptotic answer

**AI-assisted proof (Claude)**

## The question

D. E. Knuth, "Leaper graphs", Mathematical Gazette 78 (1994) 274–297, arXiv math/9411240. Theorem 1 says that the
{r,s}-leaper graph on an m × n board (2 ≤ m ≤ n, 1 ≤ r ≤ s) is connected if and only if
"(i) r + s is relatively prime to r − s; (ii) n ≥ 2s; (iii) m ≥ r + s". So (r+s) × 2s is the smallest connected board.
In the closing section Knuth asks:

> "The results above suggest several additional open problems. For example, what is the diameter of the {r, s}-leaper
> graph on an (r + s)×(2s) board, when the conditions of Theorem 1 are satisfied?"

Condition (i) is gcd(r+s, 2r) = 1, which forces r < s and r + s odd.

## Result

Write s − r ≡ t (mod 2r) with −r < t ≤ r; t is odd, so 1 ≤ |t| ≤ r. Let D(r,s) be the diameter.

**Theorem.** Let 1 ≤ r < s with gcd(r+s, 2r) = 1.
1. (Lower bound, every s > r.) D(r,s) ≥ (2 + |t|/r)·s − 2r − 2.
   In fact the cells P = (0, 2s−1) and Q = (0, (s+r−1) mod 2r) are at least that far apart.
2. (Upper bound, s ≥ 2r.) D(r,s) ≤ (2 + |t|/r)·s + C·r for an absolute constant C (about 30 with the
   bookkeeping below).

So for fixed r, D(r,s) = (2 + |t|/r)·s + O_r(1). For r < s < 2r the board has fewer than 12r² cells, so the
error term only matters for s ≥ 2r, where it is O(r) uniformly. This is the asymptotic answer to Knuth's question.
The exact value of D(r,s) stays open.

Examples: r = 1 gives slope 3 (exactly D = 3s − 1 by computation); s ≡ r ± 1 (mod 2r) gives slope (2r+1)/r, and
computation for r ≤ 10 gives exactly r·D = (2r+1)s + r ∓ 1 there once s is past one period.

**What Lean checks.** Part 1 is fully formalised (Lean 4 with Mathlib, folder lean/). It uses Knuth's own graph:
cells Fin (r+s) × Fin (2s), adjacent when (|dx|, |dy|) = (r, s) or (s, r). Under the hypotheses 1 ≤ r < s and
Nat.Coprime (r+s) (2r):
- `KD.walk_lower_bound`: every walk from P to Q has length M with (2r + |t|)·s ≤ r·M + 2r² + 2r;
- `KD.dist_lower_bound`: the same for the graph distance, given that P and Q are connected (Knuth's Theorem 1, not formalised).

Only the standard axioms are used (propext, Classical.choice, Quot.sound); no sorry, no native_decide.
Part 2 is a hand proof only; the Lean proof is incomplete.

## Structure of the board

Columns x ∈ [0, r+s), rows y ∈ [0, 2s).

- A move with dx = ±r has dy = ±s ("s-step"); a move with dx = ±s has dy = ±r ("gate").
- An s-step from row y must go to y + s if y < s and to y − s if y ≥ s.
- Every column has exactly two column-neighbours, and the columns form one cycle u_i = r·i mod (r+s).
  Lift the column index to ℓ ∈ ℤ along this cycle; every move changes ℓ by ±1.
- Write x = ρ + r·j with ρ = x mod r (the class). Class ρ is a path of columns ρ, ρ + r, …, ρ + a_ρ·r joined by
  s-steps (a "gap" with a_ρ = ⌊(r+s−1−ρ)/r⌋ s-steps, which is ⌊s/r⌋ or ⌈s/r⌉). Its top column is ≥ s and its
  bottom column is < r; the r gates join the top of class c to the bottom of class c − s (mod r).
  Columns r ≤ x < s are interior: both neighbours lie in the same gap.
- With s = (2q+1)r + t, a_ρ = 2q + 2 for exactly |t| classes (ρ < t if t > 0, ρ ≥ r + t if t < 0); the other
  r − |t| gaps have odd length 2q + 1.

For a walk let K = (#up s-steps) − (#down s-steps), E_g = net number of up gates minus down gates, and
Δy, Δℓ the changes of row and lifted column.

- Height: Δy = s·K + r·E_g.
- Invariant: ψ = y + r·ℓ changes by ±(s ± r) ≡ ±t, or by 0, modulo 2r: an s-step changes ψ by κ(s − r) with
  κ = ±1 its K-contribution, and a gate changes ψ by a multiple of 2r. Hence Δy + r·Δℓ ≡ (s − r)·K (mod 2r).
- Parity: each up/down s-step changes ℓ by ±1, so K ≡ (#s-steps) (mod 2).

## Proof of the lower bound

Let p be a walk of length M from P = (0, 2s−1) to Q = (0, y_Q), y_Q = (s+r−1) mod 2r. Then
D := −Δy = 2s − 1 − y_Q satisfies D ≡ s − r (mod 2r) and 2s − 2r ≤ D ≤ 2s − 1.

**Step 1 (equal flow through every gate).** For a class ρ let S_ρ be the signed number of s-steps inside class ρ
(+1 when j increases) and g_ρ (resp. g'_ρ) the signed number of gate moves whose top (resp. bottom) cell lies in
class ρ (+1 when moving from top to bottom). The potentials J_ρ = [class ρ]·j and J'_ρ = [class ρ]·(j − a_ρ)
telescope along the walk and give S_ρ = a_ρ·g_ρ = a_ρ·g'_ρ, because P and Q lie in the same column. So g_ρ = g'_ρ.
The bottom class of the gate with top class c is f(c) ≡ c − s (mod r), and f is injective, so g'_{f(c)} = g_c,
hence g_{f(c)} = g_c. Since gcd(r, s) = 1 the map c ↦ c − s (mod r) has one orbit, so every g_ρ equals one
integer w. Therefore the signed number of gate moves is r·w, and from the column balance r·(signed s-steps) =
s·(signed gates) the signed number of s-steps is s·w. Also Δℓ = (r+s)·w.

**Step 2 (w odd, K ≡ r − 1 mod 2r).** By parity K ≡ s·w (mod 2). The invariant gives
−D + r(r+s)w ≡ (s − r)K (mod 2r). If w were even, K would be even and the left side odd (D ≡ s − r is odd):
impossible. So w is odd; then r(r+s)w ≡ r (mod 2r) (r + s is odd), and (s − r)(K + 1 − r) ≡ 0 (mod 2r).
As gcd(s − r, 2r) = 1, K ≡ r − 1 (mod 2r).

**Step 3 (counting moves).** Let A = ⌊s/r⌋, so r·A ≥ s − r + 1 and a_ρ ≥ A for every ρ.
- |w| ≥ 3: every gap is fully crossed at least |w| times net and every gate at least |w| times net, so
  M ≥ (signed s-steps) + (signed gates) in absolute value = (r+s)|w| ≥ 3s + 3r ≥ (2r + |t|)s/r.
  (This is the "whole laps" count, 3(r+s) moves.)
- |w| = 1. The s-steps in even gaps have signed total w·Σ_{even ρ} a_ρ, of absolute value ≥ |t|·A.
  On odd gaps use the potential Φ = −A·μ + [a_ρ odd]·(A/a_ρ)·τ·j, where τ = +1 if (y < s ⇔ j even) and −1
  otherwise (τ is constant along a gap) and μ = τ·[j odd]; Φ vanishes at both ends of every gap. With
  θ = [s-step in an odd gap]·(A/a_ρ)·τ·(±1), one checks θ = A·κ + ΔΦ on every move, so Σθ = A·K.
  On every move |θ ± ε| + |η| ≤ 1, where ε = ±1 on s-steps in even gaps and η = ±1 on gates. Choosing the sign,
  M ≥ A·|K| + |t|·A + |E_g|, and r·|E_g| = |D + sK|.
  - K = r − 1: r·M ≥ (s − r + 1)(r − 1 + |t|) + D + s(r − 1).
  - K = −(r + 1): r·M ≥ (s − r + 1)(r + 1 + |t|) + s(r + 1) − D.
  - |K| ≥ 3r − 1: r·M ≥ (s − r + 1)(|K| + |t|) + s|K| − D.
  With 2s − 2r ≤ D ≤ 2s − 1 and 1 ≤ |t| ≤ r, each case gives r·M ≥ (2r + |t|)s − 2r² − 2r.

This is exactly the argument checked in Lean (files Flow.lean, Potential.lean, Arith.lean, Main.lean).
A breadth-first search confirms d(P, Q) ≥ the bound for all 167 admissible (r, s) with r ≤ 7, s < 60
(check_lower_pair.py); the pair is within O(r) of the true diameter, e.g. (r,s) = (7,54): d(P,Q) = 143, D = 144.

## Proof of the upper bound (s ≥ 2r)

Let u = s/r. A *gate vertex* is a cell in the top or bottom column of its gap; it sits next to one gate.

**Claim G (gate vertex to gate vertex).** If P, Q are gate vertices, d(P,Q) ≤ (2r + |t|)u + 12r + 8.

*Routes.* Number the gates around the cycle, P at gate i, Q at gate j. Route F goes forward through the f_F gaps
between them, route B backward through the other f_B = r − f_F. Let o_R be the number of odd gaps on route R and
e_R = f_R − o_R ≤ |t|. A walk along R with no extra lap has K ≡ o_R (mod 2), and the invariant forces K ≡ κ_R
(mod 2r). Since κ_B ≡ κ_F + r and o_F + o_B = r − |t|, exactly one of F, B is parity-feasible; call it R. Along R,
K can be any integer ≡ κ_R (mod 2r).

*The walk.* (i) Cross the gaps of R in order. At each gate visited, oscillate c_j times (odd at passing gates,
even at the end gates and at turning points), changing y by D_j with D_j ≡ c_j r (mod 2r) and
c_j ≤ |D_j|/r + 4 (up to 4 extra moves per gate visit to fit the residue; shifting a planned height to its residue
changes two neighbouring D_j by at most 2r). (ii) To add two to the number of odd crossings, "bounce" on an odd
gap of R: cross it, oscillate an even number of times at its far gate, cross back, oscillate at its near gate,
cross again. (iii) Give the first |K| odd crossings the sign of K (enter an odd gap in the low half for +1, in the
high half for −1) and let any further odd crossings alternate.

*Heights.* The gates must change y by D_G = Δy − sK in total. If K ≥ 1 and D_G ≤ 0, put the height before the
first + crossing at min(y_P, s − 1) and at s − 1 before the others; all gate changes are then descents, of total
|D_G|. (K = 1 needs y_Q ≤ y_P + s, which is D_G ≤ 0; for K ≥ 2, D_G < 0 automatically.) For K = 1 with
D_G > 0, climb after the crossing (y_P < s); for K = 0, climb |Δy| at the end; K < 0 is the mirror image.
The residues D_j ≡ c_j r (mod 2r) are consistent by the invariant. Keeping every planned height at least 2r from
the boundaries of its half needs every residue mod 2r inside [0, s) and [s, 2s): this is where s ≥ 2r is used.

*Cost.* Gap crossings cost at most (f_R + 2b)(u + 1) moves (b bounces); gates cost at most |D_G|/r plus 4 per
visit, with at most f_R + 2b + 2 ≤ 3r + 2 visits. So d ≤ u·(f_R + 2b + |K − δ|) + O(r), δ = Δy/s ∈ (−2, 2).

*Choice of K.* Take K ≡ κ_R with |K| ≤ r (sign of δ if |K| = r).
- o_R ≥ 1 and |K| ≥ o_R: 2b = |K| − o_R, coarse cost e_R + |K| + |K − δ| ≤ e_R + 2|K| + |δ|, which is
  < e_R + 2r for |K| ≤ r − 1 and = e_R + 2r − |δ| for |K| = r. Both are ≤ 2r + |t|.
- |K| < o_R: then |K| ≤ o_R − 2 ≤ r − |t| − 2 by parity, cost ≤ f_R + |K| + 2 ≤ 2r − |t|.
- o_R = 0 and K ≠ 0 (all gaps of R even): walk from the nearer end of R to the nearest odd gap past h even gaps,
  bounce there |K|/2 times, and return. The even gaps beside R number h₁ + h₂ ≤ |t| − f_R and h = min(h₁, h₂),
  so f_R + 2h ≤ |t| and the cost is ≤ |t| + 2r. (r = 1 has K ≡ 0 always.)
Adding the O(r) terms gives Claim G.

**Interior endpoints.** If P is interior to the gap path A…B (p_A moves to A, p_B to B, p_A + p_B = a_ρ) and Q
likewise on A′…B′, every walk leaves a gap through one of its ends, so d(P,Q) ≤ p_X + q_{X′} + d(X, X′) for each
corner (X, X′). The coarse cost of a corner route is e + max(o, |K|) + |K − δ| (+2h for a detour). Since
|K| + |K − δ| = max(|δ|, |2K − δ|), the minimum over K ≡ c (mod 2r) is h(c, δ) = max(|δ|, ‖δ − 2c‖), with ‖x‖
the distance to 4rℤ. Let σ_P = ±1 be the K-contribution of crossing P's gap if it is odd (0 if even), and σ_Q
likewise. Crossing P's gap changes K and δ by σ_P, so with z = δ_{AA′} − 2c_{AA′} ≡ 2r + w (mod 4r),
w ∈ (−2r, 2r]: δ_{XX′} − 2c_{XX′} = z + v_{XX′} with v_{AA′} = 0, v_{BA′} = σ_P, v_{AB′} = −σ_Q,
v_{BB′} = σ_P − σ_Q, and h_{XX′} ≤ max(2, 2r − |w + v_{XX′}|). If the optimal K has |K| < o the corner value is
≤ e + 2o ≤ 2r − |t| + 2 ≤ 2r + |t|, so assume the main case, cost e + h.
1. Both gaps odd, different gaps: pair AA′ with BB′ if σ_P ≠ σ_Q, or AB′ with BA′ if σ_P = σ_Q. In each pair the
   partial lengths sum to 2 and the v's differ by 2, so |w + v₁| + |w + v₂| ≥ 2 and the smaller corner value is
   ≤ e + 2r ≤ 2r + |t|. The odd gap next to every corner is available for bouncing.
2. P's gap even, Q's odd: h_{AX′} = h_{BX′} and e_{AX′} = e_{BX′} + 1 ≤ |t|; take X = B and pair over X′ as in 1.
3. Both even, different gaps: corner BA′ costs e₀ + h + 2 with e₀ ≤ |t| − 2. If a detour is needed, let h₁, h₂
   be the even runs beyond the two gaps (e₀ + h₁ + h₂ ≤ |t| − 2); corners AA′ and BB′ cost at most
   e₀ + 1 + 2h₁ + p_A + q_{A′} and e₀ + 1 + 2h₂ + p_B + q_{B′}, whose sum is ≤ 2|t|, so one is ≤ |t|.
4. Same gap: the no-lap family or the lap family is parity-feasible (exactly one). Lap family, odd gap: the routes
   AB′, BA′ cross r − 1 gaps and AA′, BB′ cross r, with common e; pair as in 1. Lap family, even gap: AB′ and BA′
   cost e* + h + partials with e* ≤ |t| − 1 and the four partials summing to 2, so one is ≤ |t| + 2r. No-lap
   family, odd gap: e = 0, bounce on the gap itself, pair as in 1. No-lap family, even gap: with h₁ + h₂ ≤ |t| − 1
   the corners AA′, BB′ cost p_A + q_{A′} + 2min(h₁, 1 + h₂) and ≤ p_B + q_{B′} + 2h₂, with sum ≤ 2|t|.
   Q on P's own path: d ≤ a_ρ.
5. Mixed case (one endpoint a gate vertex, one interior): take partial 0 on the gate side. If the interior cell's
   gap is odd, pair the two corners with v ∈ {0, −σ} as in 1. If it is even, use the nearer corner (e ≤ |t| − 1,
   partial ≤ 1), or, when the route needs a detour, the sum of the two detour corners as in 3; both give ≤ |t|.

In every case the coarse cost is ≤ 2r + |t|, so d(P, Q) ≤ (2r + |t|)·u + O(r). The O(r) collects: at most 2 moves
per gate visit for gate parity, 2 per visit for residue adjustment, at most 4r + 2 gate visits, ≤ 2 per partial
for rounding a_ρ to u, ≤ 1 per gap crossing; none is of order s/r. This proves part 2.

## Numerical evidence

Exact all-pairs BFS (diam.c) for r ≤ 14: on each class of s mod 2r, D(s + 2r) − D(s) = 2(2r + |t|) once s is past
about one period, matching the slope. An independent check of 98 boards (r = 2…9, s ≤ 50) gave
(D − (2 + |t|/r)s)/r in [−0.49, 1.64] for s ≥ 2r and in [1.23, 3.54] for s < 2r.

## What stays open

- The exact diameter. The constant c(r, t) = r·D − (2r + |t|)s is r ∓ 1 for t = ±1 (computed, r ≤ 10, not proved);
  for other t it is irregular (t = 3: −1, −4, −2, −1, 1 for r = 4, 5, 7, 8, 10).
- A Lean proof of the upper bound (about 8–12 hours of work by our estimate) and of Knuth's connectivity theorem.
- Small s (r < s < 2r), where the diameter is irregular (s = r + 1 gives 6r − 1 in the data).

## Earlier work

Knuth (1994) poses the question. Beluhov (arXiv 2109.09326, 2104.13017) settles or studies Knuth's other leaper
questions (biconnectivity, projection graphs) but not the diameter. Searches of GitHub issues, code and READMEs,
isitsolved/journal and the web found no claim on the diameter question as of 31 December 2026.

## Files

- lean/ (Lean 4.36 + Mathlib): Defs, Sums, Steps, Classes, Potential, Flow, Arith, Main; 930 lines.
- check_lower_pair.py: BFS check of the lower-bound pair. diam.c, d.py, diam.json: diameter data.
