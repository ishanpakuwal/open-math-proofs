# Iterated regret minimization can need more than max |Aᵢ| rounds

**AI-assisted proof (Claude)**

## The question

Halpern and Pass, *Iterated Regret Minimization: A New Solution Concept* (IJCAI 2009; Games and Economic Behavior 2012; arXiv 0810.3023), define the deletion operator RM: given product sets of strategies S = S₁ × ⋯ × Sₙ, each player keeps exactly the strategies in Sᵢ whose maximum regret

regretᵢ(aᵢ) = max over a₋ᵢ ∈ S₋ᵢ of ( max over bᵢ ∈ Sᵢ of uᵢ(bᵢ, a₋ᵢ) − uᵢ(aᵢ, a₋ᵢ) )

is smallest. Starting from all strategy profiles A, they iterate RM. For pure strategies they note that at most |A₁| + ⋯ + |Aₙ| rounds can delete something, say they know no example that needs more than max(|A₁|, …, |Aₙ|) rounds, and write (Section 3.4):

> We conjecture that, in fact, the process converges after at most max(|A₁|, …, |Aₙ|) steps, both with pure and mixed strategies, but we have not proved this.

## Result

**The conjecture is false for pure strategies.** In the 3 × 3 game below (rows: player 1, columns: player 2, entries (u₁, u₂)) the process needs 4 steps, while max(|A₁|, |A₂|) = 3:

```
        c0     c1     c2
r0    (1,0)  (8,7)  (2,2)
r1    (7,1)  (8,2)  (0,7)
r2    (1,7)  (4,6)  (6,6)
```

Check by hand (regret of player 1 uses the column maxima over the remaining rows; of player 2, the row maxima over the remaining columns):

1. All strategies. Player 1: column maxima 7, 8, 6; regrets r0 = max(6, 0, 4) = 6, r1 = max(0, 0, 6) = 6, r2 = max(6, 4, 0) = 6, so all rows stay. Player 2: row maxima 7, 7, 7; regrets c0 = max(7, 6, 0) = 7, c1 = max(0, 5, 1) = 5, c2 = max(5, 0, 1) = 5. Column c0 is deleted.
2. Rows {r0, r1, r2}, columns {c1, c2}. Player 1: maxima 8, 6; regrets 4, 6, 4, so r1 is deleted. Player 2: row maxima 7, 7, 6; regrets c1 = max(0, 5, 0) = 5, c2 = max(5, 0, 0) = 5; both stay.
3. Rows {r0, r2}, columns {c1, c2}. Player 1: maxima 8, 6; regrets 4, 4; both stay. Player 2: row maxima 7, 6; regrets c1 = 0, c2 = 5, so c2 is deleted.
4. Rows {r0, r2}, column {c1}. Player 1: regrets 0 (r0) and 4 (r2), so r2 is deleted.
5. (r0, c1) is stable.

So RM³(A) = {r0, r2} × {c1} differs from RM⁴(A) = {r0} × {c1} = RM⁵(A).

**More rounds.** The 4 × 4 game

```
(7,6) (4,5) (4,1) (2,2)
(5,3) (6,5) (0,1) (5,1)
(6,3) (6,3) (0,0) (4,7)
(5,4) (5,2) (0,2) (6,2)
```

needs 6 = |A₁| + |A₂| − 2 steps, the most any 4 × 4 game can need (every step that changes something deletes at least one strategy, and each player keeps at least one). A 5 × 5 game needing 7 steps is in the Lean file.

**The excess grows without bound, already for two players.** For every k ≥ 1 there is a (k+1) × (k+1) game that needs exactly 2k steps, again the most possible, while max |Aᵢ| = k + 1. So the excess over the conjectured bound is k − 1. Number the strategies 0, …, k and put L(t) = k + 1 − t. All payoffs are 0 except

- player 1 (rows): u₁(t, t) = L(t) and u₁(t, 0) = −L(t) for t ≥ 1;
- player 2 (columns): u₂(0, t) = −L(t) for t ≥ 1, and u₂(t − 1, t) = L(t) for t ≥ 2.

Step 2t − 1 deletes column t and step 2t deletes row t, so after step 2k only (row 0, column 0) is left. At step 2t − 1, with rows and columns {0, t, …, k} left, every row has regret L(t), so no row goes, while column t has regret L(t) and every other column has regret L(t + 1). At step 2t, with columns {0, t + 1, …, k}, row t has regret L(t) and every other row L(t + 1), while all columns tie at L(t + 1). The Lean file checks this for every k (`fam_steps`, `fam_refutes`); `two_player_family_check.py` recomputes it for k ≤ 11.

**More players.** With n players and two strategies each (max |Aᵢ| = 2), let player 1 be paid its own strategy (0 or 1) and player j ≥ 2 be paid 1 when its strategy equals player j − 1's. Each step fixes one more player at strategy 1, so the process needs exactly n steps (`chain_steps`, `chain_refutes` for n ≥ 3).

**Mixed strategies (not formalised).** For the mixed half of the conjecture the counterexamples above do not carry over: with mixed strategies the 3 × 3 game settles after 1 step (exact computation, both players end at (1/2, 1/2) on two strategies), and random 3 × 3 games needed at most 2 steps in 3,000 trials. One reason: a player's remaining set is convex, so if all of it ties at some regret, that regret is 0 and the player never deletes again; a player can only delete in an unbroken run of first steps. The two-player family above relies on players alternating, so it does not transfer. The mixed half stays open here.

## Lean

`lean/IteratedRegretMinimization.lean` (Lean 4.36.0, Mathlib) defines finite strategic games with integer utilities for any finite set of players, the regret, the operator RM and its iterates exactly as in the paper, and the conjecture for pure strategies (`IRM.Conjecture`: RM^(M+1)(A) = RM^M(A) with M = max |Aᵢ|). It proves

- `IRM.le_regret`, `IRM.regret_attained`: the defined regret is the paper's maximum regret;
- `IRM.not_conjecture : ¬ IRM.Conjecture`, via `G3_not_converged` (RM⁴ ≠ RM³) and `G3_converged` (RM⁵ = RM⁴);
- `G4_not_converged`, `G4_converged` (exactly 6 steps) and `G5_not_converged`, `G5_converged` (exactly 7 steps);
- `fam_steps (1 ≤ k)`: the (k+1) × (k+1) two-player game above changes at step 2k and is stable after it; `fam_refutes (2 ≤ k)`: it has not converged after max |Aᵢ| = k + 1 steps;
- `chain_steps (1 ≤ n)` and `chain_refutes (3 ≤ n)`: the n-player game with two strategies each needs exactly n steps.

The fixed games are checked by `decide` in the kernel; the two families are proved for every size by hand-written proofs. Compiles in about 16 s with no errors; `#print axioms` gives only propext, Classical.choice, Quot.sound.

## Earlier claims

None found (28 December 2026). We searched GitHub (repositories, code and issues), large collections of AI-written results, DataCite (Zenodo, deleted records included) and the web. The version of the journal paper on Halpern's web page still states the conjecture. OpenAlex lists 93 works that cite the paper. We looked through nearly all the titles and checked the ones most likely to discuss the number of rounds, some of them through an automated page reader. None of those mentions the conjecture. Two could not be opened: Luo, Qian and Qu, *Iterated elimination procedures* (2019), and Chatkupt's thesis *Least-squares regret and partially strategic players* (LSE, 2015).
