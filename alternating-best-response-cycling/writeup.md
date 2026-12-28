# Alternating Blackwell best responses can cycle in perfect-information stochastic games

**AI-assisted proof (Claude)**

## The question

Bakshi and Sinha, *On zero-sum two person perfect information stochastic games* (arXiv:2302.07151, 2023), Section 4, propose the following algorithm for undiscounted (limiting average) zero-sum stochastic games with perfect information:

1. Choose a pure stationary strategy g₀ for player II; k = 0.
2. Let f_k be a Blackwell optimal strategy for player I in the Markov decision process obtained by fixing g_k.
3. If g_k is Blackwell optimal for player II against f_k, stop.
4. Otherwise let g_{k+1} be a Blackwell optimal strategy for player II against f_k, set k = k + 1 and go to step 2.

The paper states: "It is obvious that this is a finite step algorithm and it terminates in finite time by the conjecture 8.1 of Raghavan and Syed (2002)."

Google DeepMind's Lean library `formal-papers` (module `PaperLib/Probability/MarkovGame/Blackwell.lean`, used by its formalisation of arXiv:2302.07151) states this as an open conjecture, `RaghavanSyedBlackwellTerminationConjecture`: in every finite two-player zero-sum stochastic game of perfect information, every sequence of alternating pure Blackwell best responses (as above) reaches a pair of mutual Blackwell best responses after finitely many steps. Its README says that this conjecture "remains open in general", and the termination theorems for the algorithm take it as a hypothesis.

## Result

**The statement is false.** There is a game with 4 states and 2 actions per state where the algorithm cycles forever, even though every best response along the way is unique.

### The game

States 0 and 3 belong to player I (maximiser); states 1 and 2 belong to player II (minimiser). Each state has two actions, 0 and 1. The table gives the reward, then the next-state distribution.

| state (owner) | action 0 | action 1 |
|---|---|---|
| 0 (I) | reward 2, stay at 0 | reward −4, go to 2 or 3 (½ each) |
| 1 (II) | reward 0, go to 3 | reward 0, stay at 1 |
| 2 (II) | reward 3, go to 0 | reward 3, go to 1 or 3 (½ each) |
| 3 (I) | reward −5, go to 2 or 3 (½ each) | reward 4, go to 1 or 3 (½ each) |

Write a pure strategy as the actions at its owner's two states:

- f_A: action 0 at states 0 and 3.
- f_B: action 1 at states 0 and 3.
- g_A: action 1 at state 1, action 0 at state 2.
- g_B: action 0 at state 1, action 1 at state 2.

### The cycle

- Against g_A, player I's only Blackwell optimal pure strategy is f_A.
- Against f_A, player II's only one is g_B, so g_A is not a best response to f_A.
- Against g_B, player I's only one is f_B.
- Against f_B, player II's only one is g_A, so g_B is not a best response to f_B.

So, starting from g₀ = g_A (or from g₀ = action 0 at both of player II's states), the algorithm runs through (f_A, g_A), (f_B, g_B), (f_A, g_A), ... forever, and the stopping test in step 3 never succeeds. The game does have a saddle point in pure strategies: player I plays action 1 at state 3 and action 0 at state 0, and player II plays action 1 at both of their states. Only the fourth starting choice of g₀ reaches it.

Why it cycles, in mean-payoff terms: against g_A, state 1 is a trap worth 0, so player I keeps the safe loop at state 0 (gain 2). Player II answers by sending state 1 to state 3, where player I's strategy now loses (gain −2). Player I then switches to the 4-reward action at state 3 (gain 8/3). Player II answers by turning state 1 back into the trap, and player I's loop at state 0 is again the better choice.

### Proof

For each of the four pure profiles (f_A, g_A), (f_A, g_B), (f_B, g_B) and (f_B, g_A), the normalised discounted value V_γ = (1 − γ)(I − γP)⁻¹r is an explicit rational function of γ. Two of them:

- V(f_A, g_A) = (2, 0, 3 − γ, (13γ − 10 − γ²)/(2 − γ)).
- V(f_B, g_B) = ((γ³ + 9γ² + 22γ − 16)/(2(γ + 2)), 8γ/(γ + 2), (γ² + γ + 6)/(γ + 2), 8/(γ + 2)).

**Optimality.** A pure strategy whose value satisfies the Bellman optimality inequalities at a fixed γ is optimal at that γ against every randomised stationary strategy. If D = V − W, where W is the value of the competing strategy, then D ≥ γ P_W D, and a minimum principle gives D ≥ 0. So Blackwell optimality follows when the inequalities hold for all γ in [9/10, 1). Each inequality reduces to one explicit rational function being nonnegative there, for example 12(1 − γ)/(2 − γ) ≥ 0 and (21γ − γ² − 18)/2 ≥ 0.

**Non-optimality.** At state 1:

- V(f_A, g_B) − V(f_A, g_A) = 2γ(3γ − 10)/(γ² + 2γ + 4) < 0.
- V(f_B, g_A) − V(f_B, g_B) = −8γ/(γ + 2) < 0.

Both hold for every γ in (0, 1), so player II strictly gains by switching at discount factors arbitrarily close to 1.

## Lean verification

`lean/AlternatingBestResponse.lean` (847 lines; Lean 4.36.0 with Mathlib) proves

```lean
theorem RSCounter.not_raghavanSyedBlackwellTerminationConjecture :
    ¬ RaghavanSyedBlackwellTerminationConjecture
```

Nothing is assumed (axioms: `propext`, `Classical.choice`, `Quot.sound`), and it compiles in about 15 seconds. The file restates the library's definitions word for word, with no PaperLib import: `IsProbDist`, `IsStateDepPolicy`, `stateDepPurePolicy`, `stateDepMDPMatrix`, `stateDepMDPReward`, `stateDepDiscountedValue` (via the matrix inverse), `IsBlackwellOptimalPolicy`, `IsBlackwellMinOptimalPolicy`, `IsPerfectInfoPartition`, `IsMutualBlackwellBestResponse`, `IsBlackwellBestResponseOrbit`, `HasBlackwellBestResponseTermination` and `RaghavanSyedBlackwellTerminationConjecture`.

General lemmas, valid for any finite Markov decision process:

- `nonneg_of_sub_harmonic` (minimum principle).
- `isUnit_one_sub` (I − γP is invertible).
- `value_bellman` and `value_eq_of_bellman` (the value solves the Bellman equation, and is its only solution).
- `blackwell_of_bellman` (Bellman inequalities near γ = 1 give Blackwell optimality against all randomised policies).
- `not_blackwell`.

For the game itself:

- `bellAA`, `bellAB`, `bellBB`, `bellBA`: the closed-form values.
- `optAA` and the others: the optimality inequalities.
- `opt_fA_gA`, `opt_gB_fA`, `opt_fB_gB`, `opt_gA_fB`, `not_opt_gA_fA`, `not_opt_gB_fB`.
- `orbit_valid`, `orbit_never_mutual`, `no_termination`.

`check.py` recomputes every pure Blackwell best response exactly, with sympy, and confirms that they are unique along the cycle.

## Earlier claims and context

- Searches of GitHub (repositories, code, issues), Z. He's catalogue of Zenodo titles and the web found no earlier claim about this statement. The only hits for the conjecture's name are the DeepMind formalisation files.
- We could not read Raghavan and Syed's paper (Math. Programming 95 (2003) 513–532). It is therefore unclear whether their own "Conjecture 8.1" says what Bakshi and Sinha use it for. Its abstract (the only part we could open) describes a policy-improvement algorithm for *discounted* perfect-information games. Their algorithm improves one state at a time and is proved to terminate, so it is a different algorithm. What is refuted here is the termination claim for the alternating algorithm, in the form stated by Bakshi and Sinha and by the formal library.
- It is well known that naive strategy-iteration schemes for stochastic games can fail to converge or can cycle; see, for example, Condon (1993) on simple stochastic games, and Akian, Cochet-Terrasson, Detournay and Gaubert (arXiv:1208.0446) on degenerate iterations. So the phenomenon is not surprising. We did not find this particular algorithm, or an explicit counterexample to it, in the sources we could read.
- The existence result of Bakshi and Sinha (pure stationary optimal strategies) is not affected. Only the algorithm's termination is.
- Small searches found no cycle in deterministic games (mean-payoff games) with up to 5 states, or in stochastic games with 3 states. Whether alternating Blackwell best responses always terminate in deterministic games is left open.
