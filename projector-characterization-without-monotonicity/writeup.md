# Projectors are characterised by ∇(½‖x − Tx‖²) = x − Tx alone: monotonicity can be dropped

**AI-assisted proof (Claude)**

**Source.** H. H. Bauschke, M. N. Bùi, X. Wang, "On sums and convex combinations of projectors onto convex sets", J. Approx. Theory 242 (2019) 31–57; arXiv 1802.02287 (v2 read).

Their Theorem 3.2: for T : H → H and f := ½‖(Id − T)(·)‖², T is the projector onto a nonempty closed convex set **iff** T is monotone, f is Gâteaux differentiable on H, and ∇f = Id − T.

> **Open Problem 3.4.** "We do not know whether the monotonicity of T can be omitted in Theorem 3.2."

Remark 3.5 of the paper suggests looking for a counterexample, and notes that g = ‖x − Tx‖ solves the eikonal equation ‖∇g‖ = 1 off Fix T.

## Answer: yes, it can be omitted

**Theorem.** Let H be a real Hilbert space and T : H → H any map. If f = ½‖x − Tx‖² is Gâteaux differentiable on H with ∇f = Id − T, then T is monotone. Hence T = P_C for the nonempty closed convex set C = Fix T = ran T. This is proved directly (Step 4) and also follows from Theorem 3.2.

No continuity of T is assumed.

## Proof

Write g(x) = ‖x − Tx‖ = √(2f(x)) and C = Fix T = {g = 0}.

**Step 1 (g is 1-Lipschitz).** Fix x, v and set k(t) = f(x + tv). By hypothesis k is differentiable, with k′(t) = ⟨w_t, v⟩ where w_t = (x + tv) − T(x + tv). So |k′| ≤ ‖w_t‖‖v‖ = √(2k)‖v‖. For η > 0 the function h_η = √(2k + η²) is differentiable with |h_η′| ≤ ‖v‖, so it is ‖v‖-Lipschitz. Also g(x + tv) ≤ h_η(t) ≤ g(x + tv) + η. Letting η → 0 gives |g(y) − g(x)| ≤ ‖y − x‖. In particular g is continuous, C is closed, and g ≤ d_C.

**Step 2 (g = d_C, and C ≠ ∅).** Fix x and ε ∈ (0,1). Ekeland's variational principle for the continuous function g ≥ 0 gives z with g(z) + ε‖z − x‖ ≤ g(x), and g(w) + ε‖w − z‖ ≥ g(z) for all w.

Suppose g(z) > 0. Set u = (z − Tz)/g(z), so ‖u‖ = 1. For small s > 0, g(z − su) ≥ g(z) − εs ≥ 0. Squaring gives f(z − su) ≥ f(z) − εs·g(z). But the Gâteaux derivative of f at z in direction −u is ⟨z − Tz, −u⟩ = −g(z). Dividing by s and letting s ↓ 0 gives −g(z) ≥ −ε g(z), which is a contradiction.

So z ∈ C and ‖z − x‖ ≤ g(x)/ε. Letting ε ↑ 1 gives d_C(x) ≤ g(x). With Step 1, g = d_C and f = ½d_C².

(This is the same device as the paper's Proposition 3.6, which shows Fix T ≠ ∅, used here at every point.)

**Step 3 (T is monotone).** Let ψ = ½‖·‖² − f. Because g ≤ ‖· − c‖ for c ∈ C, we have ψ(p) ≥ ⟨p, c⟩ − ½‖c‖². Because g = d_C, this bound is attained up to any η > 0 by some c ∈ C. So ψ = sup_{c∈C} (⟨·, c⟩ − ½‖c‖²) is convex, and it is Gâteaux differentiable with ∇ψ = T. The gradient inequality ψ(y) − ψ(x) ≥ ⟨Tx, y − x⟩ follows along the segment from x to y. Adding it with x and y swapped gives ⟨Tx − Ty, x − y⟩ ≥ 0.

**Step 4 (C is convex, so T = P_C; no appeal to Theorem 3.2 needed).** With y = Tx, Step 3 gives g(Tx) = 0. So T is idempotent, ran T = C, and Tx is a nearest point of C to x.

Now let c₁, c₂ ∈ C and p = a c₁ + b c₂ with a, b ≥ 0 and a + b = 1. By Step 3's lower bounds, ψ(w) = K − ⟨w, p⟩ + ½‖w‖² − f(w) ≥ 0, where K = a‖c₁‖²/2 + b‖c₂‖²/2. Also ψ is continuous, with Gâteaux derivative Tw − p. Ekeland with ε gives z such that ψ(z + sv) ≥ ψ(z) − εs‖v‖. Taking v = p − Tz gives −‖v‖² ≥ −ε‖v‖, so ‖p − Tz‖ ≤ ε with Tz ∈ C. Since C is closed, p ∈ C.

So C is closed and convex, and Tx is its nearest point, which is unique by the parallelogram law. Hence T = P_C.

## Lean 4 (Mathlib): COMPLETE

`lean/ProjectorMonotone.lean`, 445 lines, sha256 prefix 60fad3c81a99. It compiles with Lean 4.36.0 and Mathlib v4.36.0, has no `sorry`, and uses only the standard axioms (propext, Classical.choice, Quot.sound).

- The hypothesis `Gateaux T` says that for all x and v, t ↦ ½‖(x+tv) − T(x+tv)‖² has derivative ⟨x − Tx, v⟩ at 0. This is Gâteaux differentiability of f with ∇f = Id − T.
- `PBW.projector` proves that Fix T is closed and convex, that Tx ∈ Fix T, that ‖x − Tx‖ ≤ ‖x − c‖ for every c ∈ Fix T, and that T is monotone.
- `PBW.nearest_unique` proves that any nearest point of Fix T to x equals Tx, so T is the metric projection onto Fix T.
- E is any real complete inner-product space.
- Supporting lemmas: `ekeland` (proved from scratch, because this Mathlib has none), `line_lip`, `glip`, `ek_point`, `nearC`, `grad_ineq`, `main`, `fix_closed` and `fix_convex`.

## Remarks

- Finite dimensions can also be done another way. Everywhere-differentiable solutions of the eikonal equation are C^{1,1}, with straight characteristics (Caffarelli–Crandall 2010; see Nikolov–Thomas, arXiv 2409.01774, Prop. 4). That gives g = d_C, and the Bunt–Motzkin theorem then gives convexity. The Ekeland argument above avoids all of this and works in any Hilbert space.
- An alternative to Step 3 in Hilbert space: Step 2 makes d_C Gâteaux differentiable off C with unit gradient. Fitzpatrick (Bull. Austral. Math. Soc. 1980) then gives a continuous metric projection and convex C.
- The whole space matters. The paper's Remark 3.3 shows that on H ∖ {0} the conclusion fails. The Ekeland step needs the descent ray to stay in the domain.

## Claims search (1 Jan 2027)

- Searched: GitHub code search for the arXiv id and for the problem's wording, and code search in isitsolved/journal; issues; README search for the id; the READMEs of ml-optimization-frontiers, open-math-progress, MathNotSlop and open-math-proofs (the Bauschke hit there is a different question, Dykstra 2001.06747); He's index.csv; an OpenAlex title search; all 7 OpenAlex citers (Combettes 2209.06200 and Combettes's Acta Numerica 2310.08443 only cite it for other facts); web searches of the wording. Nothing claims an answer.
- The authors' version dated 25 January 2019 (on M. N. Bùi's web page) still states Open Problem 3.4 unchanged. Later-paper search: no paper by the three authors and no work on gradients of squared distance functions found that answers it. The Ekeland and Fitzpatrick tools used here are classical.
- Not read: the publisher's typeset JAT version (host blocked); the UBC 2018 thesis "On properties of projection operators associated with convex sets" (blocked); "On a lemma by Brézis and Haraux" (JAT 2025, not on arXiv).
