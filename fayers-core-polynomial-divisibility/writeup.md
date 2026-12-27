# Fayers' divisibility conjecture for (s, s+t, s+2t, …)-cores

**AI-assisted proof (Claude)**

## The question

A partition is an *(s, s+t, s+2t, …)-core* if none of its hook lengths is s + jt for j ≥ 0. Fayers conjectured (note "core-conj", cited in [KNS] as [8]) that for each t ≥ 1 there is a monic polynomial f_t(s) of degree t − 1, with non-negative integer coefficients, such that for every s ≥ 1 coprime to t the number of (s, s+t, s+2t, …)-cores is 2^(s−t) f_t(s)/t!.

W. J. Keith, R. Nath and J. A. Sellers, *On simultaneous (s, s+t, s+2t, …)-core partitions*, arXiv:2508.00074 (v2, 17 Dec 2025) [KNS], proved this as their Theorem 1.8. Their proof uses Maple's `sumrecursion` on the formula of Cho, Huh and Sohn. They found the polynomial

  f_t(s) = Σ_{m=1}^{t} L(t, m) (s+1)^(m−1),

where L(t, m) = (t!/m!) C(t−1, m−1) are the unsigned Lah numbers and x^(k) = x(x+1)…(x+k−1) is the rising factorial. They state the second half of Fayers' conjecture as still open:

> **Conjecture 1.14 (Fayers).** For t ≥ 2, f_t(s) is divisible by s + t + (−1)^t.

The same section ends: "Conjecture 1.14 remains open. Moreover, a combinatorial proof relating the Cho–Huh–Sohn formula to Theorem 1.8 would also be desirable."

## Results

**Theorem 1 (Conjecture 1.14).** For every t ≥ 2, the polynomial s + t + (−1)^t divides f_t(s) in ℤ[s].

**Theorem 2 (a short proof of the count, without computer algebra).** For coprime s, t ≥ 1, the number of (s, s+t, s+2t, …)-cores is

  N(s, t) = (1/s) · Σ_{j} 2^{z(j)} = (1/s) [u^t] (1 + 1/(1−u))^s,

where j runs over the weak compositions (j_1, …, j_s) of t into s parts and z(j) is the number of zero parts. This equals 2^(s−t) f_t(s)/t!, so it gives a proof of [KNS, Theorem 1.8] that needs no computer algebra.

Theorem 1 is a short argument once the polynomial of [KNS, Theorem 1.8] is known. The more substantial part is Theorem 2: a proof of the count itself without computer algebra. [KNS] ask for "a combinatorial proof relating the Cho–Huh–Sohn formula to Theorem 1.8". Theorem 2 goes around the Cho–Huh–Sohn formula instead of through it, so it does not answer that wish exactly. Theorem 1 does not depend on Theorem 2.

## Proof of Theorem 1

**Step 1: generating function.** Put x = s + 1 and w = z/(1−z). Since Σ_t L(t, m) z^t/t! = w^m/m!,

  Σ_{t≥1} f_t(s) z^t/t! = Σ_{m≥1} x^(m−1) w^m/m! =: Φ(w).

Here Φ'(w) = Σ_{k≥0} x^(k) w^k/k! = (1−w)^(−x), so Φ(w) = ((1−w)^(1−x) − 1)/(x − 1). With 1 − w = (1−2z)/(1−z) this gives

  f_t(s) = (t!/s) · [z^t] ((1−z)/(1−2z))^s   (t ≥ 1).    (1)

Identity (1) is known: OEIS A079638, which [KNS] cite, gives the generating function ((1−x)/(1−2x))^y for these coefficients (V. Jovovic, 2003). The proof below does not need (1), and neither does the Lean proof, which works directly with the sum. (1) is used in Theorem 2.

**Step 2: the value at s = −n.** Let n ≥ 1. At x = s + 1 = 1 − n we have x^(m−1) = (1−n)(2−n)…(m−1−n) = (−1)^(m−1) (n−1)!/(n−m)! for m ≤ n, and 0 for m > n. Since (t!/m!) (n−1)!/(n−m)! = (t!/n) C(n, m),

  n · f_t(−n) = t! · Σ_{m=1}^{t} (−1)^(m−1) C(t−1, m−1) C(n, m).    (2)

**Step 3: the alternating sum vanishes.** Write T(m) = (−1)^(m−1) C(t−1, m−1) C(n, m).

- *t even, n = t + 1.* The map m ↦ t + 1 − m is an involution of {1, …, t} with no fixed point, because t + 1 is odd. Since C(t−1, t−m) = C(t−1, m−1), C(t+1, t+1−m) = C(t+1, m) and (−1)^(t−m) = −(−1)^(m−1), it sends T(m) to −T(m). So the sum is 0.
- *t odd, n = t − 1.* The term m = t is 0, because C(t−1, t) = 0. On {1, …, t−1} the map m ↦ t − m is an involution with no fixed point, because t is odd, and it sends T(m) to (−1)^(t−m−1) C(t−1, m) C(t−1, m−1) = −T(m). So the sum is 0.

In both cases n = t + (−1)^t ≥ 1, so f_t(−t − (−1)^t) = 0 by (2). Since s + t + (−1)^t is monic, it divides f_t(s) in ℤ[s]. ∎

(For example, f_3 = (s+2)(s+7) and f_4 = (s+5)(s²+13s+18). In the checks, f_7 = (s+3)(s+6)(…) also has a second linear factor; we did not look into that.)

## Proof of Theorem 2

Use the abacus with s runners. Write B for the beta-set of λ (charge 0) and x(r), r ∈ ℤ/s, for its s-set: x(r) ≡ r mod s, and the beads on runner r are exactly the positions ≡ r below x(r), once λ is an s-core.

**Step 1: the core condition.** λ has a hook of length h exactly when some bead b has a gap at b − h. Since s itself is one of the forbidden lengths, λ is an s-core and its runners are flush. The top bead of runner r is at x(r) − s, and the forbidden length s + jt moves it to x(r) − 2s − jt, on runner r − jt. So λ is an (s, s+t, …)-core if and only if

  x(r) − x(r − jt) − jt ≤ s   for all r and all j ≥ 0.    (3)

Lower beads give weaker conditions, and j ≥ s reduces to j mod s, because going once around the cycle adds −st.

**Step 2: increments.** Since gcd(s, t) = 1, the runners 0, t, 2t, … form one cycle p_k = kt. Write x(p_{k+1}) − x(p_k) = t + s δ_k with δ_k ∈ ℤ. Then Σ_k δ_k = −t, and (3) says that every cyclic window of δ has sum ≤ 1.

**Step 3: a bijection.** The pairs (σ, j) with σ ∈ {0,1}^s, j ∈ ℕ^s, Σ j = t and j_k = 0 whenever σ_k = 1 correspond one-to-one to the δ with all cyclic window sums ≤ 1 and Σ δ = −t, via

  δ_k = σ_{k+1} − σ_k − j_{k+1}   (indices mod s).

Here σ_k = 1 means that a +1 step is still "open" at position k. A +1 in δ occurs exactly where σ jumps from 0 to 1. The next non-zero entry is where σ drops back, and it is ≤ −1. That local rule ("after each +1, the next non-zero entry is ≤ −1") is equivalent to all window sums being ≤ 1. Conversely, σ is recovered from δ by marking the positions after a +1 up to its partner. Equivalently, the transfer matrix of the window condition, M(u) = [[1/(1−u), u⁻¹], [u/(1−u), 1]], has rank one, and its trace is 1 + 1/(1−u), so the cyclic count is [u^t](1 + 1/(1−u))^s. That expression is the number of pairs (σ, j), namely Σ_j 2^{z(j)}.

Writing y(p_k) = x(p_k) − sσ_k gives y(p_{k+1}) − y(p_k) = t − s j_{k+1}, the usual increments of an (s, t)-core. So each (s, s+t, …)-core is an (s, t)-core s-set y plus s times a 0/1 vector σ supported on the flat steps of y.

**Step 4: rotation.** A pair (σ, j) determines x up to adding a multiple of s to all runners. The normalisation Σ_r x(r) = Σ_r r (charge 0) fixes x exactly when

  |σ| − Σ_{i=1}^{s−1} (s − i) j_i + (s−1)(t−1)/2 ≡ 0 (mod s).

Rotating (σ, j) by one place changes the left side by −t mod s. Since gcd(s, t) = 1, exactly one of the s rotations satisfies the condition. The rotations are distinct, because a pair of period d | s has (s/d) | t. So N(s, t) is 1/s times the number of pairs. This is the same rotation argument as in Fayers' proof of his Theorem 4.5, and as in [our proof of his Conjecture 4.8](../simultaneous-core-bipartitions-coprime/writeup.md).

**Step 5: the Lah form.** Since 1 + 1/(1−u) = (2−u)/(1−u), substituting u = 2z gives (1/s)[u^t]((2−u)/(1−u))^s = 2^(s−t) (1/s)[z^t]((1−z)/(1−2z))^s, which is 2^(s−t) f_t(s)/t! by (1). ∎

## Checks

- `checks/chk.py`: for t ≤ 15 it builds f_t from the Lah formula, compares it with (1), and confirms f_t(−t−(−1)^t) = 0. Every case passes. It also counts (s, s+t, …)-cores by brute force from hook lengths (15 coprime pairs with s ≤ 5, t ≤ 5) and compares with 2^(s−t) f_t(s)/t!. All match.
- `checks/win.py`: counts integer sequences δ with Σ δ = −t and all cyclic windows ≤ 1, for s ≤ 5 and t ≤ 6. Every count equals [u^t](1 + 1/(1−u))^s.

## Lean check

The whole claim, from the definition of hook lengths, is checked in Lean 4.36.0 with Mathlib v4.36.0. Nothing is assumed. The files are in `lean/`: `F114/` (about 970 lines) uses the partition, s-set and rotation library `Fayers/` from Fayers' Conjectures 4.6–4.8. `lake build` succeeds, there is no `sorry`, and `F114/Check.lean` shows only the standard axioms (propext, Classical.choice, Quot.sound) for the main theorems.

Definitions (`F114/Hook.lean`, `F114/Div.lean`):

- A partition is a weakly decreasing, eventually zero sequence of natural numbers.
- The hook length of the node (i, j) is arm + leg + 1: (λ_i − j − 1) plus the number of nodes below (i, j) in column j, plus 1.
- `IsCoreAP s t λ`: no node has hook length s + kt with k ≥ 0. `numCores s t` is the number of such partitions.
- `f t = Σ_{m=1}^t L(t,m) · (ascPochhammer (m−1)).comp (X+1)` in ℤ[X], with `L(t,m) = t!/m! · C(t−1, m−1)`, exactly as in [KNS, Theorem 1.8].

Main theorems (`F114/Final.lean`):

```lean
-- the count (KNS Theorem 1.8, Fayers' Conjecture 1.7)
theorem numCores_eq (s t : ℕ) (hs : 1 ≤ s) (ht : 1 ≤ t) (hcop : Nat.Coprime s t) :
    (numCores s t : ℚ) = (2 : ℚ) ^ s / 2 ^ t * (((f t).eval (s : ℤ) : ℤ) : ℚ) / t.factorial

-- Conjecture 1.14: the polynomial given by the count is unique, it is f t, and it is divisible
theorem fayers_conjecture_1_14 (t : ℕ) (ht : 2 ≤ t) (g : ℤ[X])
    (hg : ∀ s : ℕ, 1 ≤ s → Nat.Coprime s t →
      (numCores s t : ℚ) = (2 : ℚ) ^ s / 2 ^ t * ((g.eval (s : ℤ) : ℤ) : ℚ) / t.factorial) :
    g = f t ∧ (X + C ((t : ℤ) + (-1) ^ t)) ∣ g
```

How the Lean proof follows the hand proof:

- `Hook.lean`: a hook of length h ≥ 1 exists if and only if some bead b has a gap at b − h. So the core condition reads: b − (s + kt) ∈ B for all beads b.
- `Count.lean`: in s-set terms this is the window condition (Theorem 2, Steps 1–2). The cores are exactly the raw solutions for the steps 0 and −t of the rotation library, so #D = s · #cores, where D is the set of window vectors.
- `Bij.lean`: the bijection D ↔ pairs (σ, j) (Step 3). Its inverse is σ(r) = 1 if and only if some window ending at r has sum 1. By stars and bars, #pairs = Σ_A C(s − |A| + t − 1, t).
- `Binom.lean`: 2^t Σ_a C(s,a) C(s−a+t−1, t) = 2^s Σ_m C(t−1, m−1) C(s+m−1, m) (Vandermonde, and Σ_b C(n,b) C(b,k) = C(n,k) 2^(n−k)).
- `Final.lean`: s f_t(s) = t! Σ_m C(t−1, m−1) C(s+m−1, m), from the Lah form, which gives the count. Uniqueness holds because two polynomials that agree at all s ≡ 1 (mod t) are equal. Divisibility is `f_dvd` in `Div.lean` (Theorem 1).

Not in Lean: the other parts of Conjecture 1.7 (monic, degree t − 1, non-negative coefficients, constant term), which [KNS] already proved and which are not needed here.

## Earlier claims

Searched on 27 Dec 2026: GitHub repository READMEs (arXiv id, author names, topic words), code and issues, the large AI-result collections, Z. He's catalogue, DataCite/Zenodo, the formal-conjectures repository, and the web (extended search). A conjecture sweep in raghavs1729/Research-Math lists arXiv:2508.00074 as "not attempted". No proof of Conjecture 1.14 was found, and [KNS] v2 (Dec 2025) calls it open. We did not read Fayers' note itself, nor the published version of [KNS], if there is one. We did not find the bijection of Theorem 2, Step 3, in the papers we read. The rotation argument is standard (Fayers' Theorem 4.5; Johnson; Wang).

## Status

- **Proved:** Conjecture 1.14 (Theorem 1), and a proof of the count without computer algebra (Theorem 2).
- **Lean:** complete. Both theorems are checked from the hook-length definition, with nothing assumed.
