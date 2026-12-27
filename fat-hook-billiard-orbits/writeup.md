# Billiard orbits in fat-hook Young diagrams: reduction to a rotation on m+n points

**AI-assisted proof (Claude)**

## The question

D. J. Hemmer, *Billiard orbits in Young diagrams: medial links, bicycle spaces, and domino tilings*, arXiv:2609.16533 (v1, September 2026), studies diagonal billiard trajectories in the Young diagram of a partition λ. A trajectory has slope ±1, passes straight through sides shared by two boxes, and reflects off the outer boundary. σ(λ) is the number of closed orbits. Hemmer proves σ(nᵐ) = gcd(m, n) for rectangles. In **Problem 7.3** he asks:

> A reasonable first place to start is the family of "fat hook" partitions λ = (aᵐ, bⁿ) with a > b. Can we find an explicit formula for σ(aᵐ, bⁿ)?

The 10m-u open-problems catalog lists this as question 3828, open as of 10 October 2026.

## Results

Write H = m + n and L = a − b. So the diagram has m rows of length a above n rows of length b. Let ρ be the rotation k ↦ k + 1 of ℤ/H. Let h be the permutation of ℤ/H that rotates the block {0, …, m−1} by L and fixes the rest:

  h(j) = (j + L) mod m for 0 ≤ j < m,  h(j) = j for m ≤ j < H.

**Theorem 1.** σ(aᵐ, bⁿ) equals the number of cycles of the permutation T = h ∘ ρᵇ of ℤ/(m+n), that is, T(k) = h((k + b) mod H).

**Corollary 2 (periodicity).** σ(aᵐ, bⁿ) depends only on m, n, b mod (m+n) and (a−b) mod m. In words, inserting an (m+n)×(m+n) square into the lower block, or an m×m square into the upper arm, does not change the number of orbits. Since σ(λ) = σ(λ′) and (aᵐ, bⁿ)′ = ((m+n)ᵇ, m^(a−b)), the count is also unchanged when m is replaced by m mod a, or n by n mod b, as long as the result is still a fat hook.

**Corollary 3 (closed forms).**
1. If a ≡ b (mod m), then σ = gcd(b, m+n).
2. If b ≡ 0 (mod m+n), then σ = gcd(a−b, m) + n.
3. If n ≡ 0 (mod b), then σ = gcd(a, m).
4. If m ≡ 0 (mod a), then σ = gcd(n, b) + a − b.

Case 1 includes every fat hook with m = 1, where σ(a, bⁿ) = gcd(b, n+1). Case 3 includes every fat hook with b = 1.

**Corollary 4.** σ(aᵐ, bⁿ) can be computed in O(m+n) steps, independent of a and b. Hemmer's formula needs the rank of a matrix with |λ| rows. Also, σ(aᵐ, bⁿ) = 1 exactly when T is a single (m+n)-cycle.

What is not covered here: a closed formula in the remaining cases, where after the reductions n < b < m+n and a−b < m < a. In those cases T is a three-interval exchange on a circle, and the data show no single gcd expression. A search over gcd(ℓ₁, ℓ₂) and gcd(ℓ₁, ℓ₂) + ℓ₃ + c, with small linear forms ℓᵢ in a, b, m, n, found none that fits. So this is a partial answer to Problem 7.3: a complete reduction and an efficient formula-free evaluation, plus closed forms on four families.

## Proof of Theorem 1

Place the diagram with x pointing right and y pointing down. The upper block is [0, a] × [0, m], the lower block is [0, b] × [m, H], and the box edges have unit length. A trajectory moves in a direction (±1, ±1) and passes through midpoints of unit edges. A reflection off a vertical side changes only the sign of the x-component, and a reflection off a horizontal side changes only the y-component. In particular, no reflection reverses a direction, so a trajectory never runs along the same segment both ways.

**The cut.** Consider the vertical line x = b. For 0 < y < m it is made of interior edges between columns b and b+1. For m < y < H it is part of the outer boundary. A trajectory meets this line only at heights y ∈ {½, 3/2, …, H−½}.

*Every orbit meets the cut.* An orbit that avoids it would be a billiard orbit of the closed rectangle [0, b] × [0, H] or [b, a] × [0, m]. Between reflections off vertical sides the x-coordinate moves monotonically, so such an orbit reaches both vertical sides of its rectangle, one of which lies on x = b.

**States.** Call a *departure* any moment when a trajectory leaves the cut moving left. It is either crossing an interior edge (y < m) or reflecting off the boundary edge (y > m). Record a departure by the unfolded vertical coordinate u ∈ ℝ/2Hℤ, where u = y if the trajectory moves down and u = 2H − y if it moves up. Then u is a half-integer, so there are 2H states. Reflections off the horizontal sides y = 0 and y = H are exactly the identifications u ∼ u + 2H and u ∼ −u in this coordinate, and reflections off vertical sides leave u unchanged. While the trajectory stays in the strip 0 ≤ y ≤ H, u simply increases at the rate the trajectory travels horizontally.

*Left excursion.* After departing at u, the trajectory crosses the lower-left rectangle [0, b] × [0, H] to x = 0, reflects, and returns to x = b. Its horizontal travel is 2b, so it returns at u + 2b.

*Right excursion.* Back at the cut moving right at u, with position y:
- If y > m, it reflects off the boundary edge at x = b and departs left again at the same u.
- If y < m, it enters the arm [b, a] × [0, m] of height m and returns after horizontal travel 2L. Inside the arm, use the arm's own unfolded coordinate w ∈ ℝ/2mℤ (w = y moving down, w = 2m − y moving up). The states with y < m form the arc I = (−m, m) of ℝ/2Hℤ, and w = u mod 2m on I. So the arm acts on I as the rotation by 2L of the circle I ≅ ℝ/2mℤ.

So the next departure after u is Θ(u) = P(u + 2b), where P rotates the arc I by 2L and fixes its complement. Each orbit, traversed in one of its two directions, gives one cycle of Θ: the cyclic list of its departures. Every orbit has a departure in either direction (it meets the cut, and in the left rectangle it must turn around). The two directions give different cycles, because no trajectory traverses a segment both ways. Hence σ = ½ · #cycles(Θ on the 2H states).

**Halving.** Write u = k + ½ with k ∈ ℤ/2H. Both u ↦ u + 2b and P change k by even amounts (P shifts the position inside the arc by 2L modulo 2m, and 2H is even). So Θ preserves the parity of k. The negation ν: u ↦ −u swaps the two parity classes. It satisfies ν R ν = R⁻¹ for the rotation R: u ↦ u + 2b, and ν P ν = P⁻¹ because I is symmetric about 0. Hence ν Θ ν = P⁻¹R⁻¹ = R Θ⁻¹ R⁻¹. Since R preserves parity, Θ has as many cycles on the odd class as on the even class, and σ = #cycles(Θ on even k).

On the even class put k = 2j with j ∈ ℤ/H. Then R becomes j ↦ j + b. The even states in I are m consecutive values of j, and P rotates them by L. Conjugating by a rotation of ℤ/H moves this block to {0, …, m−1} and turns h_J ∘ ρᵇ into h ∘ ρᵇ = T. ∎

## Proofs of the corollaries

*Corollary 2.* T depends on b only through ρᵇ, so on b mod H. It depends on L only through h, so on L mod m. The transposed statement follows from σ(λ) = σ(λ′), since the conjugate of (aᵐ, bⁿ) is the fat hook ((m+n)ᵇ, m^(a−b)) whenever a − b ≥ 1.

*Corollary 3.*
1. If L ≡ 0 (mod m), then h is the identity and T = ρᵇ, which has gcd(b, H) cycles.
2. If b ≡ 0 (mod H), then T = h, which has gcd(L, m) cycles on the block plus n fixed points.
3. and 4. Apply cases 1 and 2 to the conjugate ((m+n)ᵇ, m^(a−b)). Its parameters are a′ = m+n, b′ = m, m′ = b and n′ = a−b, so a′ − b′ = n and m′ + n′ = a.

*Corollary 4.* T is written down and its cycles counted in O(H) steps. ∎

## Checks

The script [check.py](check.py) computes σ independently with Hemmer's formula σ(λ) = nullity of the mod-2 Laplacian of the cell graph (Corollary 2.9 of the paper). It first reproduces the four examples of his Figure 1.1. Then, for every fat hook with 1 ≤ m, n ≤ 8 and 2 ≤ a ≤ 30, it confirms:
- Theorem 1, both in the doubled 2H-state model and in the halved model;
- the periodicity of Corollary 2;
- the four closed forms of Corollary 3.

That is 27,840 fat hooks, all passing ([check_output.txt](check_output.txt)).

## Prior work and status

- Hemmer obtains the rectangle formula through Fibonacci polynomials over F₂ and asks whether that algebra extends to fat hooks. The argument here is geometric instead: cut, unfold, and count cycles.
- Hemmer cites Saldanha–Tomei's cut-and-paste moves for quadriculated disks (LAA 2010). They may be related to the square-insertion invariance in Corollary 2; this was not checked.
- **Partly claimed earlier.** Two records answer the same problem with other formulas, based on the rank of a matrix over the field with two elements: DannyExperiments, "A Fibonacci-polynomial formula for fat-hook billiards" ([Zenodo 24666139](https://doi.org/10.5281/zenodo.24666139), 30 November 2026), and Z. He, "Boundary formulas and hole surgery for diagonal grid billiards" ([Zenodo 24806674](https://zenodo.org/records/24806674), 4 December 2026, deleted by Zenodo as spam on 18 December). Both include greatest-common-divisor formulas for special cases, which may overlap with the four families here. We read the formula for fat hooks in the second [paper](https://github.com/eli3360593302-hue/published-preprints/blob/main/papers/s6-b2-rp-27923/v1.0/Boundary%20formulas%20and%20hole%20surgery%20for%20diagonal%20grid%20billiards.pdf) and the abstract of the first, and did not check the proofs. We found no earlier claim of the permutation used here.
- A second check by Claude read the proof line by line, including the cut-and-unfold step and the halving argument, found no gap, and reran a smaller check (2,275 cases).
- Proved: Theorem 1 and Corollaries 2–4. Computed: the checks above. Not given here: an elementary closed formula for the irreducible residues.

## Files

- `writeup.md`: this note
- `check.py`: independent checks (run `python3 check.py 8 30`)
- `check_output.txt`: output of that run

## Lean check

File: [FatHook.lean](FatHook.lean). Compiled with Lean 4.36.0 and Mathlib v4.36.0, with no `sorry` and no axioms beyond Lean's standard three (`propext`, `Classical.choice`, `Quot.sound`). To rerun: `lake env lean FatHook.lean` inside a Mathlib v4.36.0 checkout.

- **Checked by Lean:** Theorem 1 and Corollaries 2 and 3. `sigma_eq` says that the number of billiard orbits is the number of cycles of the permutation T. `sigma_periodic` is Corollary 2, and `sigma_1` to `sigma_4` are the four closed forms.
- **Assumed:** nothing beyond Mathlib.
- **By hand only:** the step count in Corollary 4.
