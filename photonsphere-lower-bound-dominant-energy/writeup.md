# The photon sphere of a black hole can lie below 3/2 horizon radii, even under the dominant energy condition

**AI-assisted proof (Claude)**

## The question

For a static, spherically symmetric, asymptotically flat black hole in Einstein gravity with horizon radius $r_H$, Lü and Lyu ([arXiv:1911.02019](https://arxiv.org/abs/1911.02019), Phys. Rev. D 101, 044059 (2020), eq. (1.3)) proposed the chain of inequalities

$$\tfrac32 r_H \le r_{ph} \le r_{sh}/\sqrt3 \le 3M .$$

The left inequality, $r_{ph} \ge \tfrac32 r_H$ for the radius of the photon sphere, is saturated by Schwarzschild. Hod ([arXiv:2012.03962](https://arxiv.org/abs/2012.03962), Phys. Rev. D 101, 084033 (2020)) calls it a conjecture and proves it for hairy black holes whose matter satisfies

* the dominant energy condition $\rho \ge |p|, |p_T|$ (his eq. (10)),
* a non-positive trace $T = -\rho + p + 2p_T \le 0$ (eq. (11)),

**under the additional assumption** that the radial pressure function $|r^3 p|$ decreases monotonically. These are the same two energy conditions under which Hod proved the upper bound $r_\gamma \le 3M$ ([arXiv:1701.06587](https://arxiv.org/abs/1701.06587)). The same monotonicity assumption is kept in the later generalisations to $n$ dimensions (Song–Fu–Cen, [arXiv:2601.01451](https://arxiv.org/abs/2601.01451); [arXiv:2601.07289](https://arxiv.org/abs/2601.07289)), which says it "could be relaxed in future work".

The question answered here: **does $r_{ph} \ge \tfrac32 r_H$ hold under the dominant energy condition and $T \le 0$ alone?**

## Result

No. With $r_H = 1$ and $G = c = 1$, take

$$ds^2 = -\mu\,dt^2 + \mu^{-1}dr^2 + r^2 d\Omega^2,\qquad \mu(r) = \frac{(r-1)(r^2-3r+4)}{r\,(r^2+3r+4)} = 1 - \frac{2m(r)}{r},\quad m(r) = \frac72 - \frac{12(r+1)}{r^2+3r+4}.$$

The Einstein equations give the anisotropic fluid

$$\rho = -p = \frac{3(r^2+2r-1)}{\pi r^2 (r^2+3r+4)^2},\qquad p_T = \frac{3(r^3+3r^2-3r-7)}{\pi r (r^2+3r+4)^3},$$

and then, for all $r \ge r_H = 1$:

* $\rho - p_T = \dfrac{6(r^3+6r^2+6r-2)}{\pi r^2(r^2+3r+4)^3} > 0$ and $\rho + p_T = \dfrac{6(r^4+4r^3+3r^2-r-2)}{\pi r^2(r^2+3r+4)^3} > 0$, so the **dominant energy condition** holds (with $|p| = \rho > 0$);
* $T = -2(\rho - p_T) < 0$;
* $\mu(1) = 0$, $\mu'(1) = 1/4 > 0$, $\mu > 0$ for $r > 1$ ($r^2-3r+4$ has no real roots), $-8\pi r_H^2 p_H = 3/4 \le 1$;
* the spacetime is smooth on $r > 0$ and asymptotically flat with ADM mass $M = 7/2$.

The null circular orbits are the critical points of $\mu/r^2$:

$$\frac{d}{dr}\frac{\mu}{r^2} = -\frac{2r^5-9r^4+4r^3+27r^2+8r-48}{r^4(r^2+3r+4)^2}.$$

The quintic has exactly one real root, $r_0 \approx 1.3306$, and it is strictly increasing on $[1,\infty)$. So this black hole has **exactly one photon sphere, at $r_0 \approx 1.33\, r_H < \tfrac32 r_H$**. It is at once the innermost and the outermost photon sphere, so neither reading of "the photon sphere" rescues the bound. Hod's monotonicity assumption fails here: $\frac{d}{dr}|r^3 p| = 21/(128\pi) > 0$ at the horizon.

Consequently the monotonicity assumption in Hod's theorem cannot be dropped, and the lower bound in Lü and Lyu's chain (1.3) is false for black holes obeying the dominant energy condition and $T \le 0$ everywhere outside the horizon. The rest of the chain is consistent with the example ($r_{ph} \approx 1.33 \le 3M = 10.5$).

**Sharper numerically (not in Lean).** The bound $\tfrac32$ is not even approximately right in this class: within the same family $m = M - A\,F(r)$ with rational $F$, numerical searches found innermost photon spheres at $1.05\,r_H$ and, with a single photon sphere, at $1.26\,r_H$. With the Λ-like profile $\rho = -p = \rho_0$ on $[r_H, r_1]$ continued by $\rho = \rho_0 r_1^4/r^4$ (dominant energy condition and $T \le 0$ hold; the metric is only $C^1$ at $r_1$), the innermost photon sphere is at $(3 - 8\pi\rho_0 r_H^2) r_H/2$ whenever this is at most $r_1$; numerically this gives photon spheres down to $1.03\,r_H$ with no second horizon. So for the dominant energy condition with $T \le 0$, the best lower bound appears to be the trivial $r_{ph} > r_H$ (we have not proved this). This remark is about $T \le 0$ only: for traceless matter ($T = 0$) with the dominant energy condition, Hod proved $r_{ph} \ge \tfrac65 r_H$ ([arXiv:2311.17462](https://arxiv.org/abs/2311.17462), JHEP 12 (2023) 178), and none of our numerical examples has $T = 0$.

## How it was found

Hod's proof uses only that $q = -r^4 p$ is non-decreasing between the horizon and the photon sphere (a consequence of the two energy conditions, proved in [arXiv:1112.3286](https://arxiv.org/abs/1112.3286)) plus his monotonicity assumption. For matter with $\rho = -p$ (so $\delta = 0$) the dominant energy condition and $T \le 0$ are equivalent to $0 \le q' \le 4q/r$, while Hod's assumption asks $q' \le q/r$. Choosing $q$ to grow like $r^4$ near the horizon (a cosmological-constant-like core: $\rho$ almost constant) pulls the photon sphere inward; letting $q$ level off further out (a Maxwell-like $1/r^4$ tail) keeps the spacetime asymptotically flat with no second horizon. A search over rational mass functions $m = M - A\,F(r)$ then gave the simple example above.

## Lean

`lean/PhotonsphereLowerBound.lean` (324 lines, Lean 4.36.0 with Mathlib; no `sorry`; axioms: `propext`, `Classical.choice`, `Quot.sound`; about 6 s) defines a structure `HodBlackHole μ δ ρ p pT rH M` containing every assumption of Hod's paper: smoothness on $r>0$, the horizon conditions (his eqs. (6)–(9)), the Einstein equations (4)–(5) and energy-momentum conservation as derivative identities, asymptotic flatness and total mass, positive density, the dominant energy condition (10) and $T \le 0$ (11) for all $r \ge r_H$. A photon sphere is a point $r > r_H$ where the derivative of $e^{-2\delta}\mu/r^2$ vanishes. It proves

```lean
theorem photonsphere_lower_bound_fails :
    ∃ (μ δ ρ p pT : ℝ → ℝ) (M : ℝ), HodBlackHole μ δ ρ p pT 1 M ∧
      ∃ r₀, 133/100 < r₀ ∧ r₀ < 134/100 ∧ ∀ r, IsPhotonsphere μ δ 1 r ↔ r = r₀

theorem not_three_halves :
    ¬ ∀ (μ δ ρ p pT : ℝ → ℝ) (rH M : ℝ), HodBlackHole μ δ ρ p pT rH M →
      ∀ r, IsPhotonsphere μ δ rH r → 3 / 2 * rH ≤ r
```

Nothing is assumed: all derivatives, the existence of the root (intermediate value theorem) and its uniqueness (the quintic is strictly increasing on $`[1,\infty)`$) are proved. The numerical sharpness remarks above are not in Lean.

`check.py` recomputes the stress tensor from the Einstein tensor of the metric with sympy, checks conservation, the energy conditions, the horizon data, and counts the photon spheres by Sturm's theorem (output in `check_output.txt`).

## Earlier work and credits

* Lü and Lyu proposed the inequality and tested it on many exact solutions; Hod proved it under the monotonicity assumption. This note only shows that the assumption is needed.
* **Companion result** ([photonsphere-lower-bound-strong-energy](../photonsphere-lower-bound-strong-energy/writeup.md)): under the radial null energy condition and the **strong** energy condition the bound does hold, for every photon sphere and in every dimension $n\ge4$ (sharp, proved in Lean). Our example here violates the strong energy condition at the horizon, as it must. So the bound fails under the dominant energy condition with $T\le0$ and holds under the strong energy condition.
* Hod ([arXiv:2311.17462](https://arxiv.org/abs/2311.17462), JHEP 12 (2023) 178) proved the weaker bound $r_{ph} \ge \tfrac65 r_H$ for spherically symmetric hairy black holes whose matter obeys the dominant energy condition and has traceless energy-momentum tensor, $T = 0$ exactly (his eqs. (10)–(12) and (30)–(31)). Our example has $T \le 0$ but not $T = 0$, so it is outside his theorem; it is also consistent with it ($1.33 > 1.2$).
* Yang and Lü ([arXiv:2001.00027](https://arxiv.org/abs/2001.00027), Sec. 2.2) already showed that the **weak** energy condition alone is not enough: their example ($\rho = -p = e^{-r/2}/(8\pi r)$, photon sphere at $1.417\,r_H$) was revisited by Fu and Song ([arXiv:2606.27795](https://arxiv.org/abs/2606.27795), Sec. III E). That example has $p_T = \rho(r/4 - 1/2)$, so it violates the dominant energy condition and $T \le 0$ for $r > 6 r_H$, and it is not a counterexample to Hod's setting. Yang and Lü also proved the bound under an extra condition on the pressure (existence of $\Xi$ with $(r^2\Xi)' \ge 0$, $-\rho \le \Xi \le p$); our example violates that condition too, as it must.
* Our matter has $r^4\rho \to 3/\pi$, a Maxwell-like tail, like the Reissner–Nordström and other charged examples studied by Lü and Lyu; it does not decay faster than $1/r^4$. Numerically, variants with $\delta \ne 0$ whose density decays like $r^{-5}$ also put the photon sphere below $\tfrac32 r_H$ (found down to about $1.46\,r_H$); these are not in Lean.
* We found no earlier treatment of the question under the dominant energy condition and $T \le 0$: searches of arXiv abstracts (2020 to Dec 2026), GitHub issues and code, DataCite/Zenodo records and the open problem lists we track found nothing.
