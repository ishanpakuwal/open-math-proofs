# In spherical symmetry, photon spheres lie at least 3/2 horizon radii out under the strong energy condition

**AI-assisted proof (Claude)**

## The question

Take a static, spherically symmetric black hole in Einstein gravity,
$$ds^2=-e^{-2\delta(r)}\mu(r)\,dt^2+\mu(r)^{-1}dr^2+r^2d\Omega^2_{n-2},$$
with anisotropic matter $`T^\mu{}_\nu=\mathrm{diag}(-\rho,p,p_T,\dots,p_T)`$ and outer horizon $r_H$. How close can a photon sphere be to the horizon? For Schwarzschild, $r_{ph}=\tfrac32 r_H$.

* Lü and Lyu ([arXiv:1911.02019](https://arxiv.org/abs/1911.02019), eq. (1.3)) conjectured $r_{ph}\ge\tfrac32 r_H$. Yang and Lü ([arXiv:2001.00027](https://arxiv.org/abs/2001.00027)) conjectured the area form $\tfrac94A_H\le A_{ph,out}$, including for general static black holes (their (3.10)–(3.11)), always assuming the weak and strong energy conditions. They proved the spherical case only under an extra pressure condition (2.15): a function $\Xi$ with $-\rho\le\Xi\le p$ and $(r^2\Xi)'\ge0$. They also showed that the weak energy condition alone is not enough, and wrote that it was not clear how to go beyond (2.15).
* Hod ([arXiv:2012.03962](https://arxiv.org/abs/2012.03962)) proved $r_{ph}\ge\tfrac32r_H$ under the dominant energy condition, $T\le0$, and monotonic decrease of $|r^3p|$. Song, Fu and Cen ([arXiv:2601.01451](https://arxiv.org/abs/2601.01451); also [arXiv:2601.07289](https://arxiv.org/abs/2601.07289)) proved $r_{ph}\ge\left(\tfrac{n-1}{2}\right)^{1/(n-3)}r_H$ in $n$ dimensions under the same kind of monotonicity assumption, and wrote that the assumption "could be relaxed in future work". Fu and Song ([arXiv:2606.27795](https://arxiv.org/abs/2606.27795)) proved the $n$-dimensional bound under the $\Xi$ condition.
* Hod ([arXiv:2603.03421](https://arxiv.org/abs/2603.03421), March 2026, Sec. II) reviews these results. He lists the photon sphere bound $r_{ph}\ge\tfrac32r_H$ as known only when, besides the null, weak and strong energy conditions, Yang–Lü's condition (2.15) or monotonic decrease of $|r^3p|$ holds (his eqs. (3)–(6)). He then proves the shadow bound $r_{sh}\ge\tfrac{3\sqrt3}{2}r_H$ under the weak energy condition alone. That shadow bound does not give the photon sphere bound proved here.
* For traceless matter ($T=0$) with the dominant energy condition, Hod ([arXiv:2311.17462](https://arxiv.org/abs/2311.17462), JHEP 12 (2023) 178) proved the weaker bound $r_{ph}\ge\tfrac65r_H$.
* Our companion note ([photonsphere-lower-bound-dominant-energy](../photonsphere-lower-bound-dominant-energy/writeup.md)) showed that the dominant energy condition with $T\le0$ is **not** enough: there is a black hole with a single photon sphere at $1.33\,r_H$.

## The result

**Theorem.** Assume the following outside a regular horizon at $r_H$:

* the Einstein equations and $`\nabla_\mu T^{\mu}{}_r=0`$;
* horizon conditions: $\mu(r_H)=0$, $\mu>0$ for $r>r_H$, $\mu'(r_H)\ge0$, and $\delta$ and $p$ finite at $r_H$;
* the radial null energy condition $\rho+p\ge0$;
* the strong energy condition $(n-3)\rho+p+(n-2)p_T\ge0$ (that is, $R_{\hat t\hat t}\ge0$).

Then **every** photon sphere $r_0>r_H$ satisfies
$$(n-1)\,r_H^{\,n-3}\le 2\,r_0^{\,n-3},\qquad\text{i.e.}\qquad r_0\ge\left(\tfrac{n-1}{2}\right)^{1/(n-3)}r_H .$$
For $n=4$ this is $r_0\ge\tfrac32r_H$. The bound is sharp: Schwarzschild–Tangherlini attains it.

What this gives:

* **Yang–Lü's bound in spherical symmetry without their extra condition.** Yang and Lü proved the round case under their condition (2.15); this theorem removes that condition. Under the weak and strong energy conditions they assume, (2.15) is not needed. In fact only the radial null energy condition and the strong energy condition are used. Nothing is assumed about $\rho\ge0$, asymptotic flatness or monotonicity of the pressure. The bound holds for every photon sphere, innermost and outermost alike. The general static, non-spherical case (Yang–Lü's (3.10)–(3.11)) stays open; this note does not address it.
* **Traceless matter.** The strong energy condition is $T+(n-2)\rho\ge0$. So traceless matter with $\rho\ge0$ and $\rho+p\ge0$ satisfies it. Every photon sphere of such a black hole therefore has $r_{ph}\ge\tfrac32r_H$; coloured Einstein–Yang–Mills black holes are an example. This improves Hod's bound for traceless matter from $\tfrac65r_H$ to the sharp $\tfrac32r_H$, under weaker assumptions.
* **Which condition matters.** Together with our dominant-energy counterexample, this shows that the bound can fail under the dominant energy condition with $T\le0$ but holds under the strong energy condition. Both known counterexamples violate the strong energy condition at the horizon. For ours (at $1.33\,r_H$), $\rho+p+2p_T=-9/(128\pi)$ there; for Yang–Lü's weak-energy example (at $1.417\,r_H$), it is $-0.012$ (see check.py).

## Proof

Let $\phi^2=e^{-2\delta}\mu=-g_{tt}$, and define
$$\Phi=r^{n-3}\Big(\tfrac{n-3}{2}(1-\mu)+\tfrac{8\pi}{n-2}r^2p\Big),\qquad K=e^{-\delta}\Phi,\qquad G=e^{-2\delta}\Phi .$$
Up to a constant factor, $K$ is the Komar mass of the sphere of radius $r$. For $r>r_H$ the field equations give
$$K'=\tfrac{8\pi}{n-2}\,e^{-\delta}r^{n-2}\big((n-3)\rho+p+(n-2)p_T\big),\qquad (\phi^2)'=\frac{2G}{r^{n-2}},\qquad \delta'=-\frac{8\pi r(\rho+p)}{(n-2)\mu}.$$

1. **$K$ is non-decreasing** by the strong energy condition. This is the classical monotonicity of the Tolman–Komar mass; see for example Cvetič–Gibbons–Pope, [arXiv:1608.02202](https://arxiv.org/abs/1608.02202), eq. (2.26). At the horizon, $\Phi(r_H)=\tfrac{r_H^{\,n-2}}{2}\mu'(r_H)+\tfrac{8\pi}{n-2}r_H^{\,n-1}(\rho+p)(r_H)\ge0$, so $K\ge0$ on $[r_H,\infty)$.
2. **$G=e^{-\delta}K$ is non-decreasing.** The factor $e^{-\delta}$ is non-decreasing by the null energy condition, and $K$ is non-negative and non-decreasing.
3. **The photon sphere condition** $(\phi^2/r^2)'=0$ reads $r(\phi^2)'=2\phi^2$, that is, $G(r_0)=r_0^{\,n-3}\phi^2(r_0)$.
4. **Integrate.** Since $\phi(r_H)=0$ and $G\le G(r_0)$ on $[r_H,r_0]$,
$$\phi^2(r_0)=\int_{r_H}^{r_0}\frac{2G(s)}{s^{n-2}}\,ds\le\frac{2G(r_0)}{n-3}\big(r_H^{3-n}-r_0^{3-n}\big)=\frac{2\,r_0^{\,n-3}\phi^2(r_0)}{n-3}\big(r_H^{3-n}-r_0^{3-n}\big).$$
Dividing by $\phi^2(r_0)>0$ gives $n-3\le 2(r_0/r_H)^{n-3}-2$. $\square$

The proof is a short combination of known ingredients. The monotonicity of the Komar mass under the strong energy condition (Cvetič–Gibbons–Pope, eq. (2.26)) is combined with the null-energy monotonicity of $\delta$, so that $G=r^{n-2}\phi\phi'$ is monotone. The photon sphere condition and one integration then finish it.

## How it was found

We first looked for a counterexample to the Yang–Lü bound under the weak and strong energy conditions. With $\delta=0$ (so $\rho=-p$), the strong energy condition already gives Yang–Lü's (2.15) with $\Xi=p$. We then ran a reduced optimal-control search with $\delta\ne0$. Its states were $m$ and $M=m+\tfrac{4\pi}{3}r^3p$, with the photon sphere at $M=r/3$. The search never went below $\tfrac32r_H$, which pointed to a theorem. The quantity $3M-2m=m+4\pi r^3p$ then turned out to satisfy $(e^{-\delta}(3M-2m))'\ge0$, which is the Komar monotonicity.

## Lean

There are two Lean files (Lean 4.36.0 with Mathlib). Neither contains `sorry`. The only axioms are `propext`, `Classical.choice` and `Quot.sound`.

* `lean/PhotonSphereSEC.lean` (four dimensions, about 300 lines). The structure `SecBlackHole μ δ ρ p pT rH` contains the assumptions:
  * the Einstein equations $\mu'=-8\pi r\rho+(1-\mu)/r$ (for $r\ge r_H$) and $\delta'=-4\pi r(\rho+p)/\mu$ (for $r>r_H$);
  * conservation in the form $p'=[N(\rho+p)+2\mu T-8\mu p]/(2\mu r)$ with $N=3\mu-1-8\pi r^2p$ (as in our earlier note; check.py checks that this is $`\nabla_\mu T^\mu{}_r=0`$);
  * continuity of $\delta$ and $p$ at $r_H$, $\mu(r_H)=0$, $\mu>0$ outside and $\mu'(r_H)\ge0$;
  * $\rho+p\ge0$ on $[r_H,\infty)$ and $\rho+p+2p_T\ge0$ for $r>r_H$.

  A photon sphere is a point $r_0>r_H$ where `deriv (fun r => exp(-2δ r) * μ r / r^2) r₀ = 0`. Main theorem:
  ```
  theorem photonsphere_ge (h : SecBlackHole μ δ ρ p pT rH) {r₀ : ℝ}
      (hps : IsPhotonSphere μ δ rH r₀) : 3 / 2 * rH ≤ r₀
  ```
  The theorem `schwarzschild` shows that $\mu=1-r_H/r$ with vacuum satisfies every assumption and has a photon sphere at exactly $\tfrac32r_H$. So the assumptions are consistent and the bound is sharp.
* `lean/PhotonSphereSECn.lean` ($n=k+3$ dimensions with $k\ge1$, about 270 lines). It uses the Einstein equations as in Song–Fu–Cen, eqs. (2.20)–(2.21), and conservation in the form $p'=-(\rho+p)\,(\ln\phi)'-(n-2)(p-p_T)/r$. The strong energy condition is $k\rho+p+(k+1)p_T\ge0$. Main theorem: `((k:ℝ) + 2) * rH ^ k ≤ 2 * r₀ ^ k`. Sharpness in $n$ dimensions (Tangherlini) is checked in check.py but not in Lean.

To compile, run `lake env lean PhotonSphereSEC.lean` and `lake env lean PhotonSphereSECn.lean` inside a Mathlib checkout. Each takes about 5 s once Mathlib is built.

`check.py` (sympy) rechecks:

* the identities for $K'$ and $(\phi^2)'$ in general $n$;
* that the two conservation forms agree at $n=4$;
* Tangherlini saturation for $n=4,\dots,7$;
* that both known counterexamples violate the strong energy condition at the horizon;
* $r_{ph}/r_H\ge\tfrac32$ for Reissner–Nordström.

Its output is in check_output.txt.

## Earlier work and credits

* Lü–Lyu and Yang–Lü posed the inequality. Yang and Lü proved it under (2.15) and gave the weak-energy counterexample. Hod, Song–Fu–Cen and Fu–Song proved it under monotonicity or auxiliary-function conditions. Hod proved the $\tfrac65$ bound for traceless matter. All of these are cited above.
* The monotonicity of the Komar (Tolman) mass under the strong energy condition is classical. Cvetič, Gibbons and Pope use it in [arXiv:1608.02202](https://arxiv.org/abs/1608.02202), Sec. 2.2, to show that $|g_{tt}|$ increases.
* We found no earlier proof of the lower bound under the null and strong energy conditions, or of the sharp traceless bound. We searched:
  * arXiv abstracts (photon sphere or light ring together with strong energy condition, horizon, lower bound, traceless);
  * GitHub issues, READMEs and code, for the arXiv ids 2001.00027, 2012.03962, 1911.02019 and 2311.17462 and for topic words;
  * DataCite (including Zenodo), He's catalogue, open-math-swarm and andrew-scorchsoft/physics;
  * the papers that OpenAlex lists as citing Yang–Lü (38), Lü–Lyu (77) and Hod 2311.17462 (16). Every title was screened, and about 50 papers from these lists and from topic searches were text-searched; not all were read in full;
  * the full texts of Fu–Song 2606.27795, Song et al. 2607.20850, Vertogradov 2603.01937, Cvetič–Gibbons–Pope 1608.02202, Guo et al. 2212.12901, 2111.04912 and 2607.11840.
