# Havel's Conjecture 6: the 2:2 parametrization of degenerate tetrahedra

**AI-assisted proof (Claude)**

## The question

T. F. Havel, *An Extension of Heron's Formula to Tetrahedra, and the Projective Nature of Its Zeros*, arXiv:2204.08089 (math.MG, cross-listed to gr-qc; latest version v12, May 2025; published in four parts in the Pi Mu Epsilon Journal). Part IV, Appendix D ("Towards a 2-to-2 parametrization of the generic zeros"), ends with Conjecture 6:

> The equations (eqns4uvw) & (onprats) generically define a 2:2 relation between the natural parameters of degenerate tetrahedra and the semi-algebraic set
> { α, β, γ, δ, ς ∈ ℝ : |α|+|β|+|γ|+|δ| > |α+β+γ+δ|, αβγδ > 0, ς > √ρ₊(α,β,γ,δ) }.

Here

* (eqns4uvw), eq. (42) of Part IV: Ω₀(u,v,w) = γδu + βδv + βγw = 0, Σ(u,v,w) = αβγδ ς, uvw = ς α²/2, with Σ(u,v,w) = 2(αβ+γδ)γδu + 2(αγ+βδ)βδv + 2(αδ+βγ)βγw;
* (onprats), eq. (III:16): x = w βγ/(αδ), y = v βδ/(αγ), z = u γδ/(αβ);
* a generic degenerate tetrahedron is a 6-tuple of positive natural parameters u, v, w, x, y, z with Ω(u,…,z) = 0, where Ω = −det of the bordered matrix [[0,u,v,w],[u,0,x,y],[v,x,0,z],[w,y,z,0]] (Part II, eq. myform; Part III);
* ρ₊ is the single positive root of the quadratic in ς² that Havel gets from the discriminant of his cubic Ψ(u) (eq. cubic and the display after it).

Havel's evidence was numerical: the system "generically possesses three real solutions two of which satisfy u, v, w > 0" (Bertini runs), and with ς² < ρ₊ "Bertini returns only a single non-positive solution".

## Result

The conjecture is true. Write P = αβγδ and V = (α−β)(α−γ)(α−δ)(β−γ)(β−δ)(γ−δ).

**Theorem 1 (solutions for a point of the set).** Let αβγδ > 0, not all of α, β, γ, δ of the same sign, V ≠ 0, ς > 0. If ς > √ρ₊, (eqns4uvw) has exactly two solutions with u, v, w > 0. If ς < √ρ₊, it has none.

**Theorem 2 (tetrahedra over a point).** For every point of Havel's set with V ≠ 0, exactly two degenerate tetrahedra (positive natural parameters with Ω = 0) satisfy (eqns4uvw) and (onprats) with it.

**Theorem 3 (points over a tetrahedron).** For every degenerate tetrahedron, the points (α, β, γ, δ, ς) related to it by (eqns4uvw) and (onprats) are exactly p₀ and −p₀ := (−α, −β, −γ, −δ, ς) for one p₀, with ς = s = 2(u+v+w+x+y+z), αβγδ > 0 and not all signs equal. If V(p₀) ≠ 0 and ς ≠ √ρ₊ (the generic case), both lie in Havel's set, so exactly two points of the set are related to it.

Together these are the 2:2 relation. "Generically" is used only as V ≠ 0 (α, β, γ, δ pairwise distinct) and, in Theorem 3, ς ≠ √ρ₊. Havel's Appendix D defines "generic" as α², β², γ², δ² nonzero and distinct. Our results need only α, β, γ, δ distinct (nonzero follows from αβγδ > 0), which is a weaker condition, so they are slightly stronger than the conjecture asks.

Also checked: Havel's printed discriminant of Ψ is exactly the discriminant of his cubic (all three printed coefficients are right), and it equals

  4 α⁴β⁴γ²δ²(α−β)²(γ−δ)² ς² · N(ς²),  N(x) = P²x² − 8P m₁m₂m₃ x − 432 V²,

with m₁ = αβ−2αδ+αγ+βδ−2βγ+γδ, m₂ = αβ+αδ−2αγ−2βδ+βγ+γδ, m₃ = 2αβ−αδ−αγ−βδ−βγ+2γδ. N is symmetric in β, γ, δ. So ρ₊ is the positive root of N.

## How it is proved

Put X = γδu, Y = βδv, Z = βγw. The equations become

* X + Y + Z = 0 (from Ω₀ = 0),
* aY + bZ = c with a = (α−δ)(γ−β), b = (α−γ)(δ−β), c = Pς/2 (Σ minus 2(αβ+γδ)Ω₀),
* XYZ = K = P²ς/2 (from uvw = ςα²/2).

So the solutions are the points of a line where the cubic XYZ takes the value K > 0. With exactly two of α, β, γ, δ negative, exactly one of γδ, βδ, βγ is positive; say γδ > 0 (the other two cases follow by permuting β, γ, δ together with u, v, w, which leaves the system unchanged). Then u, v, w > 0 means X > 0 > Y, Z. The sign conditions force a < 0 and b < 0, and then, with T = Z as the line parameter, the positive solutions are exactly the roots of the cubic

  G(T) = T(−c + (b−a)T)(c − bT) − a²K

in the open interval c/b < T < 0. At the two ends of that interval G = −a²K < 0.

* Outside the interval, any root lies on one unbounded branch where the product is a product of three positive monotone factors, so there is at most one root there; the intermediate value theorem gives exactly one.
* Factor G(T) = (T − r)q(T) through that outside root r. The discriminant of G equals disc(q)·q(r)².
* If disc G > 0, q has two distinct real roots, both different from r; neither can be outside the interval, so both are inside: exactly two positive solutions.
* If disc G < 0, q has no real root, so the only real root is r, outside: no positive solution.

Finally disc G = P⁴ς²(α−δ)²(β−γ)²/64 · N(ς²), and N(ς²) > 0 exactly when ς > √ρ₊.

For Theorem 2, (onprats) gives x, y, z > 0, and Havel's factorization (eq. omegauvw) P²·Ω = Ω₀Ω₁Ω₂Ω₃ gives Ω = 0. For Theorem 3, Ω = (p+q+r)(−p+q+r)(p−q+r)(p+q−r) with p = √(uz), q = √(vy), r = √(wx), so one of the last three factors vanishes. That fixes the sign pattern, and the magnitudes are |α| = √(2uvw/s), |β| = √(2uxy/s), |γ| = √(2vxz/s), |δ| = √(2wyz/s) (Havel's Remark rem:cubic). Uniqueness up to sign comes from X, Y, Z being determined by their squares, their zero sum and their positive product.

## Lean

`lean/Main.lean` (1,166 lines, Lean 4 + Mathlib, compiles in about 50 s; `#print axioms` gives only propext, Classical.choice, Quot.sound; no sorry, no native_decide). Main statements, namespace `Havel22`:

* `havel_two_solutions`: Theorem 1, with `Sol` the set of positive solutions of (eqns4uvw) and `rhoPlus` the positive root of N given by the quadratic formula.
* `two_tetrahedra`: Theorem 2, with `Deg t` = positive natural parameters and `Omega t = 0`, `Rel` = (eqns4uvw) and (onprats), `InSet` = Havel's set.
* `two_points`: Theorem 3.
* `printedDisc_eq`: Havel's printed discriminant is the discriminant of his Ψ and equals 4α⁴β⁴γ²δ²(α−β)²(γ−δ)²ς²N(ς²).
* `Omega_eq_neg_det`: Ω is minus the determinant of the bordered matrix.
* `core`: the count for the cubic on the line.

Taken from the paper as definitions (stated in Lean exactly as printed): the equations (eqns4uvw) and (onprats), Ω from eq. (myform), and Havel's notion of a generic degenerate tetrahedron as positive natural parameters with Ω = 0. The geometric meaning of degenerate tetrahedra as limits (Part III) is not formalized.

## Scripts

`scripts/havel_discriminant.py` (sympy) derives the cubic from the equations, checks that Havel's printed discriminant equals the computed one, and prints the three coefficients of the quadratic N.

## Earlier work

No earlier proof was found (search of 28 December 2026). Conjecture 6 is still stated in the latest arXiv version (v12, May 2025). The search covered arXiv, GitHub, DataCite and Zenodo records, several collections of AI-written results, Havel's later papers (*Line-Bound Vectors, Plane-Bound Bivectors, and Heron's Formula for Tetrahedra*, 2023, and *Heron's Formula in Higher Dimensions*, Adv. Appl. Clifford Algebras 34, 2024), and the works that OpenAlex lists as citing these and the paper. None treats the degenerate tetrahedra of Appendix D. The Pi Mu Epsilon Journal version was not read.

The companion result on the same paper (Conjecture 9: the reciprocal and twin involutions have compositions of infinite order) is in [tetrahedron-twin-reciprocal-infinite-order](../tetrahedron-twin-reciprocal-infinite-order).
