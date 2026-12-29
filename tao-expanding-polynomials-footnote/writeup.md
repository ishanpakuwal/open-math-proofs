# A non-composite polynomial with neither additive nor multiplicative structure that is not an almost strong expander

**AI-assisted proof (Claude)**

**Lean status:** First footnote: complete in Lean (items 1 to 4). Second footnote: by hand (items 5 and 6), via Tao's moderate expansion theorem.

**Source.** T. Tao, *Expanding polynomials over finite fields of large characteristic, and a regularity lemma for definable sets*, Contrib. Discrete Math. 10 (2015) 22–98, arXiv:1211.2894 (text checked against the latest arXiv source).

## The two questions

Footnote to (px1) in Section 1 (about the constraint (pgh) below):

> "Admittedly, this is also an example of a polynomial P that obeys the multiplicative structure (pmult). We were unable to either exhibit or rule out an example of a polynomial P obeying (pgh) but not (pmult), but it seems of interest to resolve this question."

where (pgh) is

> P(f(x1), g(x2)) = h(Q(x1, x2)) "for some polynomials f, g, h: F → F and Q: F × F → F with h nonlinear and f, g non-constant",

and the structures excluded in his expansion theorems are (padd) P(x1,x2) = Q(F1(x1) + F2(x2)) and (pmult) P(x1,x2) = Q(F1(x1)F2(x2)) "for some polynomials Q, F1, F2: F → F". Here F is a finite field of characteristic at least C(d).

Second footnote (same section, on almost strong expansion):

> "the interesting question remains of whether there exists a non-composite polynomial P which is a moderate expander but not a strong expander. In view of Theorem [Almost strong asymmetric expansion] below, this basically reduces (in the large characteristic case, at least) to the task of locating a non-composite polynomial that obeys an algebraic constraint (alg-con) without having additive or multiplicative structure."

A composite P = H(R) with deg H ≥ 2 satisfies (pgh) trivially (f = g = identity), so the question is only interesting for non-composite P; we answer it in that form.

## Result

Let P(u, v) = u v (u + v + 1)^2.

1. **(pgh) holds:** P(x^2, y^2) = (x y (x^2 + y^2 + 1))^2, so f = g = x^2, h = z^2, Q = xy(x^2+y^2+1).
2. **No multiplicative structure:** P ≠ Q(F1(u)F2(v)) for all one-variable polynomials Q, F1, F2 of any degrees over any field containing the coefficients (in particular over the algebraic closure).
3. **No additive structure:** P ≠ Q(F1(u) + F2(v)), in the same generality.
4. **Non-composite:** P ≠ H(R(u,v)) for every one-variable H with deg H ≥ 2 and every two-variable R, over any field of characteristic other than 2 (algebraic closure included).
5. **Not an almost strong (or strong) expander:** over F\_q, q odd, take A1 = A2 = A = the nonzero squares, |A| = (q−1)/2. Then P(A, A) lies in the squares together with 0, so at least (q−1)/2 elements are missed. Option (iv) of his Theorem "Almost strong asymmetric expansion" would allow only C q (|A|^2 / q^{2−1/8})^{−1/2} ≈ 2C q^{1−1/16} missed values, which is smaller for large q.
6. **But it is a moderate expander** (large characteristic): by items 2 and 3, Tao's Theorem "Moderate asymmetric expansion" applies and gives |P(A1, A2)| ≥ C^{−1} q whenever |A1||A2| ≥ C q^{2−1/8}.

So P answers both footnotes. The first is settled completely by items 1 to 4, all in Lean. The answer to the second footnote also needs items 5 and 6, which are by hand, and item 6 relies on Tao's own moderate expansion theorem (large characteristic).

In short: it obeys (pgh) without (pmult) (or (padd)), and it is a non-composite moderate expander that is not a strong expander. **In plain terms: the algebraic-constraint option (iii) of Tao's almost strong expansion theorem cannot be dropped, even for plain polynomials on the affine line, because there are non-composite polynomials with neither additive nor multiplicative structure that still fail almost strong expansion.**

## Proofs (items 2–4)

All three use only substitutions into one-variable polynomials and the rule deg(A∘B) = deg A · deg B. The zero set of P is the three lines u = 0, v = 0, u + v = −1, and P(u, 1) = u(u+2)^2 has degree 3 in every characteristic.

*Item 2.* Suppose P = Q(F1(u)F2(v)). Put u = 1: P(1, v) = v(v+2)^2 = Q(F1(1) F2(v)); degree 3 forces deg Q ≥ 1, F1(1) ≠ 0 and deg F2 ≥ 1. Put u = 0: 0 = Q(F1(0)F2(v)), so F1(0)F2 is constant, hence F1(0) = 0. On the line v = −1 − u: 0 = Q(F1(u)F2(−1−u)), so F1(u)F2(−1−u) is a constant; at u = 0 it is F1(0)F2(−1) = 0. So F1(u)F2(−1−u) = 0, forcing F1 = 0 (impossible, F1(1) ≠ 0) or F2 = 0 (impossible, deg F2 ≥ 1).

*Item 3.* Suppose P = Q(F1(u) + F2(v)). At u = 1, v(v+2)^2 = Q(F1(1) + F2(v)), so deg Q ≥ 1 and deg F2 ≥ 1. At u = 0, 0 = Q(F1(0) + F2(v)), so deg Q · deg F2 = 0. Contradiction.

*Item 4.* Suppose P = H(R) with deg H ≥ 2. On each of the three zero lines, H(R) = 0, so R restricted to the line is a one-variable polynomial p with H∘p = 0, hence constant. The lines u = 0 and u + v = −1 meet at (0, −1), so R(0, 1) = R(0, −1) = R(−2, 1). Let q(t) = R(t, 1). Then t(t+2)^2 = H(q(t)), so 3 = deg H · deg q with deg H ≥ 2, hence deg q = 1, say q = a t + b with a ≠ 0. But q(0) = R(0,1) = R(−2,1) = q(−2) gives 2a = 0, impossible when the characteristic is not 2.

## Which (pgh)-constraints of this kind exist: power maps

For h = z^n, f = x^n, g = y^n (K algebraically closed, characteristic not dividing n) the polynomials obeying P(x^n, y^n) = Q(x,y)^n are exactly

  P(u, v) = c · u^a v^b R(u, v)^n, with 0 ≤ a, b < n and R any polynomial.

Proof: Q(ζx, y)^n = Q(x,y)^n for every n-th root of unity ζ, so Q(ζx, y)/Q(x, y) is a constant n-th root of unity ω(ζ); ζ ↦ ω(ζ) is a character of the cyclic group μ\_n, so ω(ζ) = ζ^a for one a in [0, n). Hence every monomial x^i y^j of Q has i ≡ a (mod n), and likewise j ≡ b, so Q = x^a y^b S(x^n, y^n) and P(u,v) = u^a v^b S(u,v)^n (absorbing the constant into S where possible). Conversely every such P works. Among these, P has neither structure nor is composite for generic R (e.g. a = b = 1, n = 2, R = u + v + 1 above), so the exceptions in option (iii) form a large family, not a single example. We have not classified (pgh) for general h (for example Chebyshev or Dickson h); Ritt's decomposition theory is the natural tool there.

## Lean

`lean/NonExpanderExample.lean` (Lean 4.36.0, Mathlib v4.36.0), standard axioms only, no sorry:
- `TaoPgh.identity`: P(x^2, y^2) = (xy(x^2+y^2+1))^2, any field;
- `TaoPgh.not_mult`, `TaoPgh.not_add`: items 2 and 3 for every field K and all Q, F1, F2 in K[X];
- `TaoPgh.not_composite`: item 4 for every field with 2 ≠ 0.
Items 5 and 6 (the counting and the appeal to Tao's theorem) and the power-map description are by hand.

## What was known

We found no earlier answer: GitHub issue, README and code searches for the arXiv id (one repository, ArtificialZeng/The-Next-Riemann, works on other remarks of this paper, not these footnotes), the works citing the paper listed by OpenAlex (the 62 on arXiv searched in full text for the footnotes and for strong versus moderate expansion; arXiv 2403.03732, 2408.02518 and 2006.08142 read where they discuss Tao's hierarchy), and web searches for the footnote's wording. The example is elementary, so an unpublished or folklore answer is possible.
