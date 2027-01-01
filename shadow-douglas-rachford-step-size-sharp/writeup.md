# Shadow Douglas–Rachford: the step-size bound 1/(3L) is sharp

**AI-assisted proof (Claude)**

**Source.** E. R. Csetnek, Y. Malitsky and M. K. Tam, "Shadow Douglas–Rachford splitting for monotone inclusions", arXiv 1903.03393 (v1, the only version), published in Appl. Math. Optim. 80 (2019) 665–678.

**The method.** Let A be maximally monotone, and let B be monotone and L-Lipschitz, with zer(A+B) ≠ ∅. The shadow DR iteration is

  x_{k+1} = J_{λA}(x_k − λB x_k) − λ(B x_k − B x_{k−1}).

Their Theorem 3 proves weak convergence to a zero of A+B for λ ∈ [ε, (1−3ε)/(3L)].

**The conjecture.** Remark 3 says: "Although we were unable to prove so in Theorem 3, we conjecture that the interval in which λ lies can be extended to λ ∈ (0, 1/(2L))."

In the concluding section, under "Extending the stepsize", they note that the bound can be improved to λ < 1/(2L) at least when A = 0, and write: "It would be interesting to either improve or show, by means of a counterexample, that the condition λ < 1/(3L) is optimal."

**Answer: false, and the counterexample they ask for exists.** For every λ > 1/(3L) there are linear operators on ℝ² for which the iterates diverge. At λ = 1/(3L) the iterates still fail to converge. So the range (0, 1/(3L)) in Theorem 3 cannot be enlarged.

## Example

Take L = 1; the general case follows by scaling A, B by L and λ by 1/L. Identify ℝ² with ℂ, and let J be the rotation by π/2, that is, multiplication by i. Fix t ≥ 1 and set

  λ = t³/(2t²+1),  γ = (2t²+1)/t⁴  (so λγ = 1/t),  A = γJ,  B = J.

**The operators fit the theorem.** B is monotone and 1-Lipschitz, because ⟨Jz, z⟩ = 0 and ‖Jz‖ = ‖z‖. A is skew, so it is maximally monotone. The resolvent of λA is J_{λA}(z) = z/(1 + iλγ) = t·z/(t+i). Since A + B = i(γ+1) is invertible, zer(A+B) = {0}.

**The diverging solution.** Take x_{−1} = 1 and x_0 = −it. Then x_k = (−it)^{k+1} satisfies the iteration. Dividing by (−it)^{k−1}, it suffices that μ = −it satisfies

  (μ² + λ(iμ − i))(t + i) = tμ(1 − iλ).

Expanding with i² = −1, the difference of the two sides is λ(2t²+1) − t³, which is 0 by the choice of λ.

So |x_k| = t^{k+1}. As t runs over [1, ∞), λ = t³/(2t²+1) increases from 1/3 to ∞. Hence:
- Each λ ∈ (1/3, 1/2), which is inside the conjectured range, has an example whose iterates are unbounded (t ∈ (1, 2)).
- At λ = 1/3 (t = 1, γ = 3), |x_k| = 1 for all k, so the iterates do not converge to the zero 0.
- The real system on ℝ² also has the conjugate eigenvalue +it, so generic starting points diverge too.

Example at λ = 216/485 ≈ 0.445 < 1/2: take t = 6/5, so γ = 2425/1296, and the growth factor is 6/5. check.py runs the real 2×2 iteration and shows the growth (floating point).

## Lean (complete)

ShadowDR.lean is 188 lines (Lean 4.36.0, Mathlib v4.36.0). It has no sorry and uses only the standard axioms (propext, Classical.choice, Quot.sound).

Setting: ℂ is the plane, with ⟨z, w⟩ = Re z Re w + Im z Im w. Monotone and maximally monotone graphs are defined there from scratch.

Main theorems:
- **`SDR.conjecture_false`.** For every λ ∈ (1/3, 1/2) there are a real γ, a map R and a sequence x such that:
  - lin(iγ) is maximally monotone;
  - R is the resolvent, in the sense R z = w ⇔ (w, (z−w)/λ) ∈ graph A;
  - 0 is the only zero of A + B;
  - x satisfies the shadow DR recurrence;
  - ‖x_n‖ → ∞.
- **`SDR.B_monotone`, `SDR.B_lipschitz`.** B = J is monotone and 1-Lipschitz.
- **`SDR.endpoint`.** At λ = 1/3 the recurrence holds with ‖x_n‖ = 1 for all n.

## Remarks

- **What still holds.** With A = 0 the method becomes x_{k+1} = x_k − 2λBx_k + λBx_{k−1}, which converges for λ < 1/(2L). The obstruction needs A and B to rotate together, which is why the conjecture looked plausible.
- **Closest earlier work.** Y. Shehu, arXiv 2609.18373 (Sep 2026), uses the same family of matched rotations to show that 1/(2L) is sharp for forward-reflected-backward. It does not treat shadow DR, and does not mention it or this conjecture.
- **Check.** check.py simulates λ ∈ {0.34, 0.4, 0.45, 0.49, 0.6, 0.9} and finds ‖x_400‖ ≈ t^400.

## Consequence: a false remark in Roldán (2024)

F. Roldán, "Forward-reflected-backward and shadow-Douglas–Rachford with partial inverse for solving monotone inclusions", Math. Methods Oper. Res. 100 (2024) 723–752; arXiv 2305.17500 v3.

**What Roldán proves.** Proposition 3.5 shows that the iteration x_{n+1} = J_{λA}(x_n − λ(B+C)x_n) − λ(Bx_n − Bx_{n−1}) converges whenever 2/3 − (2β+ζ)λ − β²ζλ³ > 0. Here B is β-Lipschitz and C is ζ⁻¹-cocoercive. That result is correct, and at ζ = 0 it gives back λ < 1/(3β).

**What is wrong.** Remark 3.6(3) then says:
- when β > ζ, "if x ∈ ]0, 2/5] we have f(x) > 0", with f(x) = 2/3 − 3x − x³;
- "Thus, if λβ < 2/5 ... γ satisfies (3.10)";
- so the step sizes are "larger than the step-sizes allowed by SDR", namely up to 2/(5β).

This is false:
- f has its only positive root at x ≈ 0.2187, so f(2/5) = −0.597 < 0.
- The conclusion fails for the iteration itself, not only for the inequality. Take β = 1, A = γJ, B = J and C = εI, where C is ε⁻¹-cocoercive, so ζ = ε.
- With λ = 0.38 < 2/5 and t solving t³/(2t²+1) = 0.38 (so t ≈ 1.0836), the iterates grow like tⁿ. For ε = 0, 0.01 and 0.03 we get ‖x_500‖ ≈ 10¹⁷ (floating point).
- The example above, perturbed by a small C, gives this for every λβ ∈ (1/3, 2/5) and small ζ.

Roldán's Theorem 3.7 states the correct condition (3.18). Only the remark's claim of larger step sizes is wrong.

## Earlier claims searched (31 Dec 2026, about 20:00 UTC)

- **GitHub code search:** "1903.03393", "shadow Douglas" and "Shadow Douglas-Rachford" hit only the authors' homepages. A Csetnek–Malitsky search found nothing relevant.
- **GitHub issues and READMEs:** issues have nothing. omar7550 has FRB, PRG and RFB frontier folders, but no shadow DR. 12fn and MathNotSlop have nothing.
- **OpenAlex:** all 79 citers were listed. I grepped 20 arXiv citers and related papers for "shadow" together with step-size words:
  - Roldán 2305.17500 recovers the 1/(3β) bound for shadow DR when C = 0;
  - the GRAAL sharp-range paper 2610.34975 is about another method;
  - Shehu 2609.18373, as above.
  None of them treats the conjecture.
- **Web search** of the wording found nothing else.
- **Not read:** the published version (Springer is blocked) and Fan–Qin–Tan 2021 (journal only; their range 2/(9β+3ζ) is smaller anyway).
