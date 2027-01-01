# The carries kernels have real eigenvalues, in every base

**AI-assisted proof (Claude)**

**Source.** A. Borodin, P. Diaconis, J. Fulman, *On adding a list of numbers (and other one-dependent determinantal processes)*, Bull. AMS 47 (2010) 639–670, arXiv 0904.3740, Example 3.1. The carries (descent) process is determinantal with kernel K(i,j) = k(j−i), where

  Σ_m k(m) t^m = 1/(1 − (1−t)^b).

For b = 2 the n×n matrices K_n = [k(j−i)] are totally positive, so their eigenvalues are real. The authors write: "the correlation kernels for b ≥ 3 are not totally positive (for large enough matrix size), and we do not know if their eigenvalues are real."

**Answer: yes** (using a known real-rootedness theorem; see Credit). For every base b ≥ 2 and every n ≥ 1, every eigenvalue of K_n is real and lies in [0, 1).

## Credit: what was known, and what is ours

The real-rootedness in Step 2 is known. The polynomials A_{N,c} are exactly the polynomials U^d_{r,i}(1) = ((1 + t + ⋯ + t^{r−1})^d)^{⟨r,i⟩} (r = b, d = N, i = c) of K. Jochemko, *On the real-rootedness of the Veronese construction for rational formal power series*, IMRN 2018 (arXiv 1602.09139), whose Proposition 3.4 proves, by the same recursion, that they are real-rooted with negative, mutually interlacing roots for all r and d. Her argument builds on Savage and Visontai (Trans. AMS 2015, arXiv 1208.3831). The link between the carries chain and the Veronese construction is in Diaconis and Fulman, *Carries, shuffling, and symmetric functions* (arXiv 0902.0179, Section 5.1), through Brenti and Welker (arXiv 0712.2645), who proved real-rootedness for large b.

What is ours: the identity (★) linking the characteristic polynomial of the carries kernel K_n to A_{n+2,b−1}; the observation that (★), the standard determinantal fact below and Jochemko's proposition together answer the question of Borodin, Diaconis and Fulman; and a self-contained Lean proof of the whole statement, which proves the real-rootedness itself instead of citing it. We do not know whether (★) is classical; it may well be.

## Theorem

For N ≥ 1 and 0 ≤ c ≤ b−1, define the polynomial A_{N,c}(q) by

  Σ_{m≥0} C(bm + c + N − 1, N − 1) q^m = A_{N,c}(q) / (1 − q)^N.

(A_{N,c} has degree at most N − 1 and nonnegative integer coefficients.) Then

  det(xI − K_n) = b^{−(n+1)} · x^n · A_{n+2, b−1}((x − 1)/x).      (★)

Every A_{N,c} has only real, nonpositive roots. So if q_1, …, q_d are the roots of A_{n+2,b−1} (all q_j < 0), the eigenvalues of K_n are 1/(1 − q_j) ∈ (0, 1), together with 0 of multiplicity n − d.

## Proof

**Step 1 (characteristic polynomial).** K_n is an upper Hessenberg Toeplitz matrix: k(m) = 0 for m < −1 and k(−1) = 1/b. For such matrices, D_n(x) = det(xI − K_n) satisfies the first-row recursion, and with D_0 = 1,

  Σ_{n≥0} D_n(x) z^n = 1 / ( z (f(z/b) − x) ),  f(s) = 1/(1 − (1−s)^b),

that is,

  Σ_n D_n z^n = (1 − (1 − z/b)^b) / ( z (1 − x + x(1 − z/b)^b) ).      (1)

On the other side,

  Σ_{N≥1} A_{N,c}(q) v^N = Σ_m q^m Σ_N C(bm+c+N−1, N−1) ((1−q)v)^N = W(1−W)^{−(c+1)} / (1 − q(1−W)^{−b}),

where W = (1−q)v. Take c = b−1, q = (x−1)/x (so 1 − q = 1/x) and v = xz/b (so W = z/b). Since A_{1,b−1} = 1, subtracting the N = 1 term and dividing by x^2 z^2 / b gives

  Σ_{n≥0} b^{−(n+1)} x^n A_{n+2,b−1}((x−1)/x) z^n = (1 − (1−z/b)^b) / ( z (1 − x + x(1−z/b)^b) ),

which is (1). This proves (★). Each root q_j of A gives a linear factor (1 − q_j)x − 1 of x^{deg A}·A((x−1)/x); the remaining power of x gives the eigenvalue 0.

**Step 2 (real roots).** Counting j = 0, …, bm + c in C(bm+c+N, N) = Σ_j C(j+N−1, N−1) by residue class gives the recursion

  A_{N+1,c} = Σ_{c' ≤ c} A_{N,c'} + q · Σ_{c' > c} A_{N,c'},  with A_{1,c} = 1 for every c.

Put f_ℓ = A_{N, b−1−ℓ} (ℓ = 0, …, b−1). Then A_{N+1, b−1−k} = q Σ_{ℓ<k} f_ℓ + Σ_{ℓ≥k} f_ℓ. This is exactly the operation in Savage–Visontai, *The s-Eulerian polynomials have only real roots*, Trans. AMS 367 (2015), arXiv 1208.3831, the theorem used to prove their main theorem (going back to Haglund–Visontai and Wagner): if f_i and f_j are compatible, and q f_i and f_j are compatible, for all i < j, then the new family has the same two properties. The constant starting family trivially has both properties. By induction on N, every pair in each family is compatible, so each A_{N,c} is real-rooted. Its coefficients are nonnegative, so its roots are ≤ 0. Moreover A_{N,c}(0) = C(c+N−1, N−1) > 0, so the roots are < 0.

## Second view (probabilistic)

For any kernel, det(I + (x−1)K_{n}) is the probability generating function of the number of points. Here that is the number of descents of a uniform random word in {0,…,b−1}^{n+1} (checked exactly: scripts/des.py). It equals Π_i (1 + (x−1)λ_i) over the eigenvalues λ_i of K_n. So the eigenvalue question is the same as asking whether this descent polynomial of words has only real roots. Step 2 (Jochemko's Proposition 3.4, reproved here) shows it does. (Savage–Visontai prove the closely related ascent polynomial of k-ary words with the convention w_0 = 0, which is the case c = 0 of the same family.) As a consequence, the number of carries (descents) is a sum of independent Bernoulli(λ_i) variables. Poinas, *On determinantal point processes with nonsymmetric kernels* (EJP 2026, arXiv 2406.03360), Prop. on real spectra, gives this consequence once the eigenvalues are known to be real.

## Checks (exact, sympy)

- scripts/ident.py: identity (★) holds exactly for b ∈ {2,3,4,5,7}, n ≤ 12.
- scripts/pn.py: A_{n+2,b−1} has only real, negative roots for b = 3 and b = 4, n ≤ 40 (Sturm counts).
- Exact characteristic polynomials for b = 3, n ≤ 14: all roots real. 0 has multiplicity ⌊n/3⌋.
- scripts/chk.py: numerical eigenvalues match 1/(1 − q_j), e.g. b = 3, n = 8: 0 (twice), 0.00509, 0.0858, 0.282, 0.545, 0.795, 0.954.

## Claims search (1 Jan 2027)

No earlier statement of the answer found, but see Credit above for the known ingredients. Checked: OpenAlex title search; all 76 OpenAlex citers of the Bull. AMS paper, by title (Poinas 2026, the nonsymmetric-DPP paper that cites BDF for Hessenberg kernels, does not treat the question); GitHub issue, code and README searches for 0904.3740 and topic words; blakestone-x/math (has the Diaconis–Shao–Soundararajan carries work, not this); isitsolved/journal; He's index; MathNotSlop; 12fn/open-math-progress.

## Lean

Full formal proof: lean/CarriesKernelRealEigenvalues.lean (943 lines, sha256 prefix 879879aa80bd). It checks with Lean v4.36.0 and Mathlib v4.36.0. Only the standard axioms are used (propext, Classical.choice, Quot.sound). There is no sorry and no native_decide.

Definitions, all explicit in the file:
- `G b = ∑ (-1)^j C(b, j+1) t^j`, and `e b m` = the m-th coefficient of `(G b)⁻¹`.
- `kmat b n i j = e b (j + 1 − i)` when i ≤ j + 1, else 0. This is the paper's K(i,j) = k(j−i), with k(m) = e b (m+1).
- `X_mul_G`: t · G b(t) = 1 − (1−t)^b. So Σ k(m) t^m = 1/(1 − (1−t)^b), as in the paper.

Main theorems:
- `CarryK.carries_kernel_charpoly_splits` (every b ≥ 1 and every n): there is a multiset s of reals, each in [0,1), with charpoly(K_n) = ∏_{x∈s} (X − x).
- `CarryK.carries_kernel_eigenvalues_real` (b ≥ 2, n ≥ 1): every complex root μ of the characteristic polynomial of K_n has Im μ = 0 and 0 ≤ Re μ < 1.

The formal route differs slightly from the hand proof, in two ways:
1. The real-rootedness step uses a Frobenius-type recursion in N for fixed residue c = b−1: N·A_{N+1} = (b−1+N + (b−1)(N−1)q)·A_N + b q(1−q)·A_N'. The roots are tracked directly with the intermediate value theorem (simple, negative, and counted exactly). This replaces the Savage–Visontai compatibility theorem.
2. The link to K_n goes through an order-b linear recurrence for A_N. That recurrence is derived from the Frobenius recursion by induction (lemma Phi_zero). The determinant side uses first-column expansion of the Hessenberg–Toeplitz matrix and a power-series inverse.
