# Dimers on a square with two empty boundary sites

**AI-assisted proof (Claude)**

## The question

N. Allegra, *Exact solution of the 2d dimer model: Corner free energy, correlation functions and combinatorics*, Nuclear Physics B (2015), [arXiv:1410.4131](https://arxiv.org/abs/1410.4131), Section 5.2, Eqs. (90), (92), (93).

The dimer model describes a surface covered by two-atom molecules, each lying on a pair of neighbouring sites. On an L × L square lattice with L = 2n even, the number of complete coverings is

    Q_0(L) = 2^n · g²        (n = 1, 2, 3, …:  g = 1, 3, 29, 901, 89893, …).

Now leave two chosen sites empty (two "monomers"), both on the boundary of the square. Allegra writes the number of coverings as Q_2 = Q_0 · C, computes tables of C for L up to 14, and sees that the denominators are always g, or 2g, and never the g² that one would expect. The paper says "we conjecture" that this holds for all positions of the two sites on the boundary and all L:

    C = α / g,   so   Q_2 = 2^n · α · g,

where in the tables α is always an integer or half an integer. That integrality is what gives the formula its content, so it is what is proved here.

## The result

**The conjecture is true for every even L.** For any two boundary sites, 2α is an integer. Equivalently

    2^(n-1) · g  divides  Q_2.

The factor 2^(n-1) cannot be replaced by 2^n in general. With 2k empty boundary sites, Allegra's formula (96) then follows from the known Pfaffian formula (86).

The restriction to the boundary matters. For L = 6, of the 324 pairs of sites anywhere in the square that allow a covering, 184 give a number that is not divisible by g.

This is an exact counting statement about an idealised lattice model. It explains a pattern seen in tables. It makes no new prediction about nature.

## Proof

**Kasteleyn's matrix.** Let A be the L × L matrix of a path (1 for neighbours, 0 otherwise) and S the diagonal matrix with entries (-1)^x. Then S² = 1 and SA = -AS. Give horizontal bonds the sign 1 and vertical bonds in column x the sign (-1)^x. The signed matrix of the square is

    K = 1 ⊗ A + A ⊗ S.

By Kasteleyn's theorem, for any set R of empty boundary sites the number of coverings is the square root of |det K_R|, where K_R is K without the rows and columns of R. (Every bounded face of the remaining lattice is a unit square, and its four signs multiply to -1.) For R = {u, v} this gives Q_2 = Q_0 · |K⁻¹(u, v)|. So it is enough to prove two things:

1. |det K| = (2^n g²)², with an explicit integer g;
2. **2g · K⁻¹ has integer entries.**

**The polynomial w.** Since A and -A = SAS have the same characteristic polynomial, that polynomial is w(X²) for a monic integer polynomial w of degree n. The path has determinant ±1, so w(0) = ±1. Split w into its even and odd parts,

    w(X) = p(X²) + X q(X²),

and let **g = |Res(p, q)|**, the resultant.

**Step 1: 2g is a combination of w(X) and w(-X).** The resultant is an integer combination of p and q: g = p f + q h with integer polynomials f, h (up to sign). Put X² for X. Since 2p(X²) = w(X) + w(-X) and 2X q(X²) = w(X) - w(-X),

    2g·X = w(X)·U(X) + w(-X)·V(X)   with integer polynomials U, V.

**Step 2: integrality.** The mixed terms in K² cancel because SA = -AS, so

    K² = a + b,   a = 1 ⊗ A²,   b = A² ⊗ 1.

The matrices a and b commute and w(a) = w(b) = 0. Put X = a in step 1: 2g·a = w(-a) V(a). Also w(-a) = w(-a) - w(b) is divisible by -a - b. Hence 2g·a = (a + b)·k for an integer matrix k. Since A has an integer inverse, so does a, and

    K · (K k a⁻¹) = 2g.

So 2g·K⁻¹ = K k a⁻¹ has integer entries.

**Step 3: the determinant.** Let λ_i be the eigenvalues of A. Then det K² = ∏_{i,j} (λ_i² + λ_j²). Since w(X²) = ∏_i (X - λ_i), the product over j for fixed i is w(-λ_i²)², and ∏_i w(-λ_i²) = Res(w(X), w(-X))². So |det K| = Res(w(X), w(-X))². Finally, w(-X) = w(X) - 2X q(X²), which gives

    |Res(w(X), w(-X))| = 2^n · |w(0)| · |Res(w(X), q(X²))| = 2^n · Res(p, q)²  = 2^n g².

The last step uses Res(p(X²) + X q(X²), q(X²)) = Res(p(X²), q(X²)) = Res(p, q)².

**Conclusion.** Q_0 = 2^n g², and Q_2 = Q_0 |K⁻¹(u,v)| = 2^n g² · |N(u,v)| / (2g) = 2^(n-1) · g · |N(u,v)|, where N = 2g·K⁻¹ is an integer matrix. ∎

Step 2 holds for all entries of K⁻¹, not only those on the boundary. Only the link between K⁻¹(u, v) and the number of coverings needs boundary sites.

## What Lean checks

`DimerBoundary.lean` compiles with Lean 4.36.0 and Mathlib v4.36.0, with no `sorry` and only the standard axioms.

- `Dimer.main`: for every n ≥ 1 and any two different boundary sites, the number of coverings of the square is 2^n g², and 2^(n-1) g divides the number of coverings with the two sites empty. The coverings are counted directly from their definition (`Covering`, `Q`), and g is the resultant above.
- **Nothing is assumed.** Kasteleyn's theorem for the square with any set of boundary sites left empty (`KS.kasteleyn`: the number of coverings squared is |det K_R|) is a classical theorem of the 1960s, not a new result; the file proves it, with a proof of our own that stays inside two neighbouring rows and uses no planar topology:
  - `KS.det_sq`: for a symmetric ±1 matrix with a two-colouring, if every perfect matching gives the same signed term in the determinant, then |det| is the number of matchings squared;
  - `KS.inv_eq`: mod 2, the inversion count of a matching differs from its crossing count by quantities fixed by the colouring;
  - `KS.Xs_grid` and `KS.Vz_eq`: on the square only vertical dimers less than a row apart cross, and the sum of the columns of the vertical dimers equals the crossing count plus a term from the empty sites (counted row by row);
  - `KS.oZ_eq` and `KS.Rz_eq`: the remaining terms depend only on the empty sites, when these lie on the boundary.
  The earlier version, with Kasteleyn's theorem as a hypothesis, is kept as `Dimer.main_of_kasteleyn`.
- `Dimer.K_inv` (2g·K⁻¹ is an integer matrix) and `Dimer.K_det` (the determinant) are proved without any assumption.

Not in Lean: the case of more than two empty sites, the statement that 2^(n-1) cannot be improved, and the comparison with Allegra's trigonometric formula (91) for C.

`check.py` counts coverings directly, without signs, and confirms the result for all pairs of boundary sites for L = 2, 4, 6, 8, 10. It also tests Kasteleyn's theorem on 776 sets of empty boundary sites. The output is in `check_output.txt`.

## Earlier work

That Q_0 = 2^n g² is classical (Kasteleyn, Temperley and Fisher; see also W. Jockusch, *Perfect matchings and perfect squares*, 1994). Recent notes by Q. Wang (Zenodo 22088828 and 23432707, 2026) study powers of 2 dividing the number of coverings of an odd square with one empty site, which is a different question. We searched arXiv, the web, GitHub and DataCite on 27 December 2026 and found no earlier proof of Allegra's conjecture.

## Files

- `writeup.md`: this text
- `DimerBoundary.lean`: the Lean proof
- `check.py`, `check_output.txt`: exact numerical checks
