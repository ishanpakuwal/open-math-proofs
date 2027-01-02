# The number of generating tuples of M\_n(F\_q), up to conjugacy, increases with q

**AI-assisted proof (Claude)**

## The question

Kravchenko, Mazur and Petrenko, *On the smallest number of generators and the probability of generating an algebra*, [arXiv:1001.2873](https://arxiv.org/abs/1001.2873) (v2, 2010; Algebra & Number Theory 6 (2012) 243–291), Definition 1.3:

- g\_{k,n}(q) is the number of k-tuples of matrices in M\_n(F\_q) that generate M\_n(F\_q) as an F\_q-algebra;
- gen\_{k,n}(q) = g\_{k,n}(q)/|PGL\_n(F\_q)| (their Proposition 6.2). This is the largest m such that M\_n(F\_q)^m is k-generated.

Their Question 8.5 asks: "Given positive integers k and n, is gen\_{k,n}(q) an increasing function of q?" They say that a yes, together with their Question 8.4, is what is needed to extend their Theorem 8.3 to matrix algebras of size n ≥ 3. They have exact formulas for n = 2, 3 only. For n > 3 they have only the lower bound of Proposition 7.9, g\_{m,n}(q) ≥ q^{mn²} − 2^{(n+6)/2} q^{n²m−(m−1)(n−1)}, whose constant is too large to compare small q.

## Theorem

Let n ≥ 1 and k ≥ 1. Then gen\_{k,n}(q) is strictly increasing over prime powers q, except when k = 1 and n ≥ 2. In that case gen\_{1,n}(q) = 0 for every q, because a single matrix generates a commutative algebra.

For n = 1, gen\_{k,1}(q) = q^k. So from now on assume n ≥ 2 and k ≥ 2, and write e = k − 1 ≥ 1.

## Proof

**Step 1: an upper bound on non-generating tuples.** A k-tuple that does not generate M\_n(F\_q) lies in a maximal subalgebra. By the authors' Proposition 7.4, a maximal subalgebra is one of two kinds:

- the stabiliser A\_U of a subspace U of dimension d, with 1 ≤ d ≤ n−1, which has q^{n² − d(n−d)} elements;
- a subalgebra isomorphic to M\_{n/s}(F\_{q^s}) for a prime s dividing n, which has q^{n²/s} elements.

There are [n,d]\_q subspaces of dimension d, and

[n,d]\_q = ∏\_{i=1}^{d} (q^{n−d+i} − 1)/(q^i − 1) ≤ q^{d(n−d)}/φ(q), where φ(q) = ∏\_{i≥1}(1 − q^{−i}).

The algebras of the second kind form one conjugacy class, because they are the centralisers of the subfields F\_{q^s} ⊂ M\_n(F\_q), and all such subfields are conjugate by Skolem–Noether. The normaliser of such an algebra contains its unit group GL\_{n/s}(F\_{q^s}). So their number is at most

|GL\_n(F\_q)| / |GL\_{n/s}(F\_{q^s})| ≤ q^{n²} / (q^{n²/s} φ(q^s)) ≤ q^{n²(1−1/s)}/φ(q²).

Divide the union bound by q^{kn²}. The proportion of non-generating k-tuples is at most

β(q) = φ(q)^{−1} Σ\_{d=1}^{n−1} q^{−e d(n−d)} + φ(q²)^{−1} Σ\_{s | n prime} q^{−e n²(1−1/s)}.   (1)

So g\_{k,n}(q) ≥ q^{kn²}(1 − β(q)). We also have g\_{k,n}(q) ≤ q^{kn²}. Each term of β(q) decreases as q grows.

**Step 2: bounds on |PGL\_n|.** We have

|PGL\_n(F\_q)| = |GL\_n(F\_q)|/(q−1) = q^{n²−1} ∏\_{i=2}^{n}(1 − q^{−i}).

This gives c(q) q^{n²−1} ≤ |PGL\_n(F\_q)| ≤ q^{n²−1}, where c(q) = ∏\_{i≥2}(1 − q^{−i}). Also c(q) ≥ 1 − Σ\_{i≥2} q^{−i} = 1 − 1/(q(q−1)).

**Step 3: the ratio.** Let q < q' be prime powers and M = e n² + 1 ≥ n² + 1. Steps 1 and 2 give

gen(q') ≥ q'^{M}(1 − β(q')) and gen(q) ≤ q^{M}/c(q).

Therefore

gen(q')/gen(q) ≥ (q'/q)^M c(q) (1 − β(q')) ≥ (1 + 1/q)^{n²+1} c(q) (1 − β(q+1)),

because q' ≥ q + 1 and β decreases. This bound is at its smallest when k = 2. It remains to show that

R(q) := (1 + 1/q)^{n²+1} (1 − 1/(q(q−1))) (1 − β(q+1)) > 1 for every integer q ≥ 2.

Write a = (n²+1)/q and let b be the total of the two subtracted terms. Then (1+1/q)^{n²+1} ≥ 1 + a. Since (1+a)(1−b₁)(1−b₂) ≥ (1+a)(1−b), it is enough to show b < a/(1+a). Put Q = q + 1 ≥ 3.

- **n ≥ 4.** Let x = Q^{−e(n−1)} ≤ 1/27. Since d(n−d) ≥ (n−1)·min(d, n−d), the parabolic sum is at most 2Σ\_{j≥1} x^j ≤ (54/26)x. For a prime s | n we have n²(1−1/s) ≥ n²/2 ≥ 2(n−1). So the field sum is at most n·x² ≤ n 3^{−(n−1)} x ≤ (4/27)x. With φ(3) > 0.56 and φ(9) > 0.87, this gives β(Q) ≤ 3.9x ≤ 3.9/(q+1)³. Then b ≤ (1/(q−1) + 3.9q/(q+1)³)/q ≤ 1.29/q. Also 1.29/q < 17/(q+17) ≤ a/(1+a) for every q ≥ 2.
- **n = 3.** Use exact counts. There are 2(Q²+Q+1) parabolics, each of size Q⁷, and at most Q⁶/3 cubic-field algebras, each of size Q³. So β(Q) ≤ 2(Q²+Q+1)Q^{−2k} + Q^{6−6k}/3 ≤ 2(Q²+Q+1)/Q⁴ + 1/(3Q⁶). For q ≥ 3 this gives b ≤ 1.41/q < 10/(q+10). At q = 2 we get R(2) ≥ 1.5^{10} · 0.5 · (1 − 0.33) > 19.
- **n = 2.** There are Q+1 parabolics of size Q³ and Q(Q−1)/2 quadratic-field algebras of size Q². So β(Q) ≤ (Q+1)/Q² + 1/(2Q²). For q ≥ 3 this gives b ≤ (1/(q−1) + 1.05)/q ≤ 1.6/q < 5/(q+5). At q = 2 we get R(2) ≥ 1.5⁵ · 0.5 · (1 − 0.5) > 1.89.

So gen\_{k,n}(q') > gen\_{k,n}(q) whenever q < q'. ∎

For n = 2 the result also follows from the explicit formula gen\_{m,2}(q) = q^{2m−1}(q^m−1)(q^m−q)/(q²−1). The authors' earlier preprint math/0611674 notes that this formula is strictly increasing in q.

## Checks

`scripts/check.py` does two things:

1. It counts the pairs that generate M\_2(F\_q) for q = 2, 3, using the authors' Proposition 8.6 criterion det(AB − BA) ≠ 0. The counts are 96 and 3,888, which give gen = 16 and 162. Both agree with the paper's formula.
2. It evaluates R(q) with the exact union bound (1) for n = 2..12 and q = 2..5000. The smallest value is 1.0008, at n = 2, q = 5000. It is larger everywhere else, and R(q) → 1 from above like 1 + 3/q when n = 2.

## Remarks

- The proof only compares crude upper and lower bounds. It gives no information about the authors' Question 8.4 (is t = h₂(N(p))?), which stays open here.
- The bound with the exact constants of (1) is what makes small q work. The printed Proposition 7.9, with its factor 2^{(n+6)/2}, does not separate q = 2 from q = 3.

## Earlier claims

No earlier answer found. Searched:

- our own results;
- GitHub issues, READMEs and code for the arXiv id and the authors' names;
- the claim indexes MathNotSlop, 12fn, Toolblox, kolinhuang and KAVentures, and He's catalogue;
- the isitsolved/journal archive (code search for "Petrenko", "Kravchenko" with "generating", and "matrix algebra" with "generating"): no match (the five "matrix algebra" hits are unrelated papers on descent for triangle groups);
- the OpenAlex citers of the journal version (10 works), of which these were read: Sercombe–Shalev 2009.01115 (Random generation of associative algebras), Kravchenko–Mazur–Petrenko 1406.6465 (Generators of maximal orders) and 2509.00252 (On the probability of generating matrix incidence rings). None addresses Question 8.5.

Unread: the journal version (Algebra & Number Theory 2012). arXiv has only v1 and v2 (2010).
