# The answer to Griffiths' question on (k+1)-sums versus k-sums is no

**AI-assisted proof (Claude)**

## The question

S. Griffiths, *(k+1)-sums versus k-sums*, INTEGERS 12 (2012), #A55; arXiv:1011.4495.

For a set A of n integers, k∧A is the set of integers that are sums of k distinct elements of A. Answering a question of Ruzsa, Griffiths proved

  |(k+1)∧A| / |k∧A| ≤ (n−k)/(k+1)    (2)

whenever n ≥ (k² + 7k)/2. Geometric progressions attain equality. He showed that n > 2k is necessary: arithmetic progressions violate (2) when n/2 ≤ k ≤ n−1. He also wrote that he does not believe n ≥ (k² + 7k)/2 is needed, and asked:

**Question 1.2.** Does (2) hold whenever n > 2k?

## Result

No. Take k = 3, n = 8 (so n > 2k) and

  A = {0, 1, 6, 7, 8, 10, 17, 18}.

Then |3∧A| = 30 and |4∧A| = 38, so

  |4∧A| / |3∧A| = 38/30 ≈ 1.267 > 5/4 = (n−k)/(k+1).

The two sum sets, which anyone can check by hand:
- 3∧A = {7, 8, 9, 11, 13, 14, 15, 16, 17, 18, 19, 21, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 41, 42, 43, 45}, which has 30 elements;
- 4∧A = {14, …, 19, 21, …, 46, 48, …, 53}, which has 38 elements (every integer from 14 to 53 except 20 and 47).

A second counterexample, with k = 4 and n = 10, is A = {1, 5, 13, 17, 32, 38, 40, 41, 65, 70}. Here |5∧A| = 137 and |4∧A| = 113, and 137/113 ≈ 1.212 > 6/5. So the failure is not confined to k = 3.

## Remarks (computed, not proved)

- For k = 3, n = 8, an exhaustive search over all sets with smallest element 0 and largest element at most 17 found no counterexample. So the example above, with diameter 18, has the smallest possible diameter. Another counterexample with the same counts is {0, 1, 3, 4, 7, 13, 17, 20}.
- When n = 2k + 1, inequality (2) holds with equality for every A, since taking complements gives |(k+1)∧A| = |k∧A|. So n = 2k + 2 is the first open case, and both counterexamples have n = 2k + 2.
- Searches (exhaustive for small diameters, plus hill-climbing) found no counterexample for k = 2 with n = 6, 7, 8, for k = 3 with n = 9, or for k = 5 with n = 12. The searches for k = 2, n = 8 and for the larger cases are not exhaustive. The true threshold for each k, between 2k + 3 and (k² + 7k)/2, remains open.

## Lean proof

`KSums.lean` (Lean 4.36.0, Mathlib v4.36.0) proves `griffiths_question_1_2_false`: the negation of the question exactly as Griffiths states it, for all k, all finite sets A of integers with |A| > 2k, and the ratio inequality over ℚ. The proof uses the k = 3 example, with both sum-set sizes computed by `decide`. It compiles with no `sorry`; `#print axioms` lists only propext, Classical.choice and Quot.sound.

## Files

- `KSums.lean` is the Lean proof.
- `check.py` verifies both counterexamples exactly.
- `s.c` is the exhaustive search over sets in [0, N] containing 0.
- `r.py` is the hill-climbing search.

## Earlier claims

A search of the web, GitHub code and repositories, the 10m-u open-problems catalog and the kolinhuang0427 results list found no earlier answer. The published INTEGERS version poses the question as open.
