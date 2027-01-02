# The divisibility graph of A\_9 has diameter 5

**AI-assisted proof (Claude)**

**Source.** A. Abdolghafourian and M. A. Iranmanesh, *Divisibility graph for symmetric and alternating groups*, [arXiv:1407.4323](https://arxiv.org/abs/1407.4323) (Comm. Algebra 43 (2015)). For a finite group G, the divisibility graph D(G) has as vertices the conjugacy class sizes greater than 1. Two sizes are adjacent when one divides the other. Its diameter means the largest diameter of a connected component. The paper shows diam D(S\_n) ≤ 8 and diam D(A\_n) ≤ 10, and ends with **Conjecture 1**: "The best upper bound for the diameter of D(S\_n) and D(A\_n) is 4."

**Theorem.** diam D(A\_9) = 5 and diam D(A\_10) = 5. So the conjecture fails for alternating groups. The symmetric-group half (diam D(S\_n) ≤ 4) is untouched here: the conjecture is refuted for alternating groups only.

## A\_9

|A\_9| = 181,440. An even cycle type λ with S\_9-centraliser order z\_λ gives an A\_9-class of size 362,880/z\_λ. The exception is when the parts of λ are distinct and odd: then the S\_9-class splits into two A\_9-classes of size 181,440/z\_λ. The vertex set of D(A\_9) is

168 (3·1^6), 378 (2²·1^5), 945 (2^4·1), 2240 (3³), 3024 (5·1^4), 3360 (3²·1³), 7560 (4·2·1³ and 3·2²·1²), 9072 (5·2²), 11340 (4²·1), 12096 (5·3·1, split), 15120 (4·3·2), 20160 (9, split), 25920 (7·1²), 30240 (6·2·1).

Take 2240 = 2^6·5·7 and 11340 = 2²·3^4·5·7.
- The only neighbour of 2240 is 20160 = 9·2240. Every other vertex is either divisible by 3 but not by 2240, or does not divide 2240.
- The neighbours of 20160 are 168, 2240 and 3360.
- The neighbours of 11340 are 378 and 945.
- Neither 168 nor 3360 is adjacent to 378 or to 945 (no divisibility in either direction). So there is no path of length 4 from 2240 to 11340. 
- A path of length 5 exists: 2240 – 20160 – 168 – 3024 – 378 – 11340.

Hence d(2240, 11340) = 5. A BFS over all pairs confirms that the diameter is exactly 5.

## A\_10

Computed the same way: diam D(A\_10) = 5. An extremal pair is 22400 (3³·1) and 72576 (5·2²·1), with path 22400 – 201600 – 240 – 90720 – 6048 – 72576.

## Computations

`scripts/diameters.py` computes diam D(S\_n) and diam D(A\_n) and the number of components for n ≤ 31.
- For S\_n the diameter is at most 4 throughout (4 only at n = 9, 10).
- For A\_n it is 5 at n = 9, 10 and at most 4 otherwise.

`scripts/an_path.py` lists the class sizes and an extremal path. The S\_n part of the conjecture, and whether A\_n has diameter ≤ 4 for all n ≥ 11, remain open here.

## Earlier work

Our own results, GitHub issues (topic words and author names), the MathNotSlop, 12fn, Toolblox, kolinhuang, KAVentures and kyleglsn22-spec READMEs, and Z. He's index.csv have nothing on this. The OpenAlex citers of the journal version (7) were checked, and the arXiv texts of two of them (1612.04410, 1407.4326) do not mention the conjecture. The journal text (Comm. Algebra 2015) is unread and may differ from arXiv v1.
