# The point-SUS conjecture of Mieno, Inenaga and Bannai is false

**AI-assisted proof (Claude)**

## The question

Let S be a string of length n. A substring Q of S is a *shortest unique substring (SUS) for position p* if

1. Q occurs exactly once in S,
2. this occurrence contains position p, and
3. every substring of S that contains p and is shorter than Q occurs at least twice in S.

Write PS(S) for the set of all point SUSs of S, that is, all intervals [i, j] of S that are a SUS for at least one position. Mieno, Inenaga, Bannai and Takeda (arXiv 1609.07220; CPM 2017, LIPIcs 78, paper 24) proved that |PS(S)| ≤ (3n − 1)/2 for every string, and that this is tight when the alphabet may grow with n. For a fixed alphabet of size σ they built strings with n + σ − 2 point SUSs (their Theorem 11) and wrote in the conclusion:

> An interesting open question is to show a non-trivial upper bound of the maximum number of point SUSs for a fixed alphabet size σ. We conjecture that the tight upper bound matches our lower bound n + σ − 2.

The CPM version has the same sentence.

## The result

The conjecture is false. It fails for the binary alphabet, and for every alphabet size σ ≥ 3 it fails at every length n ≥ 2σ + 5. So reading the bound as meant only for large n does not save it: the family theorem below beats it at all large lengths.

**Small counterexamples.**

* `abbbc` (n = 5, σ = 3) has 7 point SUSs, but n + σ − 2 = 6. They are a, c, ab, bc and abb, bbb, bbc. The three substrings of length 3 are all SUSs for the middle b.
* `aabaaaabb` (n = 9, σ = 2) has 10 point SUSs, but n + σ − 2 = 9.

**Theorem.** For every σ ≥ 3 and every n ≥ 2σ + 5 there is a string of length n that uses exactly σ letters and has at least n + σ − 1 point SUSs.

Take t = σ − 3 and k = n − 2σ − 3 ≥ 2. Let c, d₁, …, d_t be distinct letters other than a and b, and let

  S(t, k) = aabaaaab · c · (b d₁)(b d₂)⋯(b d_t) · b^k.

It has length 9 + 2t + k = n and σ letters. Its point SUSs include the following 11 + 3t + k intervals. Positions are counted from 0, so c is at position 8 and the last separator x (c if t = 0, otherwise d_t) is at q = 8 + 2t.

* **11 SUSs inside aabaaaab·c.** These are the point SUSs of the 9-letter string aabaaaabc: aaba, aba, ba, baa, baaa, aaaa, aaab, aabc, abc, bc, c.
* **3 SUSs for each block b d_j.** The block gives d_j, (previous separator) b, and b d_j.
* **k SUSs for the tail.** These are x b^s for 1 ≤ s ≤ k − 1, and b^k.

So |PS(S)| ≥ 11 + 3t + k = n + σ − 1 > n + σ − 2. In fact equality holds; the script checks this for t ≤ 6, k ≤ 14.

## Why it works

The letters c, d₁, …, d_t each occur once, so every substring containing one of them is unique. This keeps the three parts from interacting.

* **Tail.** Take the tail position at distance s from the separator x. The substrings of S that contain it are of two kinds:
  * those that contain x, the shortest being x b^s;
  * blocks b^m inside the tail. These occur at least twice when m < k, and b^k occurs once, because the rest of S never has two b's in a row.

  So the SUS has length min(s + 1, k). Position s = k − 1 has two SUSs, x b^{k−1} and b^k. The k tail positions give the k intervals listed above.
* **Blocks.** Each b between two separators has the two SUSs "separator b" and "b separator", because b alone occurs many times. Each separator is its own SUS.
* **Start.** Consider a position p in aabaaaab·c. Every substring that contains p and goes past c is longer than the stretch from p to c, and that stretch is already unique. A substring of aabaaaab that contains the letter a can occur only inside aabaaaab, because a appears nowhere else. Occurrences can only increase when the string is extended. So the SUSs of these nine positions are exactly the 11 SUSs of aabaaaabc.

The gain over the paper's construction comes from aabaaaabc. Its 9 positions carry 11 point SUSs, because position 5 has four SUSs of length 4. The paper's strings reach only n + σ − 2.

## What Lean checks

`ShortestUniqueSubstrings.lean` (494 lines, Lean 4.36.0 with Mathlib) compiles with no `sorry`. The main theorems use only the standard axioms (propext, Classical.choice, Quot.sound). Strings are lists of natural numbers. The definitions follow the paper word for word:

* `occ S i L` counts the occurrences of S[i, i+L).
* `IsSUS S p i L` is conditions 1 to 3 above.
* `PS S` is the finite set of intervals that are a SUS for some position.

The main theorems are:

* `SUS.conjecture_false`: for all σ ≥ 3 and n ≥ 2σ + 5 there is a string S with `S.length = n`, `S.toFinset.card = σ` and `n + σ - 2 < (PS S).card`. This is the whole family theorem, proved for all t and k. Nothing is assumed.
* `SUS.abbbc`: `abbbc` (coded `[0,1,1,1,2]`) has 3 letters and exactly 7 point SUSs, by `decide`.
* `SUS.aabaaaabb`: `aabaaaabb` has 2 letters and exactly 10 point SUSs, by `decide`.

The supporting lemmas `family_PS`, `W_sub`, `tail_sus1`, `tail_sus2`, `mid_sus1` to `mid_sus3` and `base_all` prove that each interval listed above is a SUS of S(t, k).

## Computer checks (not needed for the proof)

`check.py` computes PS straight from the definition, independently of the Lean file. Its output is in `check_output.txt`. It checks:

* both small examples;
* the family, which has exactly n + σ − 1 point SUSs for t = 0..6 and k = 2..14;
* the exact maxima over all strings with at most 2 letters (n ≤ 15) and at most 3 letters (n ≤ 10).

The binary maximum equals n for n ≤ 8 and for n = 10 and 11, and exceeds n everywhere else checked. A faster exhaustive search (not included) found binary maxima of n + 1 for n = 12 to 17 and n + 2 for n = 18 to 26. Over three letters the maximum reaches n + 4 at n = 16 (`abbbbccbbcbcbbba`).

For the binary alphabet the family theorem above does not apply. The string aaabaabaaaababaaaaaabb followed by b^k has n + 1 point SUSs for every k from 1 to 40 (computer only). Whether the excess over n + σ − 2 is bounded for a fixed alphabet is open. The best upper bound known is still (3n − 1)/2.

## Earlier work

* The arXiv version (v2, 2017) and the CPM 2017 version state the conjecture as open.
* The 2020 survey of SUS queries by Abedin, Külekci and Thankachan (Algorithms 13(9), 224) was read only in part; its concluding section was not available from here.
* The 2025 paper on MUSs crossing a position (arXiv 2508.16092) does not address the conjecture.
* Searches of arXiv, Zenodo (including deleted records), GitHub issues of the AI-mining projects and the web found no earlier counterexample or claim.
