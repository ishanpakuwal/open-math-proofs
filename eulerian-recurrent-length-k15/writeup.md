# Jimbo's conjecture on Eulerian recurrent lengths fails for K\_15

**AI-assisted proof (Claude)**

## The question

For an Eulerian circuit C of a graph G, a *subcycle* is a closed subwalk of C that is a cycle: the stretch of C between two consecutive visits to the same vertex when no other vertex repeats in between. The length of the shortest subcycle is the *girth* of C. The largest girth of an Eulerian circuit of G has been studied under several names. Ramírez-Alfonsín called it the *spread* ("The spread of K\_n", Discrete Math. 175 (1997) 221–229), Oksimets called it the *girth* of Euler tours, Jimbo the *Eulerian recurrent length* e(G), and Tan and others speak of k-locally self-avoiding Eulerian circuits. We write e(K\_n) for complete graphs of odd order n.

What is known for odd n:

- N. Oksimets, "Euler Tours of Maximum Girth in K\_{2n+1} and K\_{2n,2n}", Graphs Combin. 21 (2005) 107–118. As summarised in J. Tan's thesis (*Quartic planar graphs*, ANU 2018, Theorem 4.8): for K\_{2n+1} with n ≥ 2 the maximum girth lies between 2n − 3 and 2n − 1, and it is 4 for K\_7. So n − 4 ≤ e(K\_n) ≤ n − 2 in our notation. We read only the abstract of the Oksimets paper, which states these bounds; the first study of complete graphs is credited to Ramírez-Alfonsín.
- S. Jimbo, independently: the same bounds; e(K\_n) = n − 3 for n = 7, 9, 11, 13 by exhaustive computer search; and the improved upper bound e(K\_n) ≤ n − 3 for odd n ≥ 7. The later papers credit this bound to Jimbo (2015) and to Jimbo–Maruoka, "The Upper Bound on the Eulerian Recurrent Lengths of Complete Graphs Obtained by an IP Solver", WALCOM 2019, LNCS 11355. We have read only that paper's abstract, which states the bound for every odd n ≥ 15 (with the computational core done by an integer programming solver), not its proof.

So for odd n ≥ 15 the value is n − 4 or n − 3. Jimbo conjectures the smaller one:

> "We conjecture that e(n) = n − 4 holds for any odd integer n ≥ 15." (S. Jimbo, RIMS Kôkyûroku 2051 (2017). The same conjecture appears in S. Jimbo, IOP Conf. Ser.: Mater. Sci. Eng. 58 (2014) 012019, and in FIT 2018 paper A-019. Tan's 2018 thesis repeats it as open: k = 2n − 3 for larger complete graphs of odd order.)

The FIT 2022 paper A-016 (Jimbo and coauthors) states the first case separately as Conjecture 2, e(K\_15) = 11. It describes a computer search for a K\_15 circuit of girth 12 that could not be completed (estimated search space about 2^55 to 2^60) and leaves it as future work.

## Result

**Theorem.** K\_15 has an Eulerian circuit in which any two visits to the same vertex are at least 12 steps apart. Hence e(K\_15) ≥ 12, and the conjecture e(K\_n) = n − 4 for odd n ≥ 15 (in particular e(K\_15) = 11) is false. Together with the upper bound e(K\_n) ≤ n − 3, credited to Jimbo, this gives e(K\_15) = 12. That equality depends on the upper bound, whose proof we know only second-hand, from the later papers; the Lean file proves only e(K\_15) ≥ 12. In Oksimets's notation (K\_{2n+1}, n = 7), the maximum girth of an Euler tour of K\_15 is 2n − 2 = 12.

The circuit (vertices 0 to 14, 105 steps, closing back to the first vertex):

```
0 1 5 3 10 6 9 14 12 11 2 4 7 13 5 0 10 8 9 3 14 1 2 6 4 11 7 5 10 13 12 3 0 8 14
6 1 11 9 5 4 10 2 3 7 0 12 8 6 11 14 13 4 1 9 10 7 2 12 5 6 0 11 3 4 8 1 13 9 7
12 10 14 0 2 5 11 8 3 13 6 7 1 12 4 0 9 2 14 5 8 13 11 10 1 3 6 12 9 4 14 7 8 2 13
```

Every stretch between two visits to the same vertex is a closed subwalk of length at least 12, so every subcycle has length at least 12 (some have length exactly 12).

## How it was found

The circuit has a symmetry of order 5. Let σ be the permutation of the vertices made of the three 5-cycles (0 1 2 3 4)(5 6 7 8 9)(10 11 12 13 14). The circuit is determined by its first 21 vertices: position p + 21 carries σ applied to the vertex at position p. Every edge orbit of K\_15 under σ has exactly 5 edges, there are 21 orbits, and the 21 steps of one block use each orbit once, so the five blocks together use every edge exactly once. A randomized backtracking search over blocks, which checks the gap condition as it goes, finds such circuits in seconds. The same search with the cyclic shift of Z\_15 (r = 15) or with r = 7 finds none.

## Lean

`ERL15.lean` (sha256 14c2fba071cbcb416f38e2e9853f1ca38c881078e4c8a490a485014b5d7b9595, about 11 s with Lean 4 and Mathlib, standard axioms only, no sorry) defines the circuit `ERL15.s : ZMod 105 → Fin 15` and proves:

- `steps_are_edges`: consecutive vertices differ, so each step is an edge of K\_15;
- `each_edge_once`: each of the 105 edges {u, v} is traversed exactly once;
- `gap_ge_12`: for positions p ≠ q with the same vertex, the forward distance (q − p) in ZMod 105 is at least 12.

The three facts are checked by `decide +kernel`. The upper bound e(K\_n) ≤ n − 3 is not part of the Lean file.

## Other n (computer search, no result)

- n = 17: no tour of girth 14 has a block symmetry of the kind used for K\_15, since 136 = 8 · 17 has no odd divisor other than 17, and the Z\_17 case is unsatisfiable (blocksat.py). A symmetry that reverses the tour is also impossible, by counting the edges it fixes.
- n = 19, 21 and 23: a SAT search over one symmetric block (blocksat.py, which finds a K\_15 tour in about 20 seconds) ran for 40 minutes for n = 19 with two 9-cycles, n = 21 with three 7-cycles or four 5-cycles, and n = 23 with two 11-cycles. It neither finished nor found a tour.

Whether e(K\_n) = n − 3 for other odd n ≥ 17 is open.

## Earlier claims

No earlier girth-12 tour of K\_15, and no claim that the conjecture fails, was found. Searched:

- under all the names above ("Eulerian recurrent length", "girth" of Euler tours, "spread", "locally self-avoiding");
- OpenAlex, including both papers citing Oksimets 2005 (Tan 2019 arXiv 1910.02819 and Tan's thesis);
- GitHub issues, code and READMEs, several collections of AI-written results, and Z. He's catalogue;
- DataCite and web searches.

Read only in part: the abstracts of Oksimets 2005 (bounds 2n − 3 ≤ g ≤ 2n − 1 for K\_{2n+1}, and g(K\_7) = 4) and of the WALCOM 2019 paper (the upper bound n − 3). Unread: the full text of both, Oksimets's theses, Ramírez-Alfonsín 1997, and Jimbo's 2015 paper. Applied papers on encoded readout of particle detectors, which use these circuits, also quote n − 4 for odd n.

## Files

- `lean/ERL15.lean`: the Lean proof.
- `scripts/k15.txt`: the circuit as printed by the search.
- `scripts/verify.py`, `scripts/check_output.txt`: an independent check of the circuit.
- `scripts/symr.c`: the randomized symmetric search (`./symr 15 12 5 <seed> 1 200000`).
- `scripts/blocksat.py`: the SAT search over one symmetric block (`python3 blocksat.py 15 12 5`); `scripts/chk.py` checks a circuit printed by it.
