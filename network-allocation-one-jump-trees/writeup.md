# Network allocation games: a tree with no 1-jump-stable allocation

**AI-assisted proof (Claude)**

## The question

Deligkas, Eiben, Schierreich and Voudouris, *Network Allocation Games with Anonymous Preferences* (arXiv 2607.23248, July 2026; also in Springer LNCS, doi 10.1007/978-3-032-38782-0_7), study agents placed on distinct vertices of a graph. Agent i's utility is u_i(x), where x is the number of agents on neighbouring vertices. An allocation is *1-jump stable* if no agent can strictly gain by moving to an empty vertex adjacent to her current one.

Their Theorem 8 shows that on trees a 1-jump-stable allocation always exists when every utility is binary. Theorem 6 shows that one can fail to exist on a graph with cycles. The conclusion says: "One question that remains open is to provide a complete dichotomy for 1-jump-stability on trees. Our algorithm for binary utilities cannot immediately work for other utility functions, such as single-peaked utilities, although there might exist a sophisticated modification that makes it work."

## Result

**Theorem.** Take the double star on 8 vertices: centres c and d joined by an edge, with three leaves on each centre. Place 5 agents who all have the same utility function u, with

u(2) > u(0) > u(1) > u(3)   (u(4) arbitrary),

for example u = (2, 1, 3, 0, 0) on x = 0, …, 4. Then no allocation is 1-jump stable.

So binary utilities can't be replaced by general utilities in Theorem 8, even with identical agents and even on a tree of diameter 3.

## Proof

Let S be the set of 5 occupied vertices; 3 vertices are empty. Let a and b be the numbers of occupied leaves of c and of d.

1. **c and d both empty.** Then 5 of the 6 leaves are occupied, so some centre, say c, has all three leaves occupied. A leaf agent of c has 0 neighbours. If she jumps to c, she has the other two leaves of c as neighbours (d is empty): count 2, and u(2) > u(0).

2. **Exactly one centre occupied, say c.** Then a + b = 4, a ≤ 3, so b ≥ 1.
   - a = 3, b = 1: the agent at c has 3 neighbours. She can jump to d, where she sees only the one leaf of d: u(1) > u(3).
   - a = 2, b = 2: a leaf agent of d has 0 neighbours. At d she sees the other leaf of d and the agent at c: u(2) > u(0).
   - a = 1, b = 3: the agent at c has 1 neighbour. She can jump to an empty leaf of c (there are two), where her only neighbour is c, now empty: u(0) > u(1).

3. **Both centres occupied.** Then a + b = 3. The centre agent at c has a + 1 neighbours and at d has b + 1. An agent who jumps from a centre to one of its empty leaves gets 0 neighbours.
   - a = 3, b = 0: d has 1 neighbour and three empty leaves: u(0) > u(1).
   - a = 2, b = 1: c has 3 neighbours and one empty leaf: u(0) > u(3) (since u(0) > u(1) > u(3)).
   - a = 1, b = 2 and a = 0, b = 3 are the same with c and d exchanged.

Every allocation has a profitable 1-jump. ∎

The value u(4) is never used, and the four inequalities are exactly what the cases need.

## Lean

`lean/NAG.lean` (124 lines, axioms `propext`, `Classical.choice`, `Quot.sound`) proves:

- `NAG.G_isTree`: the topology is a tree (Mathlib's `SimpleGraph.IsTree`).
- `NAG.no_one_jump_stable`: for every real-valued u with u 0 < u 2, u 1 < u 0, u 3 < u 1 and every injective allocation π of 5 agents, some agent i and some empty vertex z adjacent to π i satisfy u(count before) < u(count after the jump). The counts are the paper's definition: the number of agents j with π j adjacent to π i, before and after π is updated at i.

A finite statement over the 56 occupied sets is checked by `decide +kernel`; the rest transfers it to allocations of agents and to any real utility.

## Computations

- Every tree with at most 7 vertices, every number of agents and every profile of (possibly different) utility functions has a 1-jump-stable allocation (SAT search, `scripts/s.py`).
- On 8 vertices the double star with 5 agents is the only failing tree; with identical agents, exactly the orders with u(2) > u(0) > u(1) > u(3) fail there (`scripts/allord.py`).
- Single-peaked utilities (strict, as in the paper): no failure on any tree with at most 10 vertices (different utilities per agent) or at most 12 vertices (identical agents). Whether single-peaked utilities always admit a 1-jump-stable allocation on trees stays open.

## Earlier claims searched

OpenAlex title search and citers of the LNCS version (one citing paper, on refugee housing with restricted preferences, LNCS 2026; its text was not read); GitHub code, issue and README searches for the arXiv id, the title and "jump-stable"; the collections of kolinhuang0427, 12fn, alvinhhh, MathNotSlop, Toolbloxindex, DannyExperiments, sparklesviii23, 6/clank-lab, LuminaBench, isitsolved/journal and 10m-u/open-problems-catalog; He's index; DataCite. Nothing found on this question.
