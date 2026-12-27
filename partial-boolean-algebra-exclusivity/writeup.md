# Two conjectures about exclusive events in quantum logic are false

**AI-assisted proof (Claude)**

## The question

In quantum theory, not all yes/no questions can be answered by one measurement. A partial Boolean algebra describes such a situation: a set of events with a relation "commeasurable" (can be decided together), where "and" and "or" are defined only for commeasurable events, and where any family of pairwise commeasurable events lies in an ordinary Boolean algebra. A state gives each event a probability and is an ordinary probability on every Boolean part.

Two events a, b are exclusive, written a ⊥ b, if some event c has a ≤ c and b ≤ ¬c. Abramsky and Barbosa ("The logic of contextuality", arXiv:2011.03064, CSL 2021) study two principles:

- **Logical exclusivity (LEP):** exclusive events are commeasurable.
- **Probabilistic exclusivity (PEP):** in every state, the probabilities of pairwise exclusive events add up to at most 1. A single state "satisfies PEP" if this holds in that state.

Both hold in quantum theory. The authors prove that LEP implies PEP. For an algebra A they also construct A[⊥], the free algebra in which exclusive events of A have been made commeasurable, with a map η from A to A[⊥]. They prove that a state of the form ν̂∘η, with ν̂ a state of A[⊥], satisfies PEP. They conjecture both converses:

- **Conjecture 30:** PEP implies LEP.
- **Conjecture 31:** if a state ν of A satisfies PEP, then ν = ν̂∘η for some state ν̂ of A[⊥].

## Answer

**Both conjectures are false.**

This is a result about the logical framework, not about nature: quantum systems satisfy both principles. What fails is the hope that the probabilistic principle is as strong as the logical one.

The authors point out that an algebra without any states that violates LEP would refute Conjecture 30. The example below does not rely on that: it has many states.

## Counterexample to Conjecture 30 (12 events)

Take two measurements with three outcomes each: the first with outcomes a, x, u, the second with outcomes b, y, v. Identify u with "b or y", and therefore v with "a or x". Put c = v. So the second measurement can be seen as refining one outcome of the first, and the other way round.

- **LEP fails.** a ≤ c and b ≤ ¬c, so a ⊥ b. But a and b belong to different measurements only, so they are not commeasurable.
- **PEP holds.** Every event is a set of points among a, x, b, y. In every state ν, the relations ν(a)+ν(x) = ν(c) and ν(b)+ν(y) = 1−ν(c) give ν(a)+ν(x)+ν(b)+ν(y) = 1, and ν of each event is the sum over its points. So every state is an ordinary probability distribution on four points. Exclusive events are disjoint sets of points, so their probabilities add up to at most 1.

The same happens in a very simple physical setting: three two-valued measurements A, B, C where A, B can be done together and B, C can be done together, but not A, C. The events "A=0 and B=0" and "B=1 and C=0" are exclusive but not commeasurable, and every state comes from a joint distribution of A, B, C, so PEP holds.

## Counterexample to Conjecture 31 (30 events)

**Idea.** Take three events a, b, c with a ⊥ c and b ⊥ c, where a and b are commeasurable but the reasons for the two exclusions are unrelated. PEP then limits ν(a)+ν(c) and ν(b)+ν(c), but not ν(a or b)+ν(c). In A[⊥] the last sum is limited as well.

**The algebra.** Use five measurements in a cycle, each sharing one yes/no event with the next:

1. a and b, with all four combinations;
2. a and c₁, where a ≤ c₁;
3. c₁ and c, where c ≤ ¬c₁;
4. c and c₂, where c ≤ ¬c₂;
5. c₂ and b, where b ≤ c₂.

Measurement 1 shares b with measurement 5 and a with measurement 2. An event belonging to two measurements that are not neighbours is 0 or 1. It follows that pairwise commeasurable events always lie in one measurement: a family that did not would need three measurements that are pairwise neighbours, and a cycle of length five has none. So this is a partial Boolean algebra. It has 30 events.

**The state.** Let ν(a) = ν(b) = ν(c) = ν(c₁) = ν(c₂) = 1/2 and ν(a and b) = 0. Then exactly one of a, b happens, in measurement 2 a and c₁ always agree, in measurement 5 b and c₂ always agree, and in measurements 3 and 4 exactly one of c, c₁ and exactly one of c, c₂ happens.

**ν satisfies PEP.** Model the events as sets of points, a point being an assignment of truth values that respects the constraints in the list. Let P be the point with a = c₁ = 1 and b = c₂ = c = 0, Q the point with b = c₂ = 1 and a = c₁ = c = 0, R the point with a = b = c₁ = c₂ = 1 and c = 0, and Z the point with c = 1 and all others 0. An event of measurement 3 or 4 has probability ([contains Z] + [contains R])/2; every other event has probability ([contains P] + [contains Q])/2. Let S be a set of pairwise exclusive events. Exclusive events are disjoint, so each point lies in at most one member of S. Going through the possible witnesses gives, for an event g of measurement 3 or 4 and an exclusive event f that belongs to neither:

- if g contains R, then f contains neither P nor Q;
- if g contains Z but not P and not Q, then f does not contain both P and Q, and if it contains one of them it also contains R.

If some such g in S contains R, only Z and R contribute, and the sum is at most 1. If none contains R and none contains Z, only P and Q contribute, and the sum is at most 1. If g contains Z but not R, then Z contributes 1/2. If g also contains P or Q, that point is used up, and at most one of the two is left. If not, only one member of S can contribute P or Q, because it contains R, and it contributes one of them. In all cases the sum is at most 1.

**ν does not extend.** Let h be any morphism from A to a partial Boolean algebra E that makes the images of exclusive events commeasurable, for example η. Suppose ν = ν̂∘h for a state ν̂ of E. In E the events h(a), h(c), h(c₁) are pairwise commeasurable, and h(a) ≤ h(c₁), h(c) ≤ ¬h(c₁), so h(a)∧h(c) = 0. In the same way h(b)∧h(c) = 0. Since h(a), h(b), h(c) are pairwise commeasurable, h(a or b)∧h(c) = 0. So ν̂ gives ν(a or b) + ν(c) ≤ 1. But this sum is 1 + 1/2. ∎

So the states of A that come from A[⊥] satisfy strictly more than PEP.

## What Lean checks

`PartialBooleanAlgebra.lean` (Lean 4.36.0, Mathlib v4.36.0) defines partial Boolean algebras, exclusivity, LEP, states, PEP and morphisms as in the paper, and proves:

- `conjecture30_false`: there is a partial Boolean algebra that has a state, satisfies PEP and violates LEP;
- `conjecture31_false`: there are a partial Boolean algebra and a state that satisfies PEP, such that the state does not factor through any morphism to any partial Boolean algebra that makes exclusive events commeasurable.

It compiles without `sorry` and uses only the standard axioms (propext, Classical.choice, Quot.sound).

- `conjecture31_false_literal`: Conjecture 31 as stated, with A[⊥] given by the universal property of the paper's Theorem 1 (`IsExclExt`: η is a morphism that makes exclusive events commeasurable, and every other such morphism factors through it uniquely). For every such η : A → A[⊥], the state above is not ν̂∘η for any state ν̂ of A[⊥]. No result of the paper is assumed. The proof uses only the first two clauses of the universal property.

The Lean file does not construct A[⊥]. The paper's Theorem 1 says it exists, and the conjecture is only meaningful because it does; the disproof holds for every object with that property. The remark about the measurements A, B, C is not in the Lean file.

`check.py` builds the algebras independently and tests the axioms, the state and the largest sum over exclusive sets with exact fractions. The output is in `check_output.txt`.

## Earlier work

Searched on 26 December 2026: arXiv, GitHub, DataCite (which includes deleted Zenodo records) and the web. No answer to either conjecture was found.

The 12-event algebra itself is known: Liu, Wang, Wang, He and Wang (arXiv:2506.15071, Figure 1) use it as an example that violates LEP. They do not discuss PEP for it, or the conjectures. A survey by Higuchi (Zenodo 25633450, 25 December 2026) covers LEP and A[R]; a search of its text for the exclusivity principles found no answer to these conjectures.
