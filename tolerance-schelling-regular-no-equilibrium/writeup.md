# Tolerance Schelling games on regular graphs need not have an equilibrium

**AI-assisted proof (Claude)**

## Question

Kanellopoulos, Kyropoulou and Voudouris, *Not all strangers are the same: the impact of tolerance in Schelling games* (arXiv 2105.02699; MFCS 2022, doi 10.4230/LIPIcs.MFCS.2022.60; Theoretical Computer Science 2023, doi 10.1016/j.tcs.2023.114065). There are λ types T1, ..., Tλ in a fixed order and a tolerance vector [t0, ..., tλ−1] with 1 = t0 ≥ t1 ≥ ... ≥ tλ−1 ≥ 0 and tλ−1 < 1. An agent of type Tℓ has utility Σk t|ℓ−k| nk / n, where nk is the number of its neighbours of type Tk and n the number of occupied neighbours (0 if n = 0). Games are balanced: every type has n/λ ≥ 2 agents. Agents jump to empty vertices; an equilibrium has no improving jump.

The paper shows that equilibria can fail to exist on trees, and proves existence on grids for several classes. Its conclusion asks (arXiv version, Section 5): "For instance, do equilibria always exist when the topology is a grid or a regular graph, for every tolerance vector? We believe that this is indeed the case". The journal version (accepted manuscript, Essex repository) keeps the question for 4-grids, 8-grids and regular graphs.

## Result

**No, for regular graphs.** Let H be the 6-regular connected graph on vertices 0, ..., 9 with the 30 edges

03 04 05 06 07 08 13 15 16 17 18 19 24 25 26 27 28 29 34 36 38 39 47 48 49 57 58 59 67 69

(graph6 ``IEnff^{^_``). Take λ = 3 with two agents of each type and four empty vertices. For every tolerance vector [1, t1, t2] with

  1 + t2 < 2 t1  and  t1 < 1

(for example [1, 2/3, 0] or [1, 3/4, 1/4]), the game has no equilibrium. Two other 6-regular graphs on 10 vertices (``IEnfnZ{]o``, ``IUZurzmmo``) behave the same way, with the same region of tolerance vectors.

## How it was found and checked

An exhaustive C search ([scripts/tol.c](scripts/tol.c)) over all connected regular graphs with 7 to 12 vertices, for λ = 3, two or three agents per type and a grid of tolerance vectors, found exactly these three graphs (for every tolerance vector tested, on a grid of step 1/12), all with two agents per type; no counterexample appeared outside the region below. A scan with step 1/30 gives the region above, and spot checks at denominators 60, 120, 100 and 1000 confirm its boundary. [scripts/tolver.py](scripts/tolver.py) rechecks [1, 2/3, 0] with exact fractions (18,900 placements, none an equilibrium). [scripts/tolcert.py](scripts/tolcert.py) shows that in every placement one jump is improving for all (t1, t2) in the region at once. This is because the gain of a jump is linear in (t1, t2) after clearing denominators, and the region is the triangle with corners (1/2, 0), (1, 0) and (1, 1) minus two of its sides.

## Lean

[lean/Tol.lean](lean/Tol.lean) (Lean 4 with Mathlib) defines the model as above, with real t1, t2, and proves

- `TolSG.no_equilibrium`: for all real t1, t2 with 1 + t2 < 2 t1, t1 < 1 and 0 ≤ t2, no placement with two agents of each type is an equilibrium;
- `TolSG.regular`, `TolSG.connected`: H is 6-regular and connected;
- `TolSG.region_ok`: such (t1, t2) satisfy 1 ≥ t1 ≥ t2 ≥ 0 and t2 < 1, so they are tolerance vectors of the model.

The proof enumerates the 18,900 placements with a counting generator (`gen`, with a membership lemma), split into 61 chunks by the types on vertices 0, 1, 2. For each placement it checks by `decide +kernel` that a listed witness jump has an integer certificate (`Cert`). The witnesses come from [scripts/gen2.py](scripts/gen2.py) and are only hints: the kernel checks each one. A general lemma (`cert_sound`) turns such a certificate into a strict utility gain for every (t1, t2) in the region. `#print axioms` shows only the standard axioms (propext, Classical.choice, Quot.sound). The search showing that no smaller regular graph works is a computer check outside Lean.

## Earlier claims

None found. Searched: the 22 works citing the conference or journal version (OpenAlex), none of which treats regular graphs for this model; GitHub issue, code and README searches for the arXiv id, title, authors and topic words; indexes of AI-written preprints and results; DataCite (Zenodo). Bilò, Bilò, Döring, Lenzner, Molitor and Schmidt, *Schelling Games with Continuous Types* (IJCAI 2023, arXiv 2305.06819), discuss this model but only restate that some graph has no equilibrium for every tolerance vector with t1 < 1.

## Still open

Grids (the other half of the question). Regular graphs with tolerance vectors outside the region above. Other numbers of types.
