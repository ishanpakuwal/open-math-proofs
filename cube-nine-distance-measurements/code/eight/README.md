# Eight measurements (follow-up to 488), 1 Jan 2027

- mix.py: all 7-distance sets (C(28,7)) + one of 168 angles whose gradient lies in the span: 9,537,120 designs.
- so2.py: batched second-order test (one stress, form definite on the flex space; Hessians by finite differences).
  - 8 distances, rank 7 (89,787 designs): no genuine definite case (42 apparent ones have Q = 0, rigid sub-blocks).
  - 7 distances + 1 angle: 48 designs pass = ONE symmetry class (identical spectra), l7a_*.txt.
- exact8.py (sympy, exact): distances 01, 02, 16, 17, 34, 35, 36 and the right angle at 4 between 40 and 47
  (as (P0-P4)·(P7-P4) = 0): kernel dim 5, unique stress, minors -400/9, 1472/3, -3584/3, 29696/9, -65536/9:
  negative definite. So these 8 measurements determine the cube LOCALLY among planar-faced hexahedra.
- gs8.py: 3000 random least-squares solves with the same 8 values: 2053 non-congruent, 289 of them strictly convex
  (margin up to 0.56). So this design does NOT determine the cube globally, even among convex hexahedra.
- Not screened: 6 distances + 2 angles, or fewer distances.
