# Code for "Six measurements never determine a regular hexagon"

Requirements: Python 3 with numpy, mpmath and sympy; a C compiler.

| file | what it does | time |
|---|---|---|
| meas.py, prep.py | measurement list (120 kinds), symmetry permutations, gradients at H | seconds |
| en.c | enumeration of all C(120,6) designs: trivial / rank 6 / rank-deficient, writes one representative per symmetry class (dep_canon.txt) | ~10 min, 1 core |
| en2.c, en2.out | independent second enumeration (own list, analytic gradients, Gram–Schmidt, own orbit count); prints the four counts | 11 min, 1 core |
| find2.py, find3.py | certificate search: fix a subset S of vertices at H, Newton for the rest (find3 also drops implied angles) | ~30 min on 4 cores for all 1,539,513 classes (most take seconds; the hardest 79,347 took 20 min) |
| certificates.txt.gz (not in the repository: 168 MB, sha256 6dd8826f9521eef8ba38a93ade1940127b3ac6c2d019572da14e8df225b7c372) | 1,539,477 lines `design \| S \| x*` (12 coordinates); regenerate with find2.py, find3.py and find4.py | |
| check.py | independent checker (40 digits, analytic gradients, Newton–Kantorovich, non-congruence gap, strict convexity on the whole ball) | about 65 certificates per second per core; the 1.46 million of the last run took 95 min on 4 cores (about 6.5 core-hours in all) |
| last3.py, last33.py, f33.txt | exact symbolic flexes for the 36 classes without certificates | 2 min |
| find4.py, convsel.py | convex replacement certificates for the 213 classes whose first certificate was not strictly convex; convsel.py lists non-convex certificates (floating point) | seconds |
| cover.py | checks that every class in dep_canon.txt.gz has a certificate line or an exact flex (existence only; check.py verifies the certificates) | 1 min |
| pathcount2.py | counts the classes with an exact path family through H (local failure) | 20 s |

To recheck the proof from the certificates alone:

    python3 check.py <(zcat certificates.txt.gz)    # expect: ok 1539477 fail 0
    python3 last3.py; python3 last33.py              # expect: True for all, "covered 33 of 33"
    python3 cover.py                                  # expect: missing 0

and to recheck the counts: `gcc -O3 -o en2 en2.c -lm && ./en2`.
