# Physics results

Part of [Open math proofs](README.md). The table of these results is in the [README](README.md#physics).

**AI-assisted proofs (Claude).** Treat each result as a claim to be checked.

### 53. Telling noisy quantum states apart
Folder: [noisy-state-discrimination-tradeoff](noisy-state-discrimination-tradeoff) · [Write-up](noisy-state-discrimination-tradeoff/writeup.md)

- **Question.** Schmid and Spekkens, *Contextual advantage for state discrimination*, Phys. Rev. X 8 (2018) 011015, [arXiv:1706.04588](https://arxiv.org/abs/1706.04588). Two quantum states are to be told apart in a noisy experiment. The authors find a one-qubit experiment whose success rate is given by a formula in the noise and in how easily the two states are confused (their equation 36). They conjecture that no qubit experiment does better.
- **Result.** The conjecture is true, and it holds in every finite dimension, not only for qubits. The possible combinations of success rate, confusability and noise are described exactly, and a qubit already reaches all of them. Infinite-dimensional systems are not covered.
- **How it is proved.** By hand, with an argument of the same type as Tsirelson's proof of the quantum bound for Bell's inequality. A numerical search over about 57,000 models found no violation.
- **Lean.** The full result is checked, with nothing assumed.
- **Earlier claims.** The answer was already known numerically. Tavakoli, Zambrini Cruzeiro, Uola and Abbott, *Bounding and simulating contextual correlations in quantum theory*, PRX Quantum 2 (2021), [arXiv:2010.04751](https://arxiv.org/abs/2010.04751), confirmed the formula by computer to within 10⁻⁵ on a grid of values, and the credit for that is theirs. What is added here is an exact proof for all values. We found no earlier one.

### 54. Probe states for a one-qubit detector
Folder: [qubit-optimal-probe-states](qubit-optimal-probe-states) · [Write-up](qubit-optimal-probe-states/writeup.md)

- **Question.** Xiao, Wang, Dong and Zhang, *Optimal and two-step adaptive quantum detector tomography*, Automatica 141 (2022) 110296, [arXiv:2106.09255](https://arxiv.org/abs/2106.09255), Appendix B. A quantum detector is calibrated by sending it known probe states. The authors conjecture that optimal sets of M one-qubit probe states exist only for M = 4, 6, 8, 12 and 20, the numbers of corners of the five Platonic solids.
- **Result.** The conjecture is false. Optimal sets exist exactly for M = 4 and every M ≥ 6. The smallest number that the conjecture misses is 7.
- **How it is proved.** By hand. Two parallel rings of states on the Bloch sphere give an explicit optimal set, and a short argument rules out M ≤ 3 and M = 5.
- **Lean.** The full result is checked from the paper's definition of optimal probe states, with nothing assumed. This includes the paper's own Theorem 1 for one qubit, which gives the smallest possible values.
- **Earlier claims.** The underlying geometry was known. Optimal sets are the same as spherical 2-designs on the sphere, and Y. Mimura (Graphs and Combinatorics 6 (1990) 369–372) proved that these exist exactly for 4 points and for 6 or more. What is added here is the link that settles the conjecture, a short proof with explicit states, and the Lean check. We found no earlier note that the conjecture fails.

### 55. Correlations in time and Tsirelson's bound
Folder: [temporal-tsirelson-bound](temporal-tsirelson-bound) · [Write-up](temporal-tsirelson-bound/writeup.md)

- **Question.** Le, Pollock, Paterek, Paternostro and Modi, *Divisible quantum dynamics satisfies temporal Tsirelson's bound*, J. Phys. A 50 (2017), [arXiv:1510.04425](https://arxiv.org/abs/1510.04425). Bell's inequality limits correlations between distant measurements to 2 in classical physics, and Tsirelson's bound limits them to 2√2 in quantum theory. The paper studies the same quantity for one system measured at different times, and makes two conjectures for a qubit. First, it is at most 2√2 whenever the evolution does not depend on what was measured. Second, it is at most 2 if the system starts in the maximally mixed state and the middle step of the evolution is entanglement-breaking.
- **Result.** The first conjecture is true, in every finite dimension. The second is false: an explicit qubit example reaches (1 + √10)/2 ≈ 2.081. Numerically the largest value in that setting is about 2.0998, but that is not proved.
- **How it is proved.** By hand. The bound follows from two standard operator inequalities, and the counterexample can be checked line by line.
- **Lean.** The bound for all finite dimensions and the counterexample are checked, with nothing assumed. The value 2.0998 is by script only.
- **Earlier claims.** None found. The paper itself proves special cases of both conjectures. We read its arXiv version, not the journal version.

### 56. Telling qutrit SIC measurements apart
Folder: [qutrit-sics-estimation-fidelity](qutrit-sics-estimation-fidelity) · [Write-up](qutrit-sics-estimation-fidelity/writeup.md)

- **Question.** Zhu, *Quantum measurements in the light of quantum state estimation*, PRX Quantum 3 (2022) 030306, [arXiv:2111.02841](https://arxiv.org/abs/2111.02841), Conjecture 1. A SIC is a highly symmetric quantum measurement. For three-level systems (qutrits) there is a whole one-parameter family of them. Do two of them perform equally well at estimating an unknown state from three copies only when they are the same up to a change of basis?
- **Result.** Yes. There is also a simple formula for how the performance depends on the parameter, and it strictly increases over the range that covers all cases.
- **How it is proved.** By hand. Symmetry reduces the problem to a few explicit eigenvalues. The step from the family to all qutrit SICs uses the published classification of Hughston and Salamon, [arXiv:1410.5862](https://arxiv.org/abs/1410.5862).
- **Lean.** Not complete. The conjecture is checked for the whole one-parameter family with nothing assumed. For all qutrit SICs, Lean takes the Hughston–Salamon classification as a stated hypothesis and does not prove it.
- **Earlier claims.** None found. An open GitHub issue from October 2026 lists the conjecture as a problem to attempt.

### 57. Bound entanglement as a measurement resource
Folder: [ppt-metrology-bound](ppt-metrology-bound) · [Write-up](ppt-metrology-bound/writeup.md)

- **Question.** Pál, Tóth, Bene and Vértesi, *Bound entangled singlet-like states for quantum metrology*, Phys. Rev. Research 3 (2021) 023101, [arXiv:2002.12409](https://arxiv.org/abs/2002.12409), Conjecture 1. Some entangled states cannot be distilled into pure entanglement, but can still make a measurement more precise. Two parties each hold a qubit and a further system of dimension d. How precise can a measurement get with states that have a positive partial transpose (PPT), which include these? The conjecture says that the quantum Fisher information is at most 16√d/(1+√d). Separable states reach 8, and no state exceeds 16.
- **Result (partial).** The conjecture is true for every PPT state with no coherence between the even qubit sector (00, 11) and the odd one (01, 10). For all PPT states we prove a slightly weaker limit, at most 3.5% above the conjectured value. The conjectured value is reached for every d. The exact maximum is still open for PPT states that do have coherence between the two sectors.
- **How it is proved.** By hand. A bound on the Fisher information from any decomposition of the state is combined with an inequality that follows from the positive partial transpose.
- **Lean.** All three statements above are checked, with nothing assumed. The conjecture itself is not proved in full, by hand or in Lean.
- **Earlier claims.** No proof or disproof found, in whole or in part. The states that reach the value are due to the authors, and the version for every d is due to Haobo Ma and Wenlin Zhang on GitHub, who settled a different question from the paper.

### 58. Entanglement in dual-unitary circuits
Folder: [dual-unitary-transfer-matrix](dual-unitary-transfer-matrix) · [Write-up](dual-unitary-transfer-matrix/writeup.md)

- **Question.** Reid and Bertini, *Entanglement barriers in dual-unitary circuits*, Phys. Rev. B 104 (2021) 014301, [arXiv:2103.12794](https://arxiv.org/abs/2103.12794), Appendix B. The late-time entanglement in a class of quantum circuits is governed by high powers of a matrix built from a unitary W, which acts on two systems of dimensions χ and d. The authors conjecture that (i) its norm, meaning its largest singular value, is d² for all W, and (ii) for almost all W, what remains after removing the leading part has norm below d².
- **Result (partial).** As written, part (i) is false: the swap gate is a counterexample. With eigenvalues in place of singular values, part (i) is true for every W. Part (ii) for eigenvalues is proved when χ divides d or χ is a power of d. In those cases this is enough for the paper's use of the conjecture. Part (ii) for eigenvalues is open for all other χ and d.
- **How it is proved.** By hand. Powers of the matrix have the same form as the matrix itself, which bounds every eigenvalue. Part (ii) then follows from one explicit example for each pair of dimensions listed.
- **Lean.** Not complete. Lean checks part (i) for eigenvalues in full: for every W, the largest modulus of an eigenvalue of the paper's matrix is exactly d². It also checks the counterexample to the trace inequality from which the authors hoped to derive part (i). Everything about almost all W, including part (ii), is by hand only.
- **Earlier claims.** None found. We read version 2 on arXiv, which its authors describe as the journal version.

### 59. A layer invisible from both sides
Folder: [two-sided-invisibility](two-sided-invisibility) · [Write-up](two-sided-invisibility/writeup.md)

- **Question.** Mostafazadeh, J. Phys. A 49 (2016) 445302, [arXiv:1605.06292](https://arxiv.org/abs/1605.06292), Conjecture 1. A thin layer with balanced gain and loss can let light through from one side almost as if the layer were not there, while reflecting light from the other side. The paper solves the standard model of such a layer exactly. It conjectures that the Bessel functions J_(ν+1) and J_(1−ν) have no common zeros other than 0 when ν > 0. If so, the layer is exactly invisible from both sides only at a simple list of wavenumbers.
- **Result.** The conjecture is false. The two functions share a zero at ν ≈ 1.1353, x ≈ 5.3068, and there are infinitely many such cases. Each gives a layer that is exactly invisible from both sides at a wavenumber missing from the paper's list. This is a statement about the model, not a proposal for a device.
- **How it is proved.** By hand. As ν grows from 1 to 2, the zeros of one function move up and those of the other move down, so they must cross.
- **Lean.** The common zero, the invisibility from both sides and the failure of the paper's "only if" statement are checked, with nothing assumed. That there are infinitely many common zeros is by hand only.
- **Earlier claims.** None found. It was already known that Bessel functions of other orders can share zeros. We read the paper's arXiv version, not the journal version.

### 60. Exclusive events in quantum logic
Folder: [partial-boolean-algebra-exclusivity](partial-boolean-algebra-exclusivity) · [Write-up](partial-boolean-algebra-exclusivity/writeup.md)

- **Question.** Abramsky and Barbosa, *The logic of contextuality*, CSL 2021, [arXiv:2011.03064](https://arxiv.org/abs/2011.03064), Conjectures 30 and 31. Partial Boolean algebras describe yes/no events that cannot all be measured together. One principle says that events which exclude each other can be measured together. Another says only that the probabilities of such events add up to at most 1. The first implies the second. The authors conjecture that the second also implies the first (30), and a similar converse for single states (31).
- **Result.** Both conjectures are false. The counterexamples have 12 and 30 events. This is about the logical framework, not about nature, since quantum theory satisfies both principles.
- **How it is proved.** By hand, with explicit examples: two three-outcome measurements that refine each other, and five measurements arranged in a cycle.
- **Lean.** Both counterexamples are checked, with nothing assumed. For Conjecture 31, the paper's extended algebra is described by its defining property rather than constructed, and the disproof holds for every algebra with that property.
- **Earlier claims.** No answer to either conjecture found. The 12-event algebra was already known: Liu, Wang, Wang, He and Wang, [arXiv:2506.15071](https://arxiv.org/abs/2506.15071), use it as an example where the first principle fails, but do not discuss the conjectures.

### 67. The output of a hysteresis model
Folder: [preisach-output-distribution](preisach-output-distribution) · [Write-up](preisach-output-distribution/writeup.md)

- **Question.** Schubert and Radons, *Preisach models of hysteresis driven by Markovian input processes*, Phys. Rev. E 96 (2017) 022117, [arXiv:1706.05182](https://arxiv.org/abs/1706.05182), Section III C. The Preisach model describes hysteresis, for example in magnets, as a large collection of two-state switches. The authors drive it with independent random inputs. From simulations they propose a formula for the long-run distribution of the output, and write that they are not able to prove it.
- **Result.** The formula is correct for every value of its parameter, for all symmetric inputs without atoms, and for any starting state. This is a statement about a standard model, not a prediction about a particular material. Inputs with memory, non-symmetric switches and the speed of convergence are not covered.
- **How it is proved.** By hand. Looking backwards in time turns the output into a random stick-breaking process, whose distribution is known. The full proof works with moments.
- **Lean.** The full theorem is checked, with nothing assumed.
- **Earlier claims.** None found. We searched most, but not all, of Schubert's doctoral thesis on the same subject, which treats the formula as an empirical fit.

### 68. Bodies chasing each other on a figure-eight
Folder: [lemniscate-choreographies](lemniscate-choreographies) · [Write-up](lemniscate-choreographies/writeup.md)

- **Question.** Lopez Vieyra and Turbiner, *Superintegrability of (2n+1)-body choreographies, n = 1, 2, 3, …, ∞, on the algebraic lemniscate by Bernoulli*, Int. J. Mod. Phys. A 36 (2021) 2150116, [arXiv:2103.14642](https://arxiv.org/abs/2103.14642). An odd number N of equal bodies follow each other around a figure-eight curve, equally spaced in time. The authors checked numerically up to N = 21 that this solves Newton's equations for a certain force law, and that a list of quantities stays constant. They conjecture both for every odd N.
- **Result.** Both are true for every odd N ≥ 3, and the strength of the repulsive force is given exactly. Most of it also holds for even N. The force law is a mathematical model, not gravity, and nothing is claimed about stability. The paper also expects 8n − 1 independent constants of the motion for N = 2n + 1 bodies. That is not settled here.
- **How it is proved.** By hand, with Jacobi elliptic functions. The positions turn out to be the sides of a closed polygon inscribed in a circle.
- **Lean.** The full result for odd N is checked, with nothing assumed, and so are the statements for even N. A numerical remark on one constant for even N and a remark on large N are not in Lean.
- **Earlier claims.** None found for general N. The cases of three and five bodies are due to Fujiwara, Fukuda and Ozaki (2003) and to Lopez Vieyra ([arXiv:1808.07158](https://arxiv.org/abs/1808.07158)). We did not read the journal version of the 2021 paper.

### 69. An identity in a quantum field theory
Folder: [principal-chiral-identity](principal-chiral-identity) · [Write-up](principal-chiral-identity/writeup.md)

- **Question.** Mariño and Reis, *Renormalons in integrable field theories*, JHEP 04 (2020) 160, [arXiv:1909.12134](https://arxiv.org/abs/1909.12134), Eq. (2.102). In the principal chiral field, a two-dimensional quantum field theory, the free energy can be computed in two independent ways. They agree only if a certain identity between a finite sum and the digamma function holds. The authors checked it for many values of N but had no proof.
- **Result.** The identity holds for every N ≥ 2. This confirms that two published calculations agree. It does not derive either of them, and it makes no new prediction.
- **How it is proved.** By hand. The double sum unfolds into a single sum, which is a case of Gauss' digamma theorem. The result is modest in depth.
- **Lean.** The identity is checked for every N ≥ 2, with nothing assumed, including the case of Gauss' theorem that it needs. The physics that leads to the two calculations is not in Lean.
- **Earlier claims.** None found. The limit of large N was known from Fateev, Kazakov and Wiegmann ([hep-th/9403099](https://arxiv.org/abs/hep-th/9403099)). We did not read the journal version.

### 70. Conserved quantities of relativistic particles
Folder: [ruijsenaars-trace-formulae](ruijsenaars-trace-formulae) · [Write-up](ruijsenaars-trace-formulae/writeup.md)

- **Question.** Arutyunov, Klabbers and Olivucci, *Quantum trace formulae for the integrals of the hyperbolic Ruijsenaars–Schneider model*, JHEP 05 (2019) 069, [arXiv:1902.06755](https://arxiv.org/abs/1902.06755), Eqs. (3.38) and (3.39). The model describes N relativistic particles on a line and can be solved exactly. Classically, its conserved quantities are the traces of powers of one matrix. In quantum theory the entries of that matrix do not commute, and the authors conjectured what replaces these traces: explicit determinant formulas linking two families of quantum traces to the Macdonald operators. They found the formulas by computing small cases.
- **Result.** The formulas hold for every number of particles and every order, for both families. This confirms conjectured formulas for a model. It is not a new prediction about nature. The spin version of the model and the part of the paper with a spectral parameter are not covered.
- **How it is proved.** By hand. The traces themselves are complicated, but certain alternating sums of them have a simple closed form, because all repeated shifts cancel. Partial fractions and induction then give a version of Newton's identities, and the determinant formulas follow because the Macdonald operators commute. That last fact is a known theorem of Ruijsenaars and Macdonald, not a new result.
- **Lean.** The full result is checked, with nothing assumed. This includes our own Lean proof that the Macdonald operators commute.
- **Earlier claims.** None found. We did not read the journal version. A July 2026 paper by two of the same authors and Hardi, [arXiv:2607.28043](https://arxiv.org/abs/2607.28043), uses the determinant formula again without a proof.

### 72. Eigenvectors of products of random matrices
Folder: [ginibre-product-overlap](ginibre-product-overlap) · [Write-up](ginibre-product-overlap/writeup.md)

- **Question.** Burda, Spisak and Vivo, *Eigenvector statistics of the product of Ginibre matrices*, Phys. Rev. E 95, 022134 (2017), [arXiv:1610.09184](https://arxiv.org/abs/1610.09184), Eq. (59). Multiply m random N × N matrices whose entries are independent complex Gaussian numbers. Such products model transfer through many random layers. The eigenvectors of the product are not perpendicular, and a number called the overlap measures by how much. It also controls how strongly small disturbances can move an eigenvalue. From small cases and simulations, the authors conjectured that the mean overlap is 1 + (m/2)(N − 1).
- **Result.** The formula is true for every m ≥ 1 and every N ≥ 1. This is an exact statement about a standard random matrix model, not a new prediction about a particular physical system.
- **How it is proved.** By hand. The matrices are first brought to triangular form, a known step that the paper also starts from. Following all cyclic shifts of the product at once then turns the average into a determinant in a single operator, which has a closed form.
- **Lean.** Not complete. The formula is checked for all m and N, with the average written in the triangular form. The step from the original matrices to that form is a known theorem (Akemann and Burda, 2012) and is not in Lean.
- **Earlier claims.** None found for the general formula. The case m = 1 is due to Chalker and Mehlig, and the paper itself proves N = 2 and the case N = 3, m = 2. We could not go through the full list of papers that cite it.

### 73. Dimers with two empty boundary sites
Folder: [dimer-boundary-monomers](dimer-boundary-monomers) · [Write-up](dimer-boundary-monomers/writeup.md)

- **Question.** Allegra, *Exact solution of the 2d dimer model: Corner free energy, correlation functions and combinatorics*, Nuclear Physics B (2015), [arXiv:1410.4131](https://arxiv.org/abs/1410.4131), Section 5.2. The dimer model counts the ways to cover a lattice with two-site molecules, like dominoes on a board. For a square with even side 2n, the number of coverings is 2ⁿ g² for a whole number g. If two boundary sites are left empty, tables suggested that the new count is always divisible by g, up to powers of 2. Is that true for every even square and every two boundary sites?
- **Result.** Yes. The count with two empty boundary sites is always divisible by 2ⁿ⁻¹ g. This is an exact counting statement about an idealised lattice model. It explains a pattern seen in tables and makes no new prediction about nature.
- **How it is proved.** By hand. The counts are determinants of a signed matrix (Kasteleyn's theorem, a classical result). Writing g as a resultant of two polynomials shows that 2g times the inverse of that matrix has whole-number entries.
- **Lean.** The full conjecture is checked from the definition of the coverings, with nothing assumed. This includes our own Lean proof of Kasteleyn's theorem for these boards, which is classical and not a new result. The extension to more than two empty sites is not in Lean.
- **Earlier claims.** None found.

### 74. Magnets where each spin feels half its neighbours
Folder: [directed-ising-gibbs](directed-ising-gibbs) · [Write-up](directed-ising-gibbs/writeup.md)

- **Question.** Godrèche and Bray, *Nonequilibrium stationary states and phase transitions in directed Ising models*, J. Stat. Mech. (2009) P12016, [arXiv:0911.4011](https://arxiv.org/abs/0911.4011). The Ising model is a standard model of a magnet. In its directed version, each spin reacts to only half of its nearest neighbours, one from each opposite pair. Can the flip rates still be chosen so that the usual equilibrium (Gibbs) distribution stays unchanged in time? The authors found such rates in one and two dimensions, and conjectured that there are none, of any form, on lattices where each site has at least 8 nearest neighbours.
- **Result.** The conjecture is true, in any dimension. More exactly, nonzero rates exist only when each spin feels at most two neighbours, or three in directions of the form a, b and a + b. So they never exist when the chosen directions span three or more dimensions. This holds on periodic lattices with period at least 5, with the same rates at every site. It is a theorem about a model, not a statement about a measured system. Rates that vary from site to site are not covered. Neither is the honeycomb lattice, which Godrèche settled in 2013 ([arXiv:1302.5279](https://arxiv.org/abs/1302.5279)) for rates that are the same in every cell and unchanged when all spins are reversed.
- **How it is proved.** By hand. Comparing the balance equation before and after flipping a few well-chosen spins removes almost every term. What is left forces the rates to be exponential, and then to be zero.
- **Lean.** The full result is checked, including the classification, with nothing assumed.
- **Earlier claims.** None found. The paper itself treats the cubic lattice and rates of exponential form.

### 80. Low moments of a conserved tensor
Folder: [conserved-tensor-moments](conserved-tensor-moments) · [Write-up](conserved-tensor-moments/writeup.md)

- **Question.** Schwartz, *A conjecture about conserved symmetric tensors*, [arXiv:1206.2594](https://arxiv.org/abs/1206.2594) (2012). Take a symmetric tensor field with r indices that is conserved and vanishes quickly at infinity. Multiply it by fewer than r coordinates and integrate over all space. Is the result always zero? The question comes from the gravitational field of a static source.
- **Result.** Yes, for every r and in every dimension. The paper proved special cases, for large enough dimension. This is a small result with a short proof.
- **How it is proved.** By hand. Integration by parts gives linear equations between the integrals, and an induction shows that they have only the zero solution.
- **Lean.** The full statement is checked for tensor fields on ℝⁿ, with nothing assumed.
- **Earlier claims.** None found. The case of two indices is familiar in physics.

### 81. Fluctuations in ensembles of small heat machines
Folder: [ensemble-fluctuation-bound](ensemble-fluctuation-bound) · [Write-up](ensemble-fluctuation-bound/writeup.md)

- **Question.** Gerry, Kalantar and Segal, *Bounds on fluctuations for ensembles of quantum thermal machines*, J. Phys. A 55 (2022) 104005, [arXiv:2109.03526](https://arxiv.org/abs/2109.03526). For several independent refrigerators or engines working between the same heat baths, is the square of the total efficiency always at most the ratio of the total output noise to the total input noise? Numerical simulations suggested so.
- **Result.** No. The bound already fails for pairs of three-level refrigerators, three-level engines and thermoelectric refrigerators, at every operating point. The violations are small, which is why simulations did not show them. If all machines have the same couplings and differ only in their energy gaps, we found no violation, and that version stays open.
- **How it is proved.** By hand. Two machines can be almost equally efficient while one is noisier per unit of current, and that breaks the bound.
- **Lean.** All three cases are checked. The master equation of the machines, the paper's formula for the thermoelectric noise and the standard link between noise and the leading eigenvalue are taken from physics.
- **Earlier claims.** None found. One author's PhD thesis could not be opened, so it was not checked.

### 82. Time spent against the second law
Folder: [violation-fraction-monotonicity](violation-fraction-monotonicity) · [Write-up](violation-fraction-monotonicity/writeup.md)

- **Question.** García-García and Domínguez, *Symmetry for the duration of entropy-consuming intervals*, Phys. Rev. E 89, 052121 (2014), [arXiv:1403.2421](https://arxiv.org/abs/1403.2421). A small driven system can run against the second law for part of the time. The authors link the share of time υ spent this way to a function Φ(υ), and conjecture that Φ quite generally decreases, so that υ = 1/2 is its only zero.
- **Result.** No. The conjecture fails in the paper's own example, a particle dragged by a trap, if the trap is moved quickly forward and then partly back. Whether it holds for steady dragging is open.
- **How it is proved.** By hand. When the trap moves fast the particle hardly moves, and its starting point decides everything. The time spent against the second law and the total entropy then separate.
- **Lean.** The whole argument is checked in continuous time, for any temperature. The formula for the entropy production rate is taken from the paper.
- **Earlier claims.** None found. Lists of citing papers could not be opened.

### 83. Balanced gain and loss
Folder: [pt-symmetric-spectral-singularities](pt-symmetric-spectral-singularities) · [Write-up](pt-symmetric-spectral-singularities/writeup.md)

- **Question.** Ahmed, Kumar and Ghosh, *Three types of discrete energy eigenvalues in complex PT-symmetric scattering potentials*, Phys. Rev. A 98, 042101 (2018), [arXiv:1806.06578](https://arxiv.org/abs/1806.06578). In a PT-symmetric potential, gain on one side is balanced by loss on the other. A spectral singularity is an energy at which such a system acts as a laser at threshold. The authors conjecture that real bound states and spectral singularities exclude each other, and that there is at most one spectral singularity.
- **Result.** Both are false. An explicit smooth potential has a real bound state and a spectral singularity. A potential made of three point interactions has two spectral singularities. A smooth example with two singularities was not found, so the second conjecture stays open for smooth potentials.
- **How it is proved.** By hand. The smooth potential is built backwards from the two solutions that it should have. For point interactions, everything reduces to the zeros of one explicit function.
- **Lean.** All the counterexamples are checked with nothing assumed. That the smooth potential has no other bound state is numerical only.
- **Earlier claims.** None found. Related constructions by Konotop, Zezyulin and others are described in the write-up. Lists of citing papers could not be searched completely.

### 84. Where a random search should restart
Folder: [optimal-resetting-distribution](optimal-resetting-distribution) · [Write-up](optimal-resetting-distribution/writeup.md)

- **Question.** Evans and Majumdar, *Diffusion with optimal resetting*, J. Phys. A 44 (2011) 435001, [arXiv:1107.4225](https://arxiv.org/abs/1107.4225). A searcher diffuses on a line and is sent back at random times to a restart point. Which distribution of restart points finds the target fastest? The authors' formula can become negative. They expected that the true optimum then avoids some regions, but had no proof.
- **Result.** Their expectation is right: the best distribution then leaves an interval empty. There is exactly one best distribution whenever some distribution has a finite search time. For smooth, symmetric, log-concave targets it is given exactly, and it can have point masses at the two ends of an interval.
- **How it is proved.** By hand. The search time is a convex function of the restart distribution, so one inequality characterises the optimum.
- **Lean.** All of this is checked, starting from the paper's formula for the mean search time.
- **Earlier claims.** **The main part was claimed earlier** by Zixuan He, *Optimal physical resetting distributions for arbitrary target laws*, Zenodo [10.5281/zenodo.24701576](https://doi.org/10.5281/zenodo.24701576) (1 December 2026). Zenodo has since removed the record, but the paper is in the author's [GitHub archive](https://github.com/eli3360593302-hue/published-preprints). It has existence, uniqueness and the optimality condition for arbitrary targets, which is more general, and the exact optimum for a Gaussian target. We found it only after our proof was finished. We did not find there the exact optimum for every log-concave target, the general statement about the empty interval, or a Lean proof. The exact optimum for smooth strictly log-concave targets, including asymmetric ones, was also posted earlier in [blakestone-x/math](https://github.com/blakestone-x/math/tree/main/Probability/Evans-Majumdar-Stochastic-Resetting-Logconcave-Optimal-Location-20261225) (25 December 2026), without Lean; our symmetric case is contained in it.

### 85. The majority-vote model on a ring
Folder: [majority-vote-n-site-exact](majority-vote-n-site-exact) · [Write-up](majority-vote-n-site-exact/writeup.md)

- **Question.** Tilles and Fontanari, *Mean-field analysis of the majority-vote model broken-ergodicity steady state*, J. Stat. Mech. (2012), [arXiv:1203.0162](https://arxiv.org/abs/1203.0162). Agents on a ring hold one of two opinions, and change it when both neighbours disagree with them. Is the approximation that follows strings of n neighbouring agents exact for n ≥ 3, as numerical work suggested?
- **Result.** Yes. In the limit of a long ring it gives the exact probabilities of all strings of n neighbours, in the final state and at every earlier time. The three explicit formulas that the paper conjectured are exact.
- **How it is proved.** By hand. Two neighbours that disagree have never changed their opinion, so such a pair cuts the ring into two independent parts.
- **Lean.** The full result is checked, from the master equation on a finite ring to both limits. The match with the paper's own equations is checked for n = 3, and for larger n the equations follow the paper's pattern.
- **Earlier claims.** None found. De Smedt, Godrèche and Luck solved the evenly balanced start in 2002, and the main idea is a known tool for adsorption models. The list of citing papers could not be opened.

### 86. Random walks on networks
Folder: [distinct-sites-lower-bound](distinct-sites-lower-bound) · [Write-up](distinct-sites-lower-bound/writeup.md)

- **Question.** De Bacco, Majumdar and Sollich, *The average number of distinct sites visited by a random walker on random graphs*, J. Phys. A 48, 205004 (2015), [arXiv:1501.01528](https://arxiv.org/abs/1501.01528). Among large random networks with the same average number of links per node, does a random walker find new nodes most slowly on the regular one?
- **Result.** Yes, if the numbers of links of neighbouring nodes are uncorrelated. In general, no. In networks where half the nodes have 3 links and half have 7, and each node has exactly one link to the other kind, exploration is slower than on the regular network, by about 0.2 percent.
- **How it is proved.** By hand. Without correlations the bound follows from Jensen's inequality. For the counterexample, four explicit fractions bound the speed from above.
- **Lean.** Both parts are checked for the paper's formula for the speed. That this formula describes a real walk on a large network is the paper's result and is not proved in Lean. A simulation of 150 million steps agrees with it.
- **Earlier claims.** None found. Lists of citing papers could not be opened.

### 87. A list of conformal field theories
Folder: [three-character-cft-list](three-character-cft-list) · [Write-up](three-character-cft-list/writeup.md)

- **Question.** Hampapura and Mukhi, *Two-dimensional RCFT's without Kac-Moody symmetry*, JHEP 07 (2016) 138, [arXiv:1605.03314](https://arxiv.org/abs/1605.03314). The authors look for candidate theories with three characters and no Kac-Moody symmetry. Testing one integer up to 2,000,000, they found eleven candidates, and wrote: "We suspect (but cannot rigorously prove) that these are all the solutions."
- **Result.** These are all the solutions. If the integer may be negative, there is exactly one more. This is a modest result about the list of candidates. Whether each candidate is a real theory is a separate question.
- **How it is proved.** By hand down to a finite check. The integer condition limits the denominator of one exponent to divisors of 1680, and leaves about 3,200 cases.
- **Lean.** The full classification is checked, starting from the paper's differential equation and rational exponents.
- **Earlier claims.** None found. Later papers classify such theories much further under stronger assumptions.

### 88. Degree growth of lattice KdV reductions
Folder: [kdv-reductions-degree-growth](kdv-reductions-degree-growth) · [Write-up](kdv-reductions-degree-growth/writeup.md)

- **Question.** Van der Kamp, *Growth of degrees of integrable mappings*, J. Difference Equ. Appl. 18 (2012), [arXiv:1005.2065](https://arxiv.org/abs/1005.2065). Periodic reductions of the lattice KdV equation, a standard integrable model, give rational recurrences. Their degrees should grow only quadratically, which is a sign of integrability. The paper conjectures the exact rate of growth, in two forms, and two statements about common factors.
- **Result.** All four are true for every coprime pair of steps except (3, 1), which the paper itself excludes. The degrees are exact, not only upper bounds.
- **How it is proved.** By hand. All the denominators are shown to be different prime polynomials. The degrees and the common factors then follow by counting.
- **Lean.** All four conjectures are checked with nothing assumed, over any field. The paper words one of them informally, and the write-up says how it was read.
- **Earlier claims.** None found, but Hamad's master's thesis (La Trobe, 2013), *Proving polynomial growth of degrees*, could not be read, and some overlap with it cannot be ruled out. Related results are listed in the write-up.

### 89. A repeating singularity in the DTKQ equation
Folder: [dtkq3-period-8-singularity](dtkq3-period-8-singularity) · [Write-up](dtkq3-period-8-singularity/writeup.md)

- **Question.** Hamad and van der Kamp, *From integrable equations to Laurent recurrences*, J. Difference Equ. Appl. 22 (2016), [arXiv:1412.5712](https://arxiv.org/abs/1412.5712), Conjecture 9. In the third-order DTKQ equation, an integrable recurrence, does the order of the zero or pole along u₂ = 0 repeat with period 8?
- **Result.** Yes, for every nonzero parameter and over any field of characteristic zero. The orders are 0, 1, 0, −1, −1, 2, −1, −1, repeated forever. This is a modest result.
- **How it is proved.** By hand. Eight steps bring the recurrence back to the same shape, and a simple linear map shows that this never breaks down.
- **Lean.** The conjecture is checked for the paper's own polynomials, after correcting a misprint in one of its equations.
- **Earlier claims.** None found, but Hamad's PhD thesis, *Laurentification* (La Trobe, 2017), could not be read, and an overlap cannot be ruled out.

### 111. The affine E8 frieze has a quantity of period 2
Folder: [pallister-e8-period-two](pallister-e8-period-two) · [Write-up](pallister-e8-period-two/writeup.md)

- **Question.** Pallister, *Linear relations and integrability for cluster algebras from affine quivers*, Glasgow Math. J. (2021), [arXiv:1909.10306](https://arxiv.org/abs/1909.10306), Conjecture 4.30. The frieze of the affine E8 diagram is a system of nine linked recurrences, studied as a discrete integrable system. Pallister found combinations of its terms that repeat with periods 5 and 3. Does (a(n+30) + a(n)) / a(n+15) repeat with period 2?
- **Result.** Yes, for every solution whose terms are never zero, and as an identity between rational functions of the nine starting values.
- **How it is proved.** By hand from a chain of short identities that a computer search found. The combination a(n) a(n+17) − a(n+2) a(n+15) is written in terms of the quantities of periods 5 and 3, so it has period 15. That is the conjecture in another form.
- **Lean.** The full conjecture is checked with nothing assumed, starting from the paper's recurrences.
- **Earlier claims.** None found. Pallister's PhD thesis (Kent, 2020) also states it as a conjecture. Result 112 is the companion for E7.

### 112. A formula for the affine E7 frieze
Folder: [pallister-e7-conjecture](pallister-e7-conjecture) · [Write-up](pallister-e7-conjecture/writeup.md)

- **Question.** The same paper by Pallister, [arXiv:1909.10306](https://arxiv.org/abs/1909.10306), Conjecture 4.22. In the frieze of the affine E7 diagram, the quantity a(n) h(n+7) − h(n+3) a(n+4) repeats with period 2. Is it always equal to (a(n+12) + a(n)) / h(n+6)?
- **Result.** Yes, for every solution whose terms are never zero, and as an identity between rational functions of the eight starting values.
- **How it is proved.** By hand, with some of the smaller identities found by computer search. A standard relation between three vectors in the plane reduces the formula to one product identity and the known linear relation between terms four steps apart.
- **Lean.** The full conjecture is checked with nothing assumed, together with the period-2 property.
- **Earlier claims.** None found for the formula. The period-2 property is not new: Pallister's PhD thesis (Kent, 2020) proves it. The formula is still a conjecture there.

### 113. Linear relations in a family of discrete Painlevé type
Folder: [hone-inoue-tz-linear-relations](hone-inoue-tz-linear-relations) · [Write-up](hone-inoue-tz-linear-relations/writeup.md)

- **Question.** Hone and Inoue, *Discrete Painlevé equations from Y-systems*, J. Phys. A 47 (2014), [arXiv:1405.5379](https://arxiv.org/abs/1405.5379), Conjecture 5.2. A family of nonlinear recurrences, one for each N ≥ 3, has coefficients that change periodically. Numerical experiments suggested that every solution also satisfies a linear recurrence of order 4(N−1)(N−2) with constant coefficients. The authors verified N = 4 by computer algebra.
- **Result.** True for every N ≥ 3, in exactly the form conjectured for odd and for even N. The constants depend on the solution but not on n. That they are Laurent polynomials in the starting values is not claimed.
- **How it is proved.** By hand. Neighbouring terms satisfy a three-term relation whose coefficient returns to itself after N−1 steps, up to a known factor. After enough steps the factors cancel, and the Cayley–Hamilton theorem gives the linear recurrence.
- **Lean.** The full conjecture is checked with nothing assumed, for every solution that is never zero and for the general solution as rational functions.
- **Earlier claims.** None found.

### 114. Where a recut polygon collapses
Folder: [polygon-recutting-singularity](polygon-recutting-singularity) · [Write-up](polygon-recutting-singularity/writeup.md)

- **Question.** Affolter, de Tilière and Melotti, *The Schwarzian octahedron recurrence (dSKP equation) II: geometric systems*, Discrete Comput. Geom. (2024), [arXiv:2208.00244](https://arxiv.org/abs/2208.00244), Conjecture 7.8. Polygon recutting is an integrable move that reflects each vertex in the perpendicular bisector of its neighbours. If every second vertex starts at one point, the polygon collapses to a point again after a fixed number of steps, as Glick proved. The conjecture gives an explicit formula for that point when the polygon closes after m steps.
- **Result.** For odd m the formula is true as printed. For even m it fails as printed, already for m = 2, where the point is 3 and the formula gives 6/7. Changing one index set and dropping one sign makes it true for every even m, so this may be a misprint.
- **How it is proved.** By hand. Each step is written with 2 × 2 matrices whose product does not depend on the path taken. This gives linear equations for the final point. Cramer's rule solves them, and expanding the determinants gives the sums in the paper.
- **Lean.** The full result is checked with nothing assumed: the paper's sums for odd m, the corrected sums for even m, and the counterexample. Each formula is stated as a product, and as a quotient when the denominator is not zero.
- **Earlier claims.** None found.

### 125. A scattering amplitude formula for all k and n
Folder: [minimal-kinematics-amplitude-formula](minimal-kinematics-amplitude-formula) · [Write-up](minimal-kinematics-amplitude-formula/writeup.md)

- **Question.** Cachazo and Early, *Minimal kinematics: an all k and n peek into Trop⁺G(k,n)*, SIGMA 17 (2021), 078, [arXiv:2003.07958](https://arxiv.org/abs/2003.07958), equation (2.4). Generalized scattering amplitudes for n particles depend on a second number k, with k = 2 the usual case. They are sums over the solutions of the scattering equations, which are hard to solve. On a special family of inputs, the minimal kinematics, the authors showed that there is exactly one solution. They conjectured a short product formula for the amplitude, which they checked up to n = 10.
- **Result.** The formula is true for all k ≥ 2 and n ≥ k + 2, up to an overall sign that depends on a convention and is worked out in the write-up.
- **How it is proved.** By hand. An identity between Lagrange interpolation polynomials makes the matrix of second derivatives factor into simple pieces, and its determinant becomes a product of triangular ones.
- **Lean.** The formula, the determinant behind it and the uniqueness of the solution are checked with nothing assumed. The amplitude is defined by the scattering equations, as in the paper. That it equals a sum over generalized Feynman diagrams for k ≥ 3 is a separate statement, not proved here.
- **Earlier claims.** We found no earlier proof. That the solution is unique is the authors' own result. The closest work is Giménez Umbert and Sturmfels, [arXiv:2501.10805](https://arxiv.org/abs/2501.10805), who evaluate the amplitude for all k and n on a different family of inputs. Two works that cite the paper were not read.

### 126. Planar poles at the minimal kinematics
Folder: [minimal-kinematics-planar-basis](minimal-kinematics-planar-basis) · [Write-up](minimal-kinematics-planar-basis/writeup.md)

- **Question.** The same paper as result 125, Conjecture 9.1. The amplitudes have poles where certain linear functions of the inputs vanish. Early's planar basis lists the basic ones, one for each set J of k labels. What are their values at the minimal kinematics?
- **Result.** The conjecture is true for all n and all k from 1 to n − 1. Each value is a sum of some of the parameters minus a sum of equally many others, and the two sets can be read off from J.
- **How it is proved.** By hand. Each value is written with counting functions, and the coefficient of each parameter is found by elementary counting.
- **Lean.** The full conjecture is checked with nothing assumed, including the statement on the order of the two sets and the value zero for sets of consecutive labels.
- **Earlier claims.** We found no earlier proof. The first step of the proof is not new: it is essentially Theorem 3.10 of Early and Lam, [arXiv:2604.25212](https://arxiv.org/abs/2604.25212).

### 127. A column sum rule for webs of gluons
Folder: [web-mixing-column-sum-rule](web-mixing-column-sum-rule) · [Write-up](web-mixing-column-sum-rule/writeup.md)

- **Question.** Gardi, Smillie and White, *On the renormalization of multiparton webs*, JHEP 09 (2011) 114, [arXiv:1108.1357](https://arxiv.org/abs/1108.1357), equation (5.1). Webs are groups of Feynman diagrams with soft gluons that differ only in the order in which the gluons attach. A web mixing matrix says how they combine. The authors conjectured that every column of this matrix sums to zero when each row is weighted by the number of ways to shrink its diagram to a point, piece by piece.
- **Result.** True for every web with at least two connected pieces, also when identical gluons are not told apart.
- **How it is proved.** By hand, with a short counting argument. The weights form a common left eigenvector of the matrices from which the mixing matrix is built, and an alternating sum of Stirling numbers then vanishes.
- **Lean.** The full conjecture is checked with nothing assumed, starting from the known combinatorial formula for the mixing matrix. That formula is not derived from quantum field theory here.
- **Earlier claims.** We found no earlier proof. Dukes, Gardi, McAslan, Scott and White, [arXiv:1310.3127](https://arxiv.org/abs/1310.3127), proved it for two families of webs. A special case appears in Appendix D.1 of [arXiv:2612.24704](https://arxiv.org/abs/2612.24704). A few theses and articles could not be read in full.

### 130. Dressians of point configurations are too big
Folder: [chirotopal-dressian-dimension](chirotopal-dressian-dimension) · [Write-up](chirotopal-dressian-dimension/writeup.md)

- **Question.** Cachazo, Early and Zhang, *Color-dressed generalized biadjoint scalar amplitudes: local planarity*, SIGMA 20 (2024), 016, [arXiv:2212.11243](https://arxiv.org/abs/2212.11243), Conjecture 13.6. Particle scattering amplitudes of a generalized kind are organised by fans of cones. For n points in the plane in general position, the signs of all the 3 × 3 determinants define one such fan, the chirotopal Dressian. The conjecture makes three claims: the fan has dimension 2(n − 4) throughout, all its vectors come from actual linear spaces, and each largest cone of the tropical Grassmannian lies in no such fan or in a fixed number of them.
- **Result.** The first two claims are false for every n ≥ 11. For a suitable choice of points the fan contains a cone of dimension at least (n − 1)(n − 2)/6, which is more than 2(n − 4). The third claim stays open, and so do n = 9 and 10.
- **How it is proved.** By hand. Start from points on a cubic curve with many collinear triples and move them slightly, so that no three are collinear. Each of the former collinear triples then gives its own direction in the fan. There are too many of them for the claimed dimension and for all vectors to come from linear spaces.
- **Lean.** Both counterexamples, for every n ≥ 11, are checked with nothing assumed, from the paper's definitions.
- **Earlier claims.** None found. Antolini and Early, [arXiv:2411.07293](https://arxiv.org/abs/2411.07293), proved the second claim for n = 6, 7 and 8 and left the general case open. That the full Dressian has dimension of order n² was already known.

### 131. Quiver A-polynomials are tempered
Folder: [quiver-a-polynomials-tempered](quiver-a-polynomials-tempered) · [Write-up](quiver-a-polynomials-tempered/writeup.md)

- **Question.** Noshchenko, *Combinatorics of Nahm sums, quiver resultants and the K-theoretic condition*, JHEP 03 (2021) 236, [arXiv:2007.15398](https://arxiv.org/abs/2007.15398), Conjecture 4.1. A symmetric matrix of integers (a quiver) gives a plane curve, its quiver A-polynomial. Such curves occur in knot theory and topological strings. The curve is called tempered if the polynomials along the edges of its Newton polygon have only roots of unity as roots, which is a condition for it to be quantizable. Is every quiver A-polynomial tempered?
- **Result.** Yes, for every symmetric integer matrix of any size, when the parameters λᵢ by which the variables are scaled are roots of unity, in particular when all λᵢ = 1. For arbitrary λᵢ it already fails for one vertex.
- **How it is proved.** By hand, with a known mechanism. For a symmetric matrix certain symbols attached to the solutions cancel in pairs, and this controls what happens at the ends of the curve.
- **Lean.** The full conjecture is checked with nothing assumed, including that the quiver resultant exists and is unique up to sign.
- **Earlier claims.** We found no earlier proof. Noshchenko proved the case of two vertices and the case of a multiple of the identity matrix. The cancellation is due to Nahm and is used for related varieties by Dimofte, Gabella and Goncharov, by Schrader, Shen and Zaslow, and by others named in the write-up.

### 132. How long a black hole horizon takes to form
Folder: [horizon-formation-time-closed-collapse](horizon-formation-time-closed-collapse) · [Write-up](horizon-formation-time-closed-collapse/writeup.md)

- **Question.** Khodabakhshi, Lü and Shojai, *Gravitational collapse: generalizing Oppenheimer–Snyder and a conjecture on horizon formation time*, Phys. Rev. D 112, 124057 (2025), [arXiv:2506.03702](https://arxiv.org/abs/2506.03702), equation (90). A uniform star collapses to a black hole. Take the time, measured on the surface of the star, from the birth of the horizon at the centre until the surface crosses it. Among all black holes of the same mass, is this time longest for the Schwarzschild black hole? This entry is about a star with a closed interior, released from rest.
- **Result.** No, and no other constant works either. For a given mass the time can be as long as one likes, even when all the usual energy conditions hold. If black holes with the same starting radius are compared, Schwarzschild does have the longest time.
- **How it is proved.** By hand, with an explicit family of black holes for which the time can be written down. The corrected statement follows by comparing two averages.
- **Lean.** The counterexamples, with their energy conditions, and the corrected statement are checked with nothing assumed. The formulas for the time are taken from the paper and not derived from Einstein's equations in Lean.
- **Earlier claims.** None found for the closed case. The flat case of the conjecture is true and was proved by Li, Khodabakhshi and Lü, [arXiv:2512.24421](https://arxiv.org/abs/2512.24421).

### 133. Hair outside a black hole's light ring
Folder: [hairy-black-hole-mass-photonsphere](hairy-black-hole-mass-photonsphere) · [Write-up](hairy-black-hole-mass-photonsphere/writeup.md)

- **Question.** Hod, *Hairy black holes and null circular geodesics*, Phys. Rev. D 84, 124030 (2011), [arXiv:1112.3286](https://arxiv.org/abs/1112.3286), equation (31). Matter that stays outside a black hole is called its hair. Does at least half of the mass of the hair always lie beyond the circular orbit of light?
- **Result.** Not under the paper's general assumptions. There are black holes that meet all of them and have as small a share of the hair's mass beyond the light orbit as one likes. The matter is given by its density and pressures, not by a named field theory, so the bound may still hold in particular theories.
- **How it is proved.** By hand. A thin shell of mass D just inside the light orbit creates a pressure of order D² only, so matter with a mass of order D² is enough outside it.
- **Lean.** The whole statement is checked with nothing assumed, from the paper's equations and conditions. The field equations are taken in the form printed in the paper.
- **Earlier claims.** The idea that the conjecture is false is not ours. The public idea list [andrew-scorchsoft/physics, entry T06-27](https://github.com/andrew-scorchsoft/physics/blob/main/explorations/thousand-directions/territories/T06.md#t06-27) already names it as a claim to test, without a proof and with matter that breaks one of the paper's conditions. Peng, [arXiv:1808.07988](https://arxiv.org/abs/1808.07988), found numerical violations in a model outside the paper's assumptions. We found no earlier proof.

### 140. Light can circle closer to a black hole than expected
Folder: [photonsphere-lower-bound-dominant-energy](photonsphere-lower-bound-dominant-energy) · [Write-up](photonsphere-lower-bound-dominant-energy/writeup.md)

- **Question.** Around a round black hole without charge or matter, light can circle at 3/2 times the radius of the horizon. Lü and Lyu, [arXiv:1911.02019](https://arxiv.org/abs/1911.02019), proposed that with matter present it can never circle closer than that. Hod, [arXiv:2012.03962](https://arxiv.org/abs/2012.03962), proved this under the dominant energy condition and a condition on the trace of the matter, with one extra assumption: a certain pressure function decreases steadily outwards. Is that assumption needed?
- **Result.** Yes. There is an explicit black hole that meets the two energy conditions everywhere outside the horizon, and its only circular orbit of light lies at about 1.33 times the horizon radius. The matter is given by its density and pressures, not by a named field theory.
- **How it is proved.** By hand, with an explicit formula for the metric. The matter is almost constant near the horizon and thins out like a charge further away.
- **Lean.** The counterexample is checked with nothing assumed, from the paper's equations and conditions, including that there is exactly one light orbit. The remark that the orbit can lie even closer is numerical and is not in Lean.
- **Earlier claims.** None found. Yang and Lü, [arXiv:2001.00027](https://arxiv.org/abs/2001.00027), had an example under the weak energy condition, which breaks the conditions used here. For matter with zero trace, Hod, [arXiv:2311.17462](https://arxiv.org/abs/2311.17462), proved a weaker bound of 6/5.
- **See also.** [Result 141](#141-how-close-light-can-circle-a-black-hole) shows that the bound does hold under a different energy condition.

### 141. How close light can circle a black hole
Folder: [photonsphere-lower-bound-strong-energy](photonsphere-lower-bound-strong-energy) · [Write-up](photonsphere-lower-bound-strong-energy/writeup.md)

- **Question.** The same bound of 3/2 as in [result 140](#140-light-can-circle-closer-to-a-black-hole-than-expected), now under the null, weak and strong energy conditions. Yang and Lü, [arXiv:2001.00027](https://arxiv.org/abs/2001.00027), conjectured it and proved it for round black holes under an extra condition on the pressure, their (2.15). Is that condition needed?
- **Result.** No. This removes the extra condition for round (spherically symmetric) black holes. Every circular orbit of light lies at 3/2 times the horizon radius or further out, and the black hole without matter shows that 3/2 is the exact limit. Only the null energy condition in the radial direction and the strong energy condition are used. The same proof gives the corresponding bound in every dimension from 4 on. Yang and Lü's conjecture for black holes that are not round stays open.
- **How it is proved.** By hand, from known ingredients. Under the strong energy condition a quantity called the Komar mass can only grow outwards. Together with the null energy condition this controls how fast the gravitational potential changes, and one integration gives the bound.
- **Lean.** The bound is checked with nothing assumed in dimension 4 and in every higher dimension. That it is sharp is checked in Lean in dimension 4, and by computer algebra in dimensions 4 to 7.
- **Earlier claims.** None found. Earlier proofs need an extra condition on the pressure, and Hod, [arXiv:2603.03421](https://arxiv.org/abs/2603.03421), still lists such a condition in March 2026. For matter with zero trace and nonnegative density the bound improves Hod's 6/5 ([arXiv:2311.17462](https://arxiv.org/abs/2311.17462)) to 3/2.

### 161. A 2007 energy bound for relativistic bosons fails
Folder: [hall-lucha-boson-lower-bound-fails](hall-lucha-boson-lower-bound-fails) · [Write-up](hall-lucha-boson-lower-bound-fails/writeup.md)

- **Question.** R. L. Hall and W. Lucha, *Binding energy of semirelativistic N-boson systems*, J. Phys. A 40 (2007) 6183, [arXiv:0704.3580](https://arxiv.org/abs/0704.3580), conjectured a lower bound E ≥ E\_c^L for the ground-state energy of N identical bosons with kinetic energy √(p² + m²) and an attractive pair potential V, by reduction to a scaled one-body problem (their eq. 2.11). They proved it for N = 3, and for N = 4 with m = 0; a companion preprint, [arXiv:0706.0710](https://arxiv.org/abs/0706.0710), claims a proof for m = 0 and every N.
- **Result.** The bound fails for every N ≥ 3 and every m ≥ 0. (A) The state inequality ⟨H⟩ ≥ ⟨H\_c⟩ on which all the proofs rest fails for every potential, so the proofs for N = 3, for N = 4 and for m = 0 do not hold. (B) The energy bound itself fails for an explicit smooth, increasing, confining potential. Caveat: that potential grows like exp(r²/4) and is not physical; for the linear and Coulomb-plus-linear potentials in the papers the bound is now unproved rather than disproved. The cases the authors cite as known by other arguments (harmonic oscillator, large-mass limit, static gravity) are not affected.
- **How it is proved.** (A) Momenta with two opposite particles and the rest at rest make the difference δ negative. (B) The potential is chosen so that a Gaussian is an exact zero-energy state of the model operator and E\_c^L = 0, while a small symmetric bump lowers the true N-body energy below 0.
- **Lean.** Not complete. Part A is complete. Part B is in Lean with the kinetic energy defined by subordination with the explicit heat kernel; two standard steps are by hand: that this form equals the Fourier definition of √(p² + m²), and reading E and E\_c^L as infima of these forms.
- **Earlier claims.** None found. Later papers use the 2007 bound as a valid lower bound: C. Semay, [arXiv:1307.5158](https://arxiv.org/abs/1307.5158), and Buisseret, Matagne and Semay, [arXiv:1006.4729](https://arxiv.org/abs/1006.4729). Hall and Lucha's 2009 follow-up ([arXiv:0908.2815](https://arxiv.org/abs/0908.2815)) uses a different reduction.

### 162. Zero-energy states of a supersymmetric spin-1/2 fermion chain
Folder: [santachiara-schoutens-ground-states](santachiara-schoutens-ground-states) · [Write-up](santachiara-schoutens-ground-states/writeup.md)

- **Question.** R. Santachiara and K. Schoutens, *Supersymmetric model of spin-1/2 fermions on a chain*, J. Phys. A 38 (2005), [arXiv:cond-mat/0503354](https://arxiv.org/abs/cond-mat/0503354), Section 2.4: "there is an obvious conjecture that supersymmetric ground states exist for general even L", from explicit results up to L = 14.
- **Result.** True. For every even L ≥ 4 the model has a zero-energy state with two empty sites, in the sector (L/2 − 1, L/2 − 1), and for every even L ≥ 6 one with four empty sites, in the sector (L/2 − 2, L/2 − 2), which is the family of sectors the paper reports.
- **How it is proved.** Zero-energy states are the cohomology of the supercharge. After a diagonal change of basis the paper's supercharge becomes a plain merge operator. For each sector an explicit closed vector is paired with a functional that vanishes on every image, and the pairing is nonzero. Reading the paper's sign formulas with the standard Jordan–Wigner sign does not give a nilpotent operator; the write-up lists the sign repairs used, and every nilpotent sign choice found is equivalent to the plain one.
- **Lean.** Not complete. The nonzero cohomology classes are in Lean for every even L, both for the plain operator and for the paper's amplitudes with the repaired signs, with the change of basis proved. The step from cohomology to zero-energy states uses the paper's algebra and inner product and is by hand.
- **Earlier claims.** None found.

### 163. Amplitude regions and non-crossing chord diagrams for every p
Folder: [phi-p-amplitude-regions-noncrossing-chords](phi-p-amplitude-regions-noncrossing-chords) · [Write-up](phi-p-amplitude-regions-noncrossing-chords/writeup.md)

- **Question.** F. Cachazo and N. Giménez Umbert, [arXiv:2205.02722](https://arxiv.org/abs/2205.02722) (2022), Conjecture 7.3: the regions of the φ^p global Schwinger formula, the zero set of a piecewise linear function H, correspond to non-crossing (p−2)-chord diagrams, with an explicit description of each region. N. Giménez Umbert and K. Yeats, [arXiv:2403.17051](https://arxiv.org/abs/2403.17051), proved the case p = 4 and conjectured a closed form for H for general p.
- **Result.** The region part of Conjecture 7.3 holds for every p: H vanishes exactly on the regions, the regions are disjoint and nonempty, and they are in bijection with the diagrams. The Giménez Umbert–Yeats closed form holds for every p ≥ 5. Not proved: the last clause, that the region contributions add up to all φ^p trees.
- **How it is proved.** Each term of H is nonnegative and vanishes unless an interval is isolated, so H = 0 exactly when every isolated interval has length divisible by p − 2. Grouping the points of equal value in each component into blocks of p − 2 then gives the unique diagram.
- **Lean.** Complete for the region part and the closed form, with the papers' definitions.
- **Earlier claims.** None found for general p. The case p = 4 is Giménez Umbert and Yeats's, by a different route.

### 169. Tadpole contact terms of the inverse KLT integrand
Folder: [inverse-klt-tadpole-contact-terms](inverse-klt-tadpole-contact-terms) · [Write-up](inverse-klt-tadpole-contact-terms/writeup.md)

- **Question.** C. Bartsch, K. Kampf, J. Novotný and J. Trnka, [arXiv:2602.15102](https://arxiv.org/abs/2602.15102) (JHEP 2026), define the loop-level contact terms κ\_(L,n) of the inverse KLT integrand by a quadratic recursion, eq. (4.53). From data up to 22 loops they conjecture that the tadpole terms are κ\_(2l,1) = ½ · 3^l/(4l − 1) · C\_(2l), with C the Catalan numbers, together with a closed form for their generating function (eq. (4.57)). They write that this relation could not be found in closed form.
- **Result.** Conjecture (4.57) holds for every l ≥ 1, closed form included. Conjecture (4.58) also holds, by hand only: for each L ≥ 1 the contact terms have the paper's form with a monic integer polynomial P\_L of degree exactly L, given by an explicit formula.
- **How it is proved.** Tutte's quadratic method. The recursion turns into a quadratic equation for a generating function in two variables. A resultant shows that the tadpole series is the unique root of an explicit polynomial, and the conjectured closed form is checked to be that root.
- **Lean.** Complete for (4.57) and its closed form, with the contact terms defined by the paper's recursion itself. The proof of (4.58) (Lagrange inversion and a 2-adic count) is by hand, not in Lean.
- **Earlier claims.** None found, including in the seven papers that cite it.

### 173. The stringy recursion for the inverse KLT kernel holds for all n
Folder: [stringy-associahedral-grid-recursion](stringy-associahedral-grid-recursion) · [Write-up](stringy-associahedral-grid-recursion/writeup.md)

- **Question.** Bartsch, Kampf, Podivín and Stalknecht, *Positive Geometry for Stringy Scalar Amplitudes*, Phys. Rev. Lett. 136, 011601 (2026), [arXiv:2508.20161](https://arxiv.org/abs/2508.20161), End Matter, eq. (37): a recursion for the diagonal entries of the inverse string KLT kernel derived from the associahedral grid. The authors call it "a small miracle" that the spurious poles conspire to give all contact terms, and verified it up to n = 10.
- **Result.** The recursion holds for every n ≥ 4, as an identity of meromorphic functions of the planar variables.
- **How it is proved.** In the variables u = cot(πα′X) the diagram sum is affine in each chord variable, with derivative a product of two smaller sums. A cotangent partial-fraction identity (Lagrange interpolation), evaluated at u = ±i, where the diagram sum factorizes, gives the recursion.
- **Lean.** Not complete. `Stringy.main_mz` and `Stringy.main_X` prove the recursion for Mizera's diagram formula (arXiv 1610.04230), in the u variables and in the paper's X variables with its shift. That this formula equals the inverse KLT kernel is Mizera's theorem (arXiv 1706.08527, Lemma 1), cited, not proved.
- **Earlier claims.** None found. arXiv 2602.15102 (Bartsch, Kampf, Novotný, Trnka) proves a different, cubic recursion, which is credited and re-proved here from the diagram sum.

### 174. The open entries in a review's fidelity tables all hold
Folder: [fidelity-review-open-entries](fidelity-review-open-entries) · [Write-up](fidelity-review-open-entries/writeup.md)

- **Question.** Y.-C. Liang, Y.-H. Yeh, P. E. M. F. Mendonça, R. Y. Teh, M. D. Reid and P. D. Drummond, "Quantum fidelity measures for mixed states", Rep. Prog. Phys. 82, 076001 (2019), [arXiv:1810.08034](https://arxiv.org/abs/1810.08034), mark several properties of candidate fidelities with "?" in Tables 3, 5 and 6 (no counterexample found) and say they are inclined to conjecture that these hold.
- **Result.** All of them hold. F\_C is jointly and separately concave; F\_N and F\_C do not decrease under a projective measurement (any pinching); F\_A is concave in each argument; arccos√F\_C and √(1−√F\_C) are metrics; arccos√F\_A is a metric. The remaining entry, √(1−F\_AM) as a metric, follows from Hästö's 2002 theorem and is credited to him.
- **How it is proved.** F\_C is a positive affine function of F\_N, and F\_C = cos²(φ/2), where φ is the angle between two unit vectors built from the states. A pinching is an orthogonal projection on matrices, which gives the monotonicity by Cauchy–Schwarz. Concavity of F\_A uses operator concavity of the square root and homogeneity.
- **Lean.** Complete for the F\_N, F\_C and F\_A entries, on density matrices, with the paper's definitions.
- **Earlier claims.** None found. Miszczak, Puchała, Horodecki, Uhlmann and Życzkowski (2009) used the same kind of embedding to show that arccos F\_N is a metric; Ma, Zhang and Chen (2008) checked A-fidelity metrics numerically. The joint concavity of F\_C follows directly from that of F\_N.

### 188. Extremal theories for three-dimensional gravity: no Monster symmetry for 2 ≤ k ≤ 8 and no Baby Monster symmetry at c = 72
Folder: [witten-extremal-theories-monster-symmetry](witten-extremal-theories-monster-symmetry) · [Write-up](witten-extremal-theories-monster-symmetry/writeup.md)

- **Question.** E. Witten ([arXiv 0706.3359](https://arxiv.org/abs/0706.3359), section 3) proposed extremal theories with c = 24k as duals of pure three-dimensional gravity and wrote: "This makes it tempting to speculate that the CFT's dual to three-dimensional gravity have M symmetry for all k." For supergravity he found "hints that supergravity may have monster symmetry at k\*=4 and baby monster symmetry at k\*=6". D. Gaiotto ([arXiv 0801.0988](https://arxiv.org/abs/0801.0988)) excluded the Monster at k = 2 and k\* = 4, and wrote: "Our strategy does not allow a clear cut conclusion about higher k ECFTs."
- **Result.** Theorem A: for 2 ≤ k ≤ 8, no simple, rational, C₂-cofinite, holomorphic vertex operator algebra of CFT type with c = 24k whose weights up to k are Virasoro descendants of the vacuum has the Monster in its automorphism group. No physical assumption is used. Theorem B: the extremal N=1 theory at c = 72 (Witten's k\* = 6) admits no faithful action of the Baby Monster, its double cover or the Monster, under stated hypotheses. So both of Witten's suggestions about sporadic symmetry fail in these ranges. k ≥ 9 is open, as is the existence of the theories.
- **How it is proved.** The trace of a 2A involution is a modular function for Γ₀(2) up to a character (Dong–Li–Mason); the anomalous character fails an integrality test. The orbifold theory of van Ekeren, Möller and Scheithauer turns the lowest twisted state into a field of a vertex operator algebra, and crossing symmetry of its four-point function against the Virasoro vacuum block excludes low twisted weights. Then the trace on the weight k + 1 space is too small for any Monster representation of that dimension. For Theorem B, the same expansion with supersymmetry limits the trace of any involution to 23 values, and no decomposition into Baby Monster representations fits both classes of involutions.
- **Lean.** Not complete: everything in Theorem A except the published theorems it cites; for Theorem B, only the finite last step. For Theorem A the results taken from the literature (modularity of twisted traces, the orbifold theory, the projective action of 2.B, the character table, crossing symmetry) enter as stated hypotheses, and the file does not define vertex operator algebras. The numerical hypotheses are shown to be consistent by a Lean instance at k = 1 (the Moonshine module with an involution of class 2B); consistency of the full list is not shown. For Theorem B the trace formula and the character values are inputs, checked by scripts in exact arithmetic and with the GAP character table library.
- **Earlier claims.** None found for k ≥ 3 or for the Baby Monster: papers citing Witten's paper that mention the Monster, and all papers citing Gaiotto, Gaberdiel ([arXiv 0707.4073](https://arxiv.org/abs/0707.4073)) and van Ekeren–Möller–Scheithauer ([arXiv 1507.08142](https://arxiv.org/abs/1507.08142)), were searched in full text. G. Höhn ([arXiv 0801.1822](https://arxiv.org/abs/0801.1822)) excluded the Monster at c = 48 by an orbifold argument, and Tuite–Van ([arXiv 1401.5229](https://arxiv.org/abs/1401.5229)) give a condition at c = 48. Maloney–Witten and Duncan–Frenkel describe the k = 2 results as if general; the published arguments cover k = 2 only. Public notes of the-omega-institute (trureturing-requests issues 1236, 1238 and 1240, December 2026) use the same method at c = 48 and 72 without a Monster conclusion.

### 282. Warmuth and Kuzmin: the conditional of a density matrix does not determine the joint, even for entangled states
Folder: [density-matrix-conditional-not-invertible](density-matrix-conditional-not-invertible) · [Write-up](density-matrix-conditional-not-invertible/writeup.md)

- **Question.** M. K. Warmuth and D. Kuzmin, *Bayesian generalized probability calculus for density matrices*, Machine Learning 78 (2010) 63–101 ([arXiv 0901.1273](https://arxiv.org/abs/0901.1273)), use the conditional C(ρ) = exp(log ρ − I ⊗ log ρ\_B) of Cerf and Adami. They conjecture that "in the non-decoupled case, the mapping between D(A,B) and D(A|B) is invertible", with an EM-like algorithm recovering D(B). The short version ([arXiv 1408.3100](https://arxiv.org/abs/1408.3100)) conjectures the same for non-separable joints.
- **Result.** False under both readings. There are two different full-rank entangled states on C² ⊗ C³, neither commuting with I ⊗ ρ\_B, with the same conditional; so no procedure that sees only the conditional can recover ρ\_B. Further result, by hand: another state has the same conditional exactly when B splits as ⊕ b\_j^L ⊗ b\_j^R with ρ = ⊕ q\_j ρ\_j ⊗ τ\_j non-trivially. So the entangled version is true for n\_B = 2 and fails for n\_B = 3, while the separable "non-decoupled" version already fails for two qubits. The paper's lemma "tr C = n\_B only for decoupled joints" also fails.
- **How it is proved.** For ρ\_t = t J ⊗ |0⟩⟨0| ⊕ (1 − t) K, with the second block on A ⊗ span{b1, b2}, the log q and log t terms cancel in log ρ − I ⊗ log ρ\_B, so the conditional does not depend on t. The characterisation uses concavity of conditional entropy (Lieb–Ruskai) and the equality case of strong subadditivity (Hayden–Jozsa–Petz–Winter).
- **Lean.** `WK.main` proves the refutation for explicit matrices: positive definite states, entangled (Peres criterion proved in the file), not commuting with I ⊗ ρ\_B, different, with equal conditionals defined through the matrix exponential and logarithm. By hand: the short step that non-commuting states are non-decoupled in the paper's sense (a product eigenbasis would make ρ commute with I ⊗ ρ\_B). For the characterisation, Lean has only its easy direction in the two basic cases (`WKG.cond_split_indep`, `WKG.cond_product_indep`).
- **Earlier claims.** None found. A 2025 paper on density-operator EM (arXiv 2507.22786) calls the EM-like algorithm conjectured and unsupported, without settling it.
