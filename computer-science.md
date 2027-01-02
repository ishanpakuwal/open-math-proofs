# Computer science results

Part of [Open math proofs](README.md). The table of these results is in the [README](README.md#computer-science).

**AI-assisted proofs (Claude).** Treat each result as a claim to be checked.

### 90. Entropy of one-letter languages
Folder: [unary-language-topological-entropy](unary-language-topological-entropy) · [Write-up](unary-language-topological-entropy/writeup.md)

- **Question.** Starke, *Exploring the topological entropy of formal languages*, Theoret. Comput. Sci. 849 (2021), [arXiv:1801.07321](https://arxiv.org/abs/1801.07321), Conjecture 3.11. The topological entropy of a formal language measures how fast its complexity grows. Over an alphabet with one letter it lies between 0 and 1. Does every value in between occur?
- **Result.** Yes. For every number h from 0 to 1 there is a language over one letter with entropy exactly h.
- **How it is proved.** By hand. Such a language is an infinite string of zeros and ones. Free letters are placed at a set of positions with density h, and all other letters are 0.
- **Lean.** The full conjecture is checked with nothing assumed.
- **Earlier claims.** None found. Specialists in symbolic dynamics may not find the statement surprising. The journal version of the paper was not read.

### 91. A second cycle through given vertices
Folder: [second-cycle-through-vertex-set](second-cycle-through-vertex-set) · [Write-up](second-cycle-through-vertex-set/writeup.md)

- **Question.** Abu-Affash, Carmi and Parush Tzur, *Dual power assignment via second Hamiltonian cycle*, J. Comput. System Sci. 93 (2018), [arXiv:1402.5783](https://arxiv.org/abs/1402.5783), Conjectures 2.1 and 2.2. A graph has a cycle through exactly the vertices of a set Γ, and stays connected when the edges of the cycle are removed. Is there always a second cycle through all of Γ?
- **Result.** Yes. Both conjectures are true. With the paper's Theorem 4.2, a simple known algorithm for the smallest strongly connected spanning subgraph of a symmetric directed graph is then within a factor 3/2 of the best possible. The factor itself was already known, from a more complicated algorithm.
- **How it is proved.** By hand. A suitable subgraph is chosen, and a parity theorem of Cameron and Thomassen (2020) says that the number of such cycles in it is even. There is one, so there are at least two.
- **Lean.** Both conjectures are checked with nothing assumed, including a proof of the parity theorem. The consequence for the algorithm is not in Lean.
- **Earlier claims.** None found. The journal version of the paper was not available to read.

### 92. Codes for magnetic recording
Folder: [grain-correcting-codes-fractional-covering](grain-correcting-codes-fractional-covering) · [Write-up](grain-correcting-codes-fractional-covering/writeup.md)

- **Question.** Kashyap and Zémor, *Upper bounds on the size of grain-correcting codes*, IEEE Trans. Inform. Theory 60 (2014), [arXiv:1302.6154](https://arxiv.org/abs/1302.6154), Conjecture 3.1. Grains on a magnetic track can overwrite a bit with the bit before it. For t such errors, the authors conjecture an inequality that bounds how many codewords a correcting code can have. They proved it for t = 1, 2 and 3.
- **Result.** The inequality holds for every t and every length, and so does the bound on the size of codes. A stronger conjecture in the same paper, 4.1, is not addressed.
- **How it is proved.** By hand. An explicit one-to-one map proves an average version of the inequality, which the authors had suggested. The Cauchy–Schwarz inequality does the rest.
- **Lean.** The conjecture and the bound on codes are checked with nothing assumed.
- **Earlier claims.** None found. The journal version still lists the conjecture as open. One later paper, by Sharov and Roth, was read only in its abstract.

### 93. Subtraction games with a score
Folder: [cumulative-subtraction-duality](cumulative-subtraction-duality) · [Write-up](cumulative-subtraction-duality/writeup.md)

- **Question.** Cohensius, Larsson, Meir and Wahlstedt, *Cumulative subtraction games*, Electron. J. Combin. 26(4) (2019), P4.52, [arXiv:1805.09368](https://arxiv.org/abs/1805.09368), Conjecture 16. Two players take turns removing between a and m pebbles from a heap, and each scores the number they remove. For a fixed m, the point from which taking m is always best depends on a. The authors saw an unexplained duality in the values that occur: the gaps between them equal their multiplicities in reverse order.
- **Result.** The duality is true for every m, and so is the conjectured number of different values, ⌊√(4m − 7)⌋. The best play is also given exactly for every heap.
- **How it is proved.** By hand. An explicit formula for best play turns the question into a known pattern in the values of ⌊N/d⌋.
- **Lean.** The full conjecture is checked with nothing assumed. The paper's formula for the duality has a slip in its indices. We prove the version that matches the paper's own example.
- **Earlier claims.** None found. The journal PDF could not be opened.

### 94. Shortest unique substrings
Folder: [shortest-unique-substrings-counterexample](shortest-unique-substrings-counterexample) · [Write-up](shortest-unique-substrings-counterexample/writeup.md)

- **Question.** Mieno, Inenaga, Bannai and Takeda, *Tight bounds on the maximum number of shortest unique substrings*, CPM 2017, [arXiv:1609.07220](https://arxiv.org/abs/1609.07220). For each position in a string, take the shortest substrings that contain it and occur only once. For strings of length n over an alphabet of σ letters, is the largest possible number of such substrings n + σ − 2?
- **Result.** No. The string `abbbc` has 7, one more than the conjecture allows. For every σ ≥ 3 the conjecture fails at every length n ≥ 2σ + 5. For two letters it fails for `aabaaaabb`, and computer searches found failures at every length from 12 to 26. The true maximum is open.
- **How it is proved.** By hand for the general family, starting from small examples found by computer.
- **Lean.** The family for σ ≥ 3 and the two small examples are checked with nothing assumed. The other statements about two letters are by computer only.
- **Earlier claims.** None found. One survey (Abedin, Külekci and Thankachan, 2020) was read only in part.

### 95. Sets that correct erasures
Folder: [erasure-correcting-sets-lower-bound](erasure-correcting-sets-lower-bound) · [Write-up](erasure-correcting-sets-lower-bound/writeup.md)

- **Question.** Hollmann and Tolhuizen, *On parity check collections for iterative erasure decoding that correct all correctable erasure patterns of a given size*, IEEE Trans. Inform. Theory 53 (2007), [arXiv:cs/0507068](https://arxiv.org/abs/cs/0507068), Conjecture 5.5. For codes with r check equations, how many combinations of these equations does a simple decoder need to repair every repairable loss of r − 1 symbols? The authors conjecture 2^(r−1) − 1.
- **Result.** Partial. At least 3·2^(r−3) are needed for every r ≥ 3. The best bound we found in the literature was 2^(r−2) + 1, so the bound rises from about half to about three quarters of the conjectured value. A computer search confirms the conjecture for r up to 6. It stays open for r ≥ 7.
- **How it is proved.** The bound is proved by hand, by a counting argument with hyperplanes. The small cases use a SAT solver.
- **Lean.** The lower bound is checked with nothing assumed. The cases r ≤ 6 are not in Lean.
- **Earlier claims.** None found. The IEEE version of the paper with the previous bound (Ahlswede and Aydinian) could not be read.

### 96. Stopping redundancy of MDS codes (Schwartz–Vardy)
Folder: [mds-stopping-redundancy](mds-stopping-redundancy) · [Write-up](mds-stopping-redundancy/writeup.md)

- **Question.** Schwartz and Vardy, *On the stopping distance and the stopping redundancy of codes*, IEEE Trans. Inform. Theory 52 (2006), [arXiv:cs/0503058](https://arxiv.org/abs/cs/0503058). Simple iterative decoders work better when a code is described by more parity checks than necessary. The stopping redundancy is the least number of checks for which such a decoder repairs every pattern of fewer than d lost symbols, where d is the minimum distance. For MDS codes, a family that includes the Reed–Solomon codes, does it depend only on the length and the dimension, and not on the particular code or field?
- **Result.** Yes, for every linear MDS code over every finite field. Han, Siegel and Roth had proved this for d ≤ 5, and in an asymptotic sense when d or the dimension is small compared with the square root of the length.
- **How it is proved.** By hand. Only the positions of the nonzero entries of the checks matter. Unless the field is as small as it can be, every set of positions that is large enough occurs in a check, so the question is purely about sets. The remaining small fields are treated separately.
- **Lean.** The full conjecture is checked with nothing assumed.
- **Earlier claims.** **Claimed earlier** by Yang-Guang Yang, in a hand proof posted on [GitHub](https://github.com/yangyangguang1991-tech/information-and-coding-01) (entry IC-01-C01, repository created 18 December 2026). Our proof was found separately and adds a full Lean proof. Yang's proof is of the Han–Siegel conjecture ([result 97](#97-stopping-redundancy-and-single-exclusion-numbers-hansiegel)), which implies this one.

### 97. Stopping redundancy and single-exclusion numbers (Han–Siegel)
Folder: [han-siegel-stopping-redundancy-conjecture](han-siegel-stopping-redundancy-conjecture) · [Write-up](han-siegel-stopping-redundancy-conjecture/writeup.md)

- **Question.** Han and Siegel, *On the stopping redundancy of MDS codes*, Proc. IEEE ISIT 2006, Conjecture 3, repeated in Han, Siegel and Roth, IEEE Trans. Inform. Theory 55 (2009), [arXiv:0712.2857](https://arxiv.org/abs/0712.2857). Is the stopping redundancy of an MDS code of length n and minimum distance d equal to the single-exclusion number S(n, d − 2), a number defined only by families of sets?
- **Result.** Yes, for every linear MDS code with 2 ≤ d ≤ n. This implies the Schwartz–Vardy conjecture of [result 96](#96-stopping-redundancy-of-mds-codes-schwartzvardy). The value of S(n, d − 2) itself is a separate problem, and result 98 treats one range of it.
- **How it is proved.** By hand. Result 96 turns the question into one about families of sets of different sizes. A short exchange argument then shows that larger sets never help.
- **Lean.** The full conjecture is checked with nothing assumed, including everything that it uses from result 96.
- **Earlier claims.** **Claimed earlier** by Yang-Guang Yang, in a hand proof posted on [GitHub](https://github.com/yangyangguang1991-tech/information-and-coding-01) (entry IC-01-C01, repository created 18 December 2026). Our proof was found separately and adds a full Lean proof.

### 98. Growth of the single-exclusion number
Folder: [single-exclusion-number-fixed-k-asymptotics](single-exclusion-number-fixed-k-asymptotics) · [Write-up](single-exclusion-number-fixed-k-asymptotics/writeup.md)

- **Question.** Han, Siegel and Roth, *Single-exclusion number and the stopping redundancy of MDS codes*, IEEE Trans. Inform. Theory 55 (2009), [arXiv:0712.2857](https://arxiv.org/abs/0712.2857), Section V. For a fixed dimension k, how does S(n, n − k − 1) grow with n? Is it asymptotic to C(n, k)/k, where C(n, k) is the binomial coefficient?
- **Result.** No, for every k ≥ 2. It is asymptotic to 2·C(n, k)/(2k + 1), and it is never smaller than that for n ≥ k + 2. By [result 97](#97-stopping-redundancy-and-single-exclusion-numbers-hansiegel), this is also the growth of the stopping redundancy of MDS codes of dimension k. The paper's second question, a comparison with Turán numbers, is settled only for fixed k.
- **How it is proved.** By hand. The lower bound is a counting argument. The upper bound is a random construction, which uses a published theorem of Kang, Kühn, Methuku and Osthus on nearly perfect matchings in hypergraphs.
- **Lean.** Only the lower bound is checked, for the single-exclusion number and for the stopping redundancy of MDS codes. The upper bound, and so the exact constant, is proved by hand only.
- **Earlier claims.** None found for the growth question. The link to stopping redundancy, which is the Han–Siegel conjecture ([result 97](#97-stopping-redundancy-and-single-exclusion-numbers-hansiegel)), was claimed earlier by Yang-Guang Yang. [Destopirow/open-math-notes](https://github.com/Destopirow/open-math-notes) claims a related comparison with Turán numbers when k grows with n, not for fixed k. We have not checked it.

### 110. A pivot rule that cannot visit every corner of a cube
Folder: [least-used-direction-no-hamiltonian-path](least-used-direction-no-hamiltonian-path) · [Write-up](least-used-direction-no-hamiltonian-path/writeup.md)

- **Question.** Aoshima, Avis, Deering, Matsumoto and Moriyama, *On the existence of Hamiltonian paths for history based pivot rules on acyclic unique sink orientations of hypercubes*, Discrete Applied Math. 160 (2012), [arXiv:1110.3014](https://arxiv.org/abs/1110.3014), Section 3.3. A pivot rule tells the simplex method which edge to follow next. On an abstract model of a cube, can a rule that looks at its own history be led through every corner? The authors conjecture that above dimension 6 this can happen only for Zadeh's rule. They proved it for every other rule they studied except the least-used-direction rule.
- **Result.** The conjecture is true for the least-used-direction rule, in every dimension from 7 on and however ties are broken. This excludes only paths through all corners. Whether the rule can take other very long paths is a separate question.
- **How it is proved.** By hand. In every face of the cube only one corner has all its edges pointing out. This forces nearly every step of the path, and each of the few remaining branches gets stuck.
- **Lean.** The full result is checked with nothing assumed, from the definitions of the orientation and the rule.
- **Earlier claims.** None found. Deering's thesis (McGill, 2010) reports that there are no such paths in dimensions 6 to 8, without a general proof.

### 115. Fair division with a priority order
Folder: [priority-envy-fair-division-counterexample](priority-envy-fair-division-counterexample) · [Write-up](priority-envy-fair-division-counterexample/writeup.md)

- **Question.** Freeman, Shah and Vaish, *Best of both worlds: ex-ante and ex-post fairness in resource allocation*, EC 2020, [arXiv:2005.14122](https://arxiv.org/abs/2005.14122). Goods that cannot be split are shared among agents. An allocation is wanted that is efficient (Pareto optimal), envy-free up to one good, and in which no agent envies an agent of lower priority. Does one always exist?
- **Result.** Yes for one or two agents, and no for every larger number. The smallest example here has three agents and five goods, with all values between 1 and 4. The other open questions in the paper stay open.
- **How it is proved.** By hand. In the example, a short case analysis shows that a fair allocation respecting the priorities can always be improved. Each further agent brings one good that only they want.
- **Lean.** The full result is checked with nothing assumed, for all finite sets of agents and goods.
- **Earlier claims.** None found. For two agents, Aziz et al. ([arXiv:2608.08966](https://arxiv.org/abs/2608.08966)) prove stronger statements with a similar method.

### 116. Boolean patterns in tables and their lattices
Folder: [boolean-suborders-concept-lattices](boolean-suborders-concept-lattices) · [Write-up](boolean-suborders-concept-lattices/writeup.md)

- **Question.** Koyda and Stumme, *Boolean substructures in formal concept analysis*, ICFCA 2021, [arXiv:2104.07159](https://arxiv.org/abs/2104.07159), Conjecture 1. Formal concept analysis turns a table of objects and attributes into a lattice. If no two rows and no two columns are equal, does the lattice contain at least as many Boolean patterns of dimension k as the table does?
- **Result.** Yes for every k ≥ 3, and trivially for k = 0. No for k = 1 and k = 2, with tables of four objects and four attributes.
- **How it is proved.** By hand. Each pattern in the table is sent to a pattern in the lattice, using the objects at the bottom and the attributes at the top. For k ≥ 3 both can be read off again, so different patterns stay different.
- **Lean.** The full result is checked with nothing assumed.
- **Earlier claims.** None found. Koyda's PhD thesis (Kassel, 2023) covers the same topic and could not be opened, so an overlap cannot be ruled out.

### 117. Codes whose trace code is as large as possible
Folder: [maximum-trace-dimension-multipliers](maximum-trace-dimension-multipliers) · [Write-up](maximum-trace-dimension-multipliers/writeup.md)

- **Question.** Erdélyi, Hegedüs, Kiss and Nagy, *On linear codes with random multiplier vectors and the maximum trace dimension property*, J. Math. Cryptology 18 (2024), [arXiv:2309.00687](https://arxiv.org/abs/2309.00687). Codes used in cryptography are often made by rescaling the coordinates of a code over a large field and taking traces down to a smaller one. If the result has the largest possible dimension, then every subcode of the first code must use enough coordinates. Is that condition also sufficient for some rescaling to work?
- **Result.** Yes. A rescaling that works exists exactly when every subcode of dimension i uses at least i·m coordinates, where m is the degree of the field extension.
- **How it is proved.** By hand. The question becomes one of choosing one vector from each of several subspaces so that they span the whole space, which a classical theorem of Rado answers.
- **Lean.** The full result is checked with nothing assumed, including the version of Rado's theorem that is used.
- **Earlier claims.** None found. The journal version still states it as a conjecture.

### 118. Small graphs where every flip makes a cycle
Folder: [small-fully-blocked-digraphs](small-fully-blocked-digraphs) · [Write-up](small-fully-blocked-digraphs/writeup.md)

- **Question.** Bom, Unger and Vogtenhuber, [arXiv:2510.22862](https://arxiv.org/abs/2510.22862) (2025), Section 5. In a fully blocked digraph there is no directed 3-cycle, but reversing any edge creates one. The authors built one with 12,276 vertices, and used it to refute a conjecture of Unger and Krebs on removing 3-cycles one flip at a time. Are there smaller ones? Can every edge lie in at most three triangles, the lowest possible limit?
- **Result.** Yes to both. A graph with 15 vertices works, and each of its edges lies in exactly three triangles. A separate graph with 25 vertices is a direct and much smaller counterexample to the Unger–Krebs conjecture: every flip increases the number of directed 3-cycles.
- **How it is proved.** By hand. Both graphs are circular, so only a few edges need checking. A computer search found no fully blocked digraph with 14 or fewer vertices.
- **Lean.** Both graphs and their properties are checked from the definitions. That 15 is the minimum rests on the computer search only.
- **Earlier claims.** None found for these graphs. The Unger–Krebs conjecture was already refuted in the paper above.

### 119. Best responses that go round in circles
Folder: [alternating-best-response-cycling](alternating-best-response-cycling) · [Write-up](alternating-best-response-cycling/writeup.md)

- **Question.** Bakshi and Sinha, *On zero-sum two person perfect information stochastic games*, [arXiv:2302.07151](https://arxiv.org/abs/2302.07151) (2023), Section 4. Their algorithm lets the two players answer each other in turn with a best strategy. They say that it stops after finitely many steps, citing a conjecture of Raghavan and Syed. Google DeepMind's Lean library states this termination claim as an open conjecture. Is it true?
- **Result.** No. In a game with four states and two actions in each, the algorithm repeats the same two pairs of strategies forever, although every best response is unique. The paper's theorem that optimal strategies exist is not affected.
- **How it is proved.** By hand, with explicit formulas for the values of the four pairs of strategies involved.
- **Lean.** The counterexample is checked with nothing assumed, against the statement in DeepMind's library.
- **Earlier claims.** None found. That simple schemes of this kind can cycle is well known. The paper of Raghavan and Syed could not be read, so this is not a claim about their own conjecture. Its abstract describes a different algorithm, for discounted games.

### 120. A chocolate-bar game with even slope
Folder: [chocolate-bar-even-slope](chocolate-bar-even-slope) · [Write-up](chocolate-bar-even-slope/writeup.md)

- **Question.** Miyadera, Manabe and Nakamura, *Previous player's positions of impartial three-dimensional chocolate-bar games*, [arXiv:2205.11884](https://arxiv.org/abs/2205.11884) (2022), Conjecture 1. Two players take turns cutting a three-dimensional chocolate bar whose height is limited by ⌊(x+z)/k⌋. For certain even k and bars that are not too large, are the losing positions exactly those where the Nim sum of the three sizes is zero?
- **Result.** Yes, for every k and every size covered by the conjecture.
- **How it is proved.** By hand. Each size is split into a high and a low part. The size limit keeps the height below the splitting point, and following the carries shows how the players can answer each other.
- **Lean.** The full conjecture is checked with nothing assumed, as stated in Google DeepMind's library.
- **Earlier claims.** None found for the full statement. DeepMind's library proves the case a = 0. Result 932 of [muhammadsqlan/math-with-ai](https://github.com/muhammadsqlan/math-with-ai) covers the losing positions of height two for every even k. [LuminaBench/solved-conjectures](https://github.com/LuminaBench/solved-conjectures) proves a corrected form of the paper's other conjecture.

### 121. Shortening words by removing a repeat
Folder: [square-reduction-out-degree](square-reduction-out-degree) · [Write-up](square-reduction-out-degree/writeup.md)

- **Question.** Grytczuk and Stankiewicz, *Square-free reducts of words*, [arXiv:2011.12822](https://arxiv.org/abs/2011.12822) (2020), Conjecture 3. If a word contains the same block twice in a row, one copy may be deleted. Can a word of length n be turned into at most n different words by one such deletion?
- **Result.** Yes, and at most n − 1, over every alphabet. This is not the exact maximum: for binary words of length 22 it is 16.
- **How it is proved.** By hand, following the proof of the runs theorem of Bannai et al. (2017). Each different result is given its own position in the word.
- **Lean.** The full result is checked with nothing assumed. A remark in the write-up on Conjecture 4 of the paper is by hand.
- **Earlier claims.** None found for this conjecture. Problem 1 and Conjecture 1 of the same paper were answered by P. Graham ([6/clank-lab](https://github.com/6/clank-lab)).

### 122. Pure LCD codes over fields of even size
Folder: [pure-lcd-even-characteristic](pure-lcd-even-characteristic) · [Write-up](pure-lcd-even-characteristic/writeup.md)

- **Question.** Maouche, *Pure LCD codes*, Finite Fields Appl. 89 (2023), [arXiv:2306.00285](https://arxiv.org/abs/2306.00285), Conjecture 4.1. A linear code is LCD if it meets its dual code only in zero, and pure LCD if this survives every rescaling of the coordinates. Are there no pure LCD codes over fields with 4, 8, 16, ... elements?
- **Result.** There are none among codes with minimum distance at least 2 and dimension k with 1 ≤ k < n. Without these conditions the printed conjecture is false for degenerate codes, as Google DeepMind's library already notes.
- **How it is proved.** By hand. A rescaling that breaks the property exists if a certain determinant is zero for some nonzero weights. The determinant is linear in each weight, and four field elements leave enough room to make it zero.
- **Lean.** The full result is checked with nothing assumed, as stated in DeepMind's library.
- **Earlier claims.** None found for the general statement. DeepMind's library proves the case k = 1. Chen ([arXiv:2206.14516](https://arxiv.org/abs/2206.14516), Theorem 4.1) and Bhowmick, Dalai and Mesnager ([arXiv:2511.18779](https://arxiv.org/abs/2511.18779), Theorem 3.3) proved related results under extra conditions.

### 123. A linear program for dots in a triangle
Folder: [dots-in-triangles-lp](dots-in-triangles-lp) · [Write-up](dots-in-triangles-lp/writeup.md)

- **Question.** Blackburn, Paterson and Stinson, *Putting dots in triangles*, J. Combin. Math. Combin. Comput. 78 (2011), [arXiv:0910.4325](https://arxiv.org/abs/0910.4325), Conjecture 3.1. Dots are placed in a triangle of cells with at most one in each row, column and diagonal. If fractions of dots are allowed, this becomes a linear program. Is its optimum given by the three formulas the authors guessed?
- **Result.** Yes, for every n. The upper bound for all n and the case n = 3t+1 are already in the paper. The new part is a best fractional placement for n = 3t and n = 3t+2. This is a modest result about the linear program only.
- **How it is proved.** By hand. The weight of a cell is a sum of three terms, one for its row, one for its column and one for its diagonal, and every line can then be added up exactly.
- **Lean.** The full conjecture is checked with nothing assumed, including the authors' upper bound.
- **Earlier claims.** None found for the two remaining cases.

### 124. Eliminating strategies by regret takes longer than guessed
Folder: [iterated-regret-minimization-rounds](iterated-regret-minimization-rounds) · [Write-up](iterated-regret-minimization-rounds/writeup.md)

- **Question.** Halpern and Pass, *Iterated regret minimization: a new solution concept*, Games Econ. Behav. 74 (2012), [arXiv:0810.3023](https://arxiv.org/abs/0810.3023), Section 3.4. In each round every player keeps only the strategies whose largest possible regret is smallest, and this is repeated until nothing changes. The authors conjecture that the number of rounds is never more than the number of strategies of the player who has most, for pure and for mixed strategies.
- **Result.** False for pure strategies. A game with three strategies for each of two players needs four rounds. For every k ≥ 1 there is a two-player game with k + 1 strategies each that needs exactly 2k rounds, the most possible, so the conjectured bound can be missed by any amount. With n players and two strategies each, n rounds can be needed. The question for mixed strategies alone stays open here.
- **How it is proved.** By hand. The payoffs are chosen so that the two players take turns, each deleting one strategy per round.
- **Lean.** The counterexamples are checked with nothing assumed, including both families for every size.
- **Earlier claims.** None found. Two works that cite the paper could not be opened.

### 134. The Z-channel sphere packing bound for every radius
Folder: [z-channel-sphere-packing-all-radii](z-channel-sphere-packing-all-radii) · [Write-up](z-channel-sphere-packing-all-radii/writeup.md)

- **Question.** Fazeli, Vardy and Yaakobi, *Generalized sphere packing bound*, IEEE Trans. Inform. Theory 61 (2015), 2313–2334, [arXiv:1401.6496](https://arxiv.org/abs/1401.6496). In the Z channel, transmission errors can only turn ones into zeros. The authors bound the size of codes that correct r such errors by a linear program, and give a formula for its solution. They proved the formula for r up to 20 with the help of a computer and conjectured it for every r.
- **Result.** The formula is optimal for every r and every word length n.
- **How it is proved.** By hand. Combining two neighbouring equations shows that the proposed weights are never negative, and the same trick works for the dual program. The two solutions then certify each other. This replaces the separate computer check for each r.
- **Lean.** The full conjecture is checked with nothing assumed, for the linear program over all words of length n as well as for the reduced one.
- **Earlier claims.** None found. The journal version, read through an automatic summary, still states the general case as a conjecture. Of the 53 papers listed as citing it, all titles and the text of about nine were checked.

### 164. The exact gap number of the Johnson incidence graphs
Folder: [johnson-incidence-gap-number-l2](johnson-incidence-gap-number-l2) · [Write-up](johnson-incidence-gap-number-l2/writeup.md)

- **Question.** V. Cohen-Addad, Karthik C. S. and E. Lee, *Johnson Coverage Hypothesis*, SODA 2022, [arXiv:2111.10912](https://arxiv.org/abs/2111.10912), Section 5. Open Problem 5.3 asks whether the gap number γ₂ of the Johnson incidence graphs is at least 2 (they suspected γ₂ ≤ 2); Open Problem 5.4 asks for a closed form of γ\_p.
- **Result.** No: γ₂ = √3, not attained. More precisely, g₂(J(q,t))² = 2 + √(t(q−t+1)/((t−1)(q−t))) for every t ≥ 2 and q ≥ t + 1. For 1 ≤ p ≤ 2, γ\_p = 3^(1/p), which answers Open Problem 5.4 on that range.
- **How it is proved.** An explicit embedding gives the lower bound, and a dual certificate built from the Johnson scheme gives the matching upper bound. In Lean, the upper bound for γ₂ and γ\_p uses a three-step random walk inequality instead.
- **Lean.** Complete for γ₂ = √3 and γ\_p = 3^(1/p) (1 ≤ p ≤ 2), with the paper's definitions. The exact value for each finite J(q,t) and the extension to J(q,t,s) are by hand.
- **Earlier claims.** None found. The lower bound γ₂ ≥ √3 is the authors' Lemma 3.8.

### 165. A rook problem from cyclic convolutional codes is Hall's 1952 theorem
Folder: [cyclic-convolutional-codes-modified-rook-problem](cyclic-convolutional-codes-modified-rook-problem) · [Write-up](cyclic-convolutional-codes-modified-rook-problem/writeup.md)

- **Question.** H. Gluesing-Luerssen and F.-L. Tsang, *A matrix ring description for cyclic convolutional codes*, Adv. Math. Commun. 2 (2008), [arXiv:0708.1343](https://arxiv.org/abs/0708.1343), Problem 4.5, the "modified rook problem". Let D̂ be the n × n matrix with entries b − a mod n. Given r₁, …, r\_k in {0, …, n − 1}, can they be found in D̂ in pairwise different rows and columns? The authors proved it for k ≤ (n + 1)/2 and checked n ≤ 10 by computer, and by their Theorem 4.8 a yes for every k ≤ n − 1 gives σ-cyclic convolutional codes for every dimension and every list of Forney indices.
- **Result.** Yes: solvable if and only if k ≤ n − 1, or k = n and r₁ + ⋯ + r\_n ≡ 0 (mod n). The open problem is a restatement of M. Hall's 1952 theorem on abelian groups (Proc. Amer. Math. Soc. 3 (1952) 584–587). What is new here is noticing this, plus the Lean proof.
- **How it is proved.** The problem asks for distinct i\_l with i\_l + r\_l also distinct in ℤ/n, which is Hall's theorem. The write-up gives Hall's exchange argument as the orbit of one permutation.
- **Lean.** Complete. Hall's theorem is proved for every finite abelian group (`HallRook.realizable_full_iff`), and `HallRook.modified_rook` states the answer with the paper's matrix D̂. The step from the rook problem to codes is the authors' theorem and is not formalized.
- **Earlier claims.** None found for the problem. Hall's theorem is classical. We found no earlier formal proof of it: [mathdiscoveries/ryser-latin-transversals](https://github.com/mathdiscoveries/ryser-latin-transversals) formalizes only the necessity direction.

### 170. The Dual Integrality conjecture for causal bounds is false
Folder: [causal-bounds-dual-integrality](causal-bounds-dual-integrality) · [Write-up](causal-bounds-dual-integrality/writeup.md)

- **Question.** M. Shridharan and G. Iyengar, *Scalable Computation of Causal Bounds* (ICML 2022, Conjecture 4.1; JMLR 2023, [arXiv:2308.02709](https://arxiv.org/abs/2308.02709), Conjecture 13), conjecture that the dual linear programs for the best lower and upper bounds on a causal query always have optimal solutions with values in {−1, 0, 1}. The conjecture motivates their greedy heuristic.
- **Result.** False, for both bounds, on a graph with five binary variables (Z₁ → X → Y → W, Z₀ → Y). The exact lower bound is 3/8, while every integer-valued feasible dual solution gives at most 1/4. The exact upper bound is 5/8, while every integer-valued one gives at least 3/4.
- **How it is proved.** An explicit model with eight response types gives the primal side, and an explicit half-integer dual solution, checked against all 144 valid hyperarcs, gives the matching bound. Since every observed probability is 0 or 1/4, an integer dual solution has value in ¼ℤ.
- **Lean.** Complete. The paper's graphs, queries, valid hyperarcs and both dual programs are defined in general.
- **Earlier claims.** None found. M. Shridharan's 2025 Columbia PhD thesis on the same topic could not be read.

### 175. Three improper Gaussian process kernels are valid in every dimension
Folder: [improper-kernels-every-dimension](improper-kernels-every-dimension) · [Write-up](improper-kernels-every-dimension/writeup.md)

- **Question.** L. Ambrogioni, *Stationarity without mean reversion in improper Gaussian processes* (ICML 2024, [arXiv:2310.02877](https://arxiv.org/abs/2310.02877)), proves in one dimension that the Smooth Walk kernel −r tanh(r/l) and the Gaussian Walk and Matérn Walk kernels −∫|w| k(r−w) dw are conditionally positive definite, and conjectures (Supplement F) that they are valid in every dimension.
- **Result.** True for all three, in every dimension and every real inner product space, for every length scale and every Matérn smoothness ν > 0. More generally, the walk kernel of any Gaussian mixture k = ∫ e^(−σt²) dμ(σ) with |w|k(w) integrable is conditionally positive definite in every dimension.
- **How it is proved.** The partial fractions of tanh and the identity |r−w| + |r+w| = 2|w| + 2(r−|w|)₊ write each kernel as a constant plus a mixture of Gaussians in r, and the constant drops out of the quadratic form.
- **Lean.** Complete, with the kernels as the paper defines them. The step to the paper's closed forms (29) and (30) is by hand.
- **Earlier claims.** None found. The method (Schoenberg's Gaussian mixtures, Bernstein functions) is classical.

### 176. The log factor in an episode-count lemma is not needed
Folder: [episode-count-log-factor](episode-count-log-factor) · [Write-up](episode-count-log-factor/writeup.md)

- **Question.** V. Boone and B. Gaujal, *The Regret of Exploration and the Control of Bad Episodes in Reinforcement Learning* (ICML 2023), Lemma 13: an integer sequence with x\_1 = 1 and x\_(n+1) ≥ (1 + (λx\_n/T)^ω) x\_n has at most 3 (T/λ)^(ω/(ω+1)) log T terms up to T. They conjecture that the factor log T is not necessary. Boone's 2024 thesis repeats the conjecture.
- **Result.** True for fixed λ and ω: at most (1 + 2/ω)(T/λ)^(ω/(ω+1)) + 3 + Λ terms, where Λ is of size log log λ and is 0 for λ ≤ 2. The power is optimal. With one constant for all λ ≤ T the conjecture fails, so a term like Λ is needed. By hand: the algorithm UCRL2-PT then has O(√T) episodes instead of O(√T log T) for fixed confidence.
- **How it is proved.** While λx\_n/T ≤ 1, the quantity x\_n^(−ω) drops by a fixed amount at each step (Bernoulli's inequality). After that the sequence grows doubly exponentially.
- **Lean.** Not complete. The lemma without log T, the conjecture and both sharpness statements are complete. The episode count of the algorithm is by hand and uses the paper's Lemmas 2 to 4.
- **Earlier claims.** None found. A later rule by Boone (COLT 2025) uses only O(log T) episodes; this result is about the 2023 algorithm.

### 177. A strongly regular semilattice without the ideal-extension property
Folder: [strongly-regular-semilattice-ie-counterexample](strongly-regular-semilattice-ie-counterexample) · [Write-up](strongly-regular-semilattice-ie-counterexample/writeup.md)

- **Question.** A. Barg, L. V. Felix, M. Firer and M. V. P. Spreafico, *Linear codes on posets with extension property*, Discrete Math. 317 (2014), [arXiv:1304.2263](https://arxiv.org/abs/1304.2263), conjecture that strongly regular semilattices have the ideal-extension property: isomorphic ideals of the poset are mapped onto each other by an automorphism. This property decides when poset-metric isometry orbits are determined by the ideal of a vector's support.
- **Result.** False. The Fano plane with a bottom element adjoined is a strongly regular meet semilattice, but two isomorphic three-point ideals (three collinear points and three non-collinear points, each with the bottom) are not related by any automorphism. The same holds for every Desarguesian projective plane PG(2, q).
- **How it is proved.** The collineation group is transitive enough that all of Delsarte's regularity counts and the conditions (r1) and (r2) hold. An automorphism would have to send the line through three collinear points to a common upper bound of three non-collinear points, and there is none.
- **Lean.** Complete for the Fano plane on its 15 elements, with the paper's definitions. The general PG(2, q) statement is by hand.
- **Earlier claims.** None found. M. V. P. Spreafico's 2016 UNICAMP thesis on the ideal-extension property could not be read.

### 178. Three open cases of toric surface codes over F8 are monomially equivalent
Folder: [toric-codes-f8-monomial-equivalence](toric-codes-f8-monomial-equivalence) · [Write-up](toric-codes-f8-monomial-equivalence/writeup.md)

- **Question.** Luo, Yau, Zhang and Zuo (Finite Fields Appl. 2015, [arXiv:1402.0060](https://arxiv.org/abs/1402.0060)) left open whether two toric surface codes of dimension 6 over F₈ are monomially equivalent and conjectured that they are (Conjecture 1.1). The dimension-7 classification ([arXiv:2009.09821](https://arxiv.org/abs/2009.09821), Involve 2021) left two more pairs open over F₈, and Hussain, Luo, Yau, Zhang and Zuo (Comm. Anal. Geom. 2020) conjectured both to be equivalent.
- **Result.** All three pairs are monomially equivalent over F₈. This proves Conjecture 1.1 of the 2015 paper and parts (1) and (2) of Conjecture 1.1 of the 2020 paper. Part (3), over F₂₉, had already been refuted in the 2021 paper.
- **How it is proved.** On the torus a monomial depends only on its exponent modulo q − 1, so an affine map p ↦ Ap + s modulo 7, with A invertible modulo 7, gives a monomial equivalence. Such a map relates each pair.
- **Lean.** Complete: the general theorem for any finite field and the three pairs for every field with 8 elements.
- **Earlier claims.** None found. The idea that exponents matter only modulo q − 1 is elementary and is used, for example, in Ruano's work on generalized toric codes.

### 180. Optimal Kamada–Kawai layouts: the 2D conjecture fails in every dimension, and the diameter is below 18D
Folder: [kamada-kawai-optimal-layout-diameter](kamada-kawai-optimal-layout-diameter) · [Write-up](kamada-kawai-optimal-layout-diameter/writeup.md)

- **Question.** Demaine, Hesterberg, Koehler, Lynch and Urschel (ICML 2021, [arXiv:2109.11505](https://arxiv.org/abs/2109.11505)) proved that every layout minimizing the Kamada–Kawai objective of a graph of diameter D has diameter O(D log log D) (Lemma 5), and conjectured that it is always at most 2D. Urschel's 2021 MIT thesis repeats both.
- **Result.** The conjecture is false in every dimension: for each r ≥ 1 some graph has every optimal layout in ℝ^r wider than 2D (on the line, about 2.06D in the limit, 3% over 2D). In the other direction, every optimal layout in every dimension has diameter below 18D, for any dissimilarities bounded by D, so the right order is D. The best constant in each dimension, above 2 and at most 18, is open.
- **How it is proved.** The counterexample is a king's graph with two huge cliques of twins at distance 0.995D. They act as a rigid stick, and two light vertices are pulled to opposite sides of it, beyond 2D apart. In dimension r ≥ 2 a small frame of heavy cliques near two antipodal points plays the same role, and a first-order expansion shows the light vertices settle slightly more than 2D apart. The upper bound projects onto a direction and lowers the high points by geometrically shrinking steps, using optimality to compare gains and losses.
- **Lean.** Complete: both theorems in every dimension, with the paper's objective and graph distance, plus the existence of optimal layouts.
- **Earlier claims.** None found.

### 189. Random Fourier features need far fewer samples on bounded data than conjectured
Folder: [random-fourier-features-bounded-data](random-fourier-features-bounded-data) · [Write-up](random-fourier-features-bounded-data/writeup.md)

- **Question.** H. Avron, M. Kapralov, C. Musco, C. Musco, A. Velingker and A. Zandieh, *Random Fourier Features for Kernel Ridge Regression: Approximation Bounds and Statistical Guarantees*, ICML 2017, [arXiv 1804.09893](https://arxiv.org/abs/1804.09893). With N = n/λ, about N log N classical random Fourier features always give a spectral approximation of K + λI for the Gaussian kernel, and about N are needed for some data whose radius grows with N. Section 5 conjectures that "the upper bound is tight even for bounded domains."
- **Result.** False. For fixed dimension, radius, accuracy and failure probability the number of features needed grows as exp(Θ(log N / log log N)): smaller than every power N^ε, larger than every power of log N. The paper's own lower bound, for growing radius, is unaffected.
- **How it is proved.** Upper bound: the forms S\_A = Σ b̄\_a b\_c e^{A⟨x\_a, x\_c⟩} interpolate between the kernel form (A = 1) and a crude bound (A = 8^m); writing each sample |f\_α(η)|² as a Gaussian average of an entire function bounds the leverage of every frequency, and a second-moment bound with Markov's inequality finishes. Lower bound: k + 1 evenly spaced points with k-th finite-difference weights; the true form is carried by frequencies near √(2k), which s ≤ e^{k/16}/4 samples miss with probability ½, and k is of order log N / log log N.
- **Lean.** Complete (`RFF.few_features`, `RFF.conjecture_false`, `RFF.upper_rate`, `RFF.lower_core`, `RFF.lower_rate`); standard axioms.
- **Earlier claims.** None found. Erdélyi, Musco and Musco (2020) remove the radius dependence with modified features but give no bound for classical features on bounded data; Li, Ton, Oglic and Sejdinovic (JMLR 2021) bound plain features through the effective dimension. Searched: both arXiv versions of the source, all 215 citing papers by title and about 45 in full text (every one from the last six months included), later work by the authors, GitHub code and issues, Zenodo, indexes of AI-written preprints and results.

### 190. SINR minimum principle holds exactly when α ≥ d − 2
Folder: [sinr-minimum-principle-dimension](sinr-minimum-principle-dimension) · [Write-up](sinr-minimum-principle-dimension/writeup.md)

- **Question.** E. Kantor, Z. Lotker, M. Parter and D. Peleg, *The Minimum Principle of SINR: A Useful Discretization Tool for Wireless Communication* (FOCS 2015; ACM TALG 19(1), 2023), prove that the SINR function of a network with path-loss exponent α = 2 attains its minimum over a station-free bounded domain only on the boundary (Theorem 3.1, stated for networks in any dimension d), and write: "Extending the result to other α values remains a challenging open problem."
- **Result.** The strong minimum principle holds for every network in R^d with α > d − 2; in the plane this is every α > 0, which answers the open problem for d = 2. For α = 2 and every d ≥ 5 there is a network whose SINR has a strict local minimum in a station-free ball, so Theorem 3.1 as stated is false for d ≥ 5. For every 0 < α < d − 2 there is a network with a strict local minimum; so for α > 0 the principle holds for all networks in R^d exactly when α ≥ d − 2. The same threshold settles the no-free-hole conjecture of Kantor, Lotker, Parter and Peleg (*The topology of wireless communication*, STOC 2011, [arXiv 1103.4566](https://arxiv.org/abs/1103.4566)), stated there for every dimension: reception cells have no station-free holes for every network when α ≥ d − 2, and some network has one for every 0 < α < d − 2 and every threshold. For α = 2 it holds for d ≤ 4 and fails for d ≥ 5.
- **How it is proved.** Inverting space about the station turns 1/SINR into a positive combination of the functions \|y − a\|^(−α), which are strictly subharmonic when α > d − 2, so 1/SINR has no interior maximum. When α < d − 2 they are superharmonic, and 2d interferers placed symmetrically around a point give a strict local maximum of 1/SINR. The paper's averaging lemma is the planar Poisson-kernel identity and fails for d ≥ 3.
- **Lean.** Full for the weak form: `SINRT.weak_iff` proves that for α > 0 the weak principle holds for all networks if and only if α ≥ d − 2, and `SINRT.strong_dichotomy` proves the strong form for α > d − 2 and its failure for α < d − 2, with the paper's definitions of networks, SINR and the two principles, standard axioms. `lean/SINRNoFreeHole.lean` adds the no-free-hole corollary (`noFreeHole_of_ge`, `not_noFreeHole`). Only the strong form at α = d − 2 (harmonic case) is by hand.
- **Earlier claims.** None found. For the no-free-hole conjecture, the 28 works citing the STOC version and the 16 citing the journal version were checked by title; none treats higher dimensions. Searched: GitHub, the citing works, DataCite, indexes of AI-written preprints and results; the journal version's full text could not be opened (its abstract still concerns free-space path loss in the plane).

### 191. Opinion formation games: the price of anarchy of Eulerian graphs is exactly Δ + 1
Folder: [opinion-games-eulerian-poa-above-2](opinion-games-eulerian-poa-above-2) · [Write-up](opinion-games-eulerian-poa-above-2/writeup.md)

- **Question.** D. Bindel, J. Kleinberg and S. Oren, *How bad is forming your own opinion?* (FOCS 2011; Games and Economic Behavior 2015; [arXiv 1203.2973](https://arxiv.org/abs/1203.2973)), prove that in the opinion formation game on an unweighted Eulerian digraph of maximum degree Δ the price of anarchy is at most Δ + 1, and write: "For general Eulerian graphs we leave open the question of whether the bound of Δ + 1 is a tight bound or not. Indeed, it is an intriguing open question whether there exists a Eulerian graph with PoA greater than 2."
- **Result.** The bound is exact for every Δ: the blow-up of a long directed cycle, with each vertex replaced by d copies and all arcs between consecutive clusters, is a simple d-regular Eulerian digraph whose price of anarchy tends to d + 1. In particular Eulerian graphs with price of anarchy above 2 exist; an explicit one is the circulant on 28 vertices with arcs i → i + 1 and i → i + 2 (ratio 2.0611).
- **How it is proved.** With opinions constant on clusters, the game reduces to a directed cycle with arc weight d. Writing g\_i = y\_i − y\_{i+1} for the equilibrium differences, the equilibrium cost is (d² + d)Σg\_i², while choosing every opinion equal to its internal opinion costs d[Σg\_i² + d(d + 1)Σ(g\_i − g\_{i+1})²]; slowly varying g makes the ratio tend to d + 1.
- **Lean.** Complete: `exactly_delta_plus_one` (the upper bound `poa_le`, re-proved with credit to the authors, and the matching family `tight`) with the paper's cost, social cost and Nash equilibrium, and `BKO.poa_gt_two` for the 28-vertex example in exact arithmetic; standard axioms.
- **Earlier claims.** None found. The journal version still lists both questions as open; Chen, Chen and Lu ([arXiv 1602.02527](https://arxiv.org/abs/1602.02527)) recover the d + 1 upper bound for d-regular Eulerian graphs without settling tightness. Searched: the 121 citing works on arXiv in full text, GitHub, DataCite, and indexes of AI-written preprints and results.

### 192. Mixtures of k Plackett–Luce models are identifiable with 2k alternatives
Folder: [plackett-luce-mixture-identifiability](plackett-luce-mixture-identifiability) · [Write-up](plackett-luce-mixture-identifiability/writeup.md)

- **Question.** Zhao, Piech and Xia (ICML 2016, [arXiv:1603.07323](https://arxiv.org/abs/1603.07323)) proved that mixtures of k Plackett–Luce models over m alternatives are not identifiable when m ≤ 2k − 1, and that mixtures of two are identifiable when m ≥ 4. They conjectured that m ≥ 2k suffices for every k. Later papers by the same group (NeurIPS 2019, IJCAI 2022) still list k ≥ 3 as open.
- **Result.** True for every k. Any at most m different Plackett–Luce distributions over m alternatives are linearly independent, so k-mixtures are identifiable exactly when m ≥ 2k.
- **How it is proved.** Induction on m. Removing one item from a linear relation gives two relations on the smaller set; together they force every parameter to have a "partner" for each item that agrees with it after that item is removed, and a short counting argument shows there are not enough parameters for that.
- **Lean.** Complete: linear independence, the conjecture with the paper's definition of identifiability, the form allowing shared components, and the exact condition 2k ≤ m.
- **Earlier claims.** None found. Related: generic identifiability for two components (Zhang–Zhang–Loh–Liang 2022) and identifiability with extra alternatives of distinct scores (MoPLEx, 2026). Zhao's 2020 dissertation could not be read.

### 207. LexCycle is not polynomially bounded on connected cocomparability graphs, and the Dusart–Habib conjecture is false

Folder: [dusart-habib-lexcycle-cocomparability-counterexample](dusart-habib-lexcycle-cocomparability-counterexample) · [Write-up](dusart-habib-lexcycle-cocomparability-counterexample/writeup.md)

- **Question.** Dusart and Habib conjectured that on every cocomparability graph, repeated LexBFS⁺ sweeps, each breaking ties by the previous ordering, end in a cycle of length 2 (σᵢ = σᵢ₊₂ for large i). It is Conjecture 1.2 in Charbit, Habib, Mouatadid and Naserasr, "A new graph parameter to measure linearity" (arXiv 1702.02133; J. Graph Theory 2023). The same paper asks whether LexCycle is bounded by a function of the asteroidal number, notes that it has no AT-free graph with LexCycle above 2, and suggests that LexCycle may not be polynomially bounded.
- **Result.** False, and in a strong form. For every k ≥ 3 the graph G\_k (four cliques indexed by ℤ\_k plus two vertices) is a connected cocomparability graph on 4k + 2 vertices, and the sweeps from one of its cocomparability orderings return after exactly 4k steps and not before. Joining copies of the G\_k to a universal vertex keeps the graph a connected cocomparability graph and multiplies the periods: for every d there is such a graph on n vertices whose sweep period exceeds n^d. So LexCycle is not bounded by any polynomial, nor by any function of the asteroidal number (cocomparability graphs are AT-free). Using the primes gives the sharper rate exp((1/2 − o(1))·√(n ln n)). A 10-vertex cocomparability graph (graph6 I?otTalMw) already cycles with period 4 from every start.
- **How it is proved.** A pairwise criterion characterises LexBFS⁺ outputs. With orderings S(x) that list each clique by circular distance to a point x, one sweep maps S(x) to an explicit R(x) and the next maps R(x) to S(x − 1/2), so the sweeps rotate through 2k distinct orderings. LexBFS⁺ restricted to a module is LexBFS⁺ of the module, so in the joined graph every period is divisible by each 4k; with k = 3, …, 2r it is divisible by the central binomial coefficient C(2r, r), which outgrows every polynomial in the O(r²) vertices.
- **Lean.** [LexCycleSuperpoly.lean](dusart-habib-lexcycle-cocomparability-counterexample/lean/LexCycleSuperpoly.lean): `CocompLex.lexcycle_family` (for every k ≥ 3, G\_k is connected, the start is a cocomparability ordering and a permutation of the vertices, and its least sweep period is exactly 4k), `CocompLex.lexcycle_unbounded`, the module lemma `CocompLex.transfer_iter`, `CocompLex.lexcycle_superpoly` (primes: period divisible by 4·∏p), `CocompLex.lexcycle_centralBinom` and `CocompLex.lexcycle_not_polynomial` (for every d, every eventual period exceeds n^d). The LexBFS⁺ definitions are copied verbatim from `lean/CocompLexCycle.lean`, which proves the 10-vertex example (`CocompLex.dusart_habib_fails`). `lean/LongCycles.lean` proves examples with every even period from 4 to 24 and with period 90. Standard axioms only. The generated part of the family proof comes from the scripts in `lean-generator/`. Not in Lean: the prime-number estimate behind the rate exp((1/2 − o(1))·√(n ln n)) (`lcm.md`), and the enumeration and minimality facts for the 10-vertex graph (by computer).
- **Earlier claims.** None found, for the counterexample or for unboundedness. Xu and Gao (2020) still treat the conjecture as open. Not read: Dusart–Habib's own 2017 paper, the typeset journal text, the theses of Dusart, Mouatadid and Mamcarz, and Charbit's habilitation. For trees, where the conjecture is true, and split graphs, where it fails, see [result 217](#217-lexbfs-sweeps-on-trees-and-split-graphs-two-questions-of-charbit-habib-mouatadid-and-naserasr).

### 217. LexBFS⁺ sweeps on trees and split graphs: two questions of Charbit, Habib, Mouatadid and Naserasr

Folder: [lexbfs-plus-trees-and-split-graphs](lexbfs-plus-trees-and-split-graphs) · [Write-up](lexbfs-plus-trees-and-split-graphs/writeup.md)

- **Question.** Charbit, Habib, Mouatadid and Naserasr, "A new graph parameter to measure linearity" (arXiv 1702.02133; J. Graph Theory 2023), study repeated LexBFS⁺ sweeps σ\_{i+1} = LexBFS⁺(σ\_i) and conjecture that they end in a cycle of length 2. The final version asks: "Outside cocomparability graphs, we wonder if the conjecture holds for split graphs as well. And, although we haven't been able to prove the conjecture for trees, we strongly believe that it holds for trees". Companion of [result 207](#207-lexcycle-is-not-polynomially-bounded-on-connected-cocomparability-graphs-and-the-dusarthabib-conjecture-is-false), which refutes the conjecture on cocomparability graphs.
- **Result.** Trees: yes. From any starting ordering σ₅ = σ₃, so σ\_{i+2} = σ\_i for every i ≥ 3; the index 3 cannot be lowered, since σ₄ ≠ σ₂ on a 6-vertex tree. Split graphs: no, and LexCycle is not even bounded. For every k ≥ 16 a connected split graph S\_k on 3k vertices (a k-clique and 2k independent vertices, each attached to clique vertices at fixed offsets mod k) has sweeps that, from an explicit start, are periodic with least period exactly 4k. The smallest example found is a 12-vertex split graph with a 3-cycle.
- **How it is proved.** On a tree, LexBFS⁺ is a BFS from the last vertex of the previous ordering, with each vertex's children in the reverse of their previous order. By Jordan's 1869 lemma, the roots settle on the two ends of a diametral path by the third sweep, and tracking how the child orders flip gives σ₅ = σ₃. For S\_k, four explicit orderings satisfy a pairwise criterion that characterises one LexBFS⁺ sweep; deleting one index from each long run carries the criterion from k to k + 1 once k ≥ 69, the cases 16 ≤ k ≤ 69 are checked directly, and the index shift is an automorphism that gives the period 4k. Exhaustive search finds only 2-cycles on split graphs with up to 7 vertices.
- **Lean.** [LexBFSTrees.lean](lexbfs-plus-trees-and-split-graphs/lean/LexBFSTrees.lean): `CocompLex.tree_lexBFSplus` (σ₅ = σ₃ for every tree and every starting ordering) and `CocompLex.sharp_tree_counterexample`. [LexBFSSplitFamily.lean](lexbfs-plus-trees-and-split-graphs/lean/LexBFSSplitFamily.lean): `SplitFam.split_family` (for every k ≥ 16, S\_k is a connected split graph and the sweeps from the start return to it exactly when 4k divides the number of sweeps). [LexBFSSplit3.lean](lexbfs-plus-trees-and-split-graphs/lean/LexBFSSplit3.lean): `CocompLex.split_period3`, `split_distinct`, `split_connected`, `split_clique`, `split_indep`. Standard axioms only, no `native_decide`.
- **Earlier claims.** The authors' arXiv v1 (2017), Theorem 8, claims σ₄ = σ₂ for every sequence of BFS⁺ orderings on a tree, which the 6-vertex example refutes as stated. The 2017 conference version lists trees among the classes with LexCycle = 2. v4 (2021) keeps only the existence of one good start, and v5 (2022) says the tree case is unproved. Xu and Gao (DMTCS 2020) cite it as proved. For split graphs, nothing was found. Not read: the theses of Mouatadid and Dusart, Charbit's habilitation and the typeset journal text.

### 232. Tolerance Schelling games on regular graphs need not have an equilibrium

Folder: [tolerance-schelling-regular-no-equilibrium](tolerance-schelling-regular-no-equilibrium) · [Write-up](tolerance-schelling-regular-no-equilibrium/writeup.md)

- **Question.** Kanellopoulos, Kyropoulou and Voudouris, *Not all strangers are the same: the impact of tolerance in Schelling games* (arXiv 2105.02699; MFCS 2022; TCS 2023), ask whether equilibria always exist on grids and regular graphs for every tolerance vector, and say they believe so.
- **Result.** No for regular graphs. A 6-regular connected graph on 10 vertices, with three types of two agents each and four empty vertices, has no equilibrium for every tolerance vector [1, t1, t2] with 1 + t2 < 2t1 and t1 < 1 (for example [1, 2/3, 0]). Grids stay open.
- **How it is proved.** An exhaustive search over connected regular graphs on 7 to 12 vertices found the graph. For each of the 18,900 placements, a listed jump is checked to be improving for the whole region of tolerance vectors at once, through an integer certificate.
- **Lean.** [Tol.lean](tolerance-schelling-regular-no-equilibrium/lean/Tol.lean) (`TolSG.no_equilibrium`, `TolSG.regular`, `TolSG.connected`, `TolSG.region_ok`), by `decide +kernel` and a general soundness lemma. Standard axioms only.
- **Earlier claims.** None found.

### 233. Swap Schelling games: stable placements are guaranteed exactly when τ ≤ 1/2

Folder: [swap-schelling-threshold-half](swap-schelling-threshold-half) · [Write-up](swap-schelling-threshold-half/writeup.md)

- **Question.** Chauhan, Lenzner and Molitor (arXiv 1806.08713, SAGT 2018) conjectured that stable placements exist in every variant of their Schelling games, and state in Theorem 8 that they exist for two swap variants at every τ. Echzell et al. (arXiv 1907.07513, WINE 2019) conjectured that equilibria can fail wherever they built improving-response cycles (τ > 1/2). Agarwal et al. (AIJ 2021, footnote 3) first pointed out that Theorem 8 fails, and noted failures for τ in (2/3, 1], so 1/2 < τ ≤ 2/3 was open.
- **Result.** For every even j, a graph on 2j + 6 vertices (a triangle with pendants plus j edges joined to the triangle) has no stable placement with j + 3 agents of each type whenever τ > (j+2)/(2j+3). Hence, in the two-type swap game, stable placements exist on every graph if and only if τ ≤ 1/2. Existence for τ ≤ 1/2 is Chauhan et al.'s potential argument.
- **How it is proved.** A four-case argument gives an improving swap in every placement; the swaps used also work with favourite nodes.
- **Lean.** [Swap.lean](swap-schelling-threshold-half/lean/Swap.lean) (`SwapSch.no_stable`, `SwapSch.no_stable_of_gt_half`, `SwapGen.exists_stable`, `SwapSch.threshold`). Standard axioms only.
- **Earlier claims.** None found for 1/2 < τ ≤ 2/3. Credits: existence for τ ≤ 1/2 (Chauhan et al.); the first correction of Chauhan et al.'s Theorem 8 and non-existence for τ in (2/3, 1] (Agarwal, Elkind, Gan and Voudouris, AAAI 2020; Agarwal et al., AIJ 2021). Jump companion: result 234.

### 234. Jump Schelling games: no stable placement for any τ > 1/2

Folder: [jump-schelling-tolerance-half](jump-schelling-tolerance-half) · [Write-up](jump-schelling-tolerance-half/writeup.md)

- **Question.** Chauhan, Lenzner and Molitor (arXiv 1806.08713, SAGT 2018) conjectured that stable placements exist in every variant of their Schelling games. Agarwal et al. (AIJ 2021, footnote 3) pointed out that this fails for the jump game at τ = 1, and remarked that it fails for every τ in (3/4, 1). Echzell et al. (arXiv 1907.07513) conjectured that equilibria can fail wherever they built improving-response cycles.
- **Result.** The graph K₃,₃ plus three pendant edges (9 vertices), with 4 agents of each type and one empty vertex, has no stable placement for every τ > 1/2, also with favourite nodes. For τ ≤ 1/2 the question stays open. Swap companion: result 233.
- **How it is proved.** In each of the 630 placements some agent with same-type fraction at most 1/2 can raise it by jumping to the empty vertex.
- **Lean.** [Jump.lean](jump-schelling-tolerance-half/lean/Jump.lean) (`JumpSch.no_stable` for every real τ > 1/2, `JumpSch.connected`, `JumpSch.exists_place`), by `decide +kernel`. Standard axioms only.
- **Earlier claims.** None found for 1/2 < τ ≤ 3/4. Credits: non-existence for τ in (3/4, 1] and the first correction of Chauhan et al.'s Theorem 8 (Agarwal, Elkind, Gan, Igarashi, Suksompong and Voudouris, AIJ 2021).

### 235. A planar forbidden minor for the quadruplet LP relaxation

Folder: [sherali-adams-l4-planar-forbidden-minor](sherali-adams-l4-planar-forbidden-minor) · [Write-up](sherali-adams-l4-planar-forbidden-minor/writeup.md)

- **Question.** Rowland, Pacchiano and Weller (AISTATS 2017, Sec. 5.4) showed that the minimal forbidden minors for tightness of the quadruplet (Sherali–Adams level 4) relaxation of binary pairwise models include one besides K5, but could not identify it (their argument assumes P ≠ NP).
- **Result.** S7, the octahedron with one extra vertex on a face (7 vertices, planar, treewidth 4, no K5 minor), is not tight: an exact rational point of L4 has value −11/5 while the integer minimum is −2. So some minimal forbidden minor is planar, differs from K5, and has at most 7 vertices: S7 itself or a minor of one 14-edge graph (that case is open). For every level r, large grids are not tight either, a short consequence of Aboulker, Fiorini, Huynh, Macchia and Seif (arXiv 1806.00541).
- **How it is proved.** An exact rational feasible point of the L4 relaxation with value below the integer optimum.
- **Lean.** [S7NotTight.lean](sherali-adams-l4-planar-forbidden-minor/lean/S7NotTight.lean) (`not_tight`): checks the certificate by `decide +kernel` (Lean core, no Mathlib; axiom `propext` only). Not complete: planarity, treewidth, the absence of a K5 minor and the minor analysis are by hand and computation.
- **Earlier claims.** Related and earlier: an AI-assisted GitHub write-up by Blake Stone (blakestone-x/math, 25 Dec 2026) claims that square grids of side O(t) are not tight at every level t, which already gives a planar member besides K5 without identifying a small one. The explicit 7-vertex graph is new as far as we found.

### 236. Nesterov's method is unstable on switching quadratics once κ > 17.06

Folder: [nesterov-time-varying-quadratics-unstable](nesterov-time-varying-quadratics-unstable) · [Write-up](nesterov-time-varying-quadratics-unstable/writeup.md)

- **Question.** Gibson, Acharya, Parashar, Gaudio and Annaswamy (TMLR 2025, arXiv 2405.13765), Sec. 4.2: "while Nesterov's method does indeed have some stability guarantees for fixed quadratic cost functions ..., we conjecture that those guarantees vanish when the quadratic cost functions vary over time."
- **Result.** True. Run constant-parameter Nesterov (step 1/L, momentum (√κ−1)/(√κ+1)) on f_t(x) = (h_t/2)x², with m steps at h = μ followed by one at h = L, repeated. Every f_t is μ-strongly convex, L-smooth and minimised at 0, yet the period matrix has spectral radius m(1 − 1/√κ)^(m+1), which exceeds 1 for a suitable m exactly when κ > 17.055; it grows like √κ/e.
- **How it is proved.** A closed form for the period matrix of the switching schedule.
- **Lean.** [NesterovSwitch.lean](nesterov-time-varying-quadratics-unstable/lean/NesterovSwitch.lean) (`NesterovSwitch.unbounded`): the actual iteration with μ = 1 and the schedule 1, 1, 1, κ is unbounded for every real κ ≥ 18. Standard axioms only. The range 17.055 < κ < 18, general μ and the growth rate are by hand.
- **Earlier claims.** Closest: Madden, Becker and Dall'Anese (arXiv 2003.02400, JOTA 2021) showed that heavy ball diverges on the period-2 switching schedule for κ ≥ 6, while Nesterov stays stable there. No earlier Nesterov example found; it may be folklore in control.

### 243. Hedonic diversity games: two types of single-peaked preferences do not guarantee a non-empty core

Folder: [hedonic-diversity-core-two-types-empty](hedonic-diversity-core-two-types-empty) · [Write-up](hedonic-diversity-core-two-types-empty/writeup.md)

- **Question.** R. Bredereck, E. Elkind, A. Igarashi, *Hedonic Diversity Games* (AAMAS 2019), arXiv:1903.00303, after Proposition 3.5: "We conjecture that with only two types of single-peaked preferences, the core is non-empty as well."
- **Result.** False, with 10 agents and two single-peaked orders, peaks 7/8 and 4/5. Under the narrower reading "all reds share one order, all blues another", this example does not apply, and that reading stays open.
- **Lean.** [HDG.lean](hedonic-diversity-core-two-types-empty/lean/HDG.lean) (`HDG.core_empty`, plus `singlePeaked_A`, `singlePeaked_B`, `rank_injective`): no partition is core stable; the case check is done by `decide +kernel`. Standard axioms only.
- **Earlier claims.** We found no earlier answer. The 47 OpenAlex citers include Boehmer–Elkind (AAAI 2020) and Ganian et al. (AIJ 2023), which treat other stability notions.

### 245. Modified Schelling games need not have an equilibrium, for any number of types k ≥ 2

Folder: [modified-schelling-no-equilibrium](modified-schelling-no-equilibrium) · [Write-up](modified-schelling-no-equilibrium/writeup.md)

- **Question.** P. Kanellopoulos, M. Kyropoulou, A. A. Voudouris, *Modified Schelling games*, Theoret. Comput. Sci. 880 (2021), arXiv:2005.12149. The utility of an agent is x/(1 + d), where d counts the occupied neighbours and x counts the friends among them. Equilibria exist for k = 1. Their conclusion: "the most interesting and challenging open question is whether equilibria always exist for k ≥ 2."
- **Result.** No, for every k ≥ 2. Take a clique on a hub and m other vertices, and hang a leaf on each non-hub vertex of the clique. With one empty vertex, every type of size 2 or 3, and fewer than m types of size 2, no placement is an equilibrium. For k types use m = k + 1 and type sizes 3, 3, 2, …, 2. For k = 2 that is a 7-vertex graph with 3 + 3 agents.
- **How it is proved.** A case analysis on where the empty vertex is (a leaf, a clique vertex or the hub). In each case some agent gains by jumping to it.
- **Lean.** [ModSchK.lean](modified-schelling-no-equilibrium/lean/ModSchK.lean) (`ModSchK.no_equilibrium`, `ModSchK.no_equilibrium_k`, `ModSchK.exists_place`, `ModSchK.connected`), with the paper's utility as rationals. [ModSch.lean](modified-schelling-no-equilibrium/lean/ModSch.lean) is an independent kernel check of the 7-vertex example. Standard axioms only.
- **Earlier claims.** We found no earlier answer. Equilibria can also fail in the standard Schelling jump games (Agarwal et al.; Elkind et al.), but those use a different utility.

### 256. Network allocation games: a tree with no 1-jump-stable allocation

Folder: [network-allocation-one-jump-trees](network-allocation-one-jump-trees) · [Write-up](network-allocation-one-jump-trees/writeup.md)

- **Question.** Deligkas, Eiben, Schierreich and Voudouris (arXiv 2607.23248, SAGT 2026) show that on trees a 1-jump-stable allocation always exists when every utility is binary (their Theorem 8). Their conclusion asks for a complete dichotomy for 1-jump stability on trees, and says their algorithm does not immediately work for other utility functions.
- **Result.** Binary utilities cannot be replaced by general utilities. On the double star with 8 vertices (two adjacent centres, three leaves on each), 5 agents who share one utility function with u(2) > u(0) > u(1) > u(3) have no 1-jump-stable allocation. Every tree with at most 7 vertices always has one. For single-peaked utilities no failure was found on trees with up to 10 vertices, and that case stays open.
- **How it is proved.** A case check on the numbers of occupied leaves at each centre: in each of the seven cases some agent gains by moving to an adjacent empty vertex.
- **Lean.** `NAG.G_isTree` shows the topology is a tree and `NAG.no_one_jump_stable` shows that every injective allocation of the 5 agents has a profitable 1-jump, for every real utility satisfying the three inequalities. Neighbour counts follow the paper's definition. The finite core is checked by `decide +kernel`.
- **Earlier claims.** We found no earlier proof. The one paper citing the source (on refugee housing) was not read.

### 258. Distance preservation games on a path: "at least" distances can rule out jump stability

Folder: [distance-preservation-path-at-least-jump](distance-preservation-path-at-least-jump) · [Write-up](distance-preservation-path-at-least-jump/writeup.md)

- **Question.** Deligkas, Eiben, Goldsmith, Knop and Schierreich (arXiv 2602.15784) ask in their conclusion whether jump-stable and swap-stable allocations always exist on paths under "at least" and "at most" distance functions.
- **Result.** For jump stability with "at least" distances, no. On the path with 5 vertices, take agents A, B, C where A wants to be at least 3 from B, B at least 3 from C and C at least 3 from A. No allocation is jump stable. The other three cases ("at most" distances, and swap stability with either kind) stay open.
- **How it is proved.** Up to reversing the path and relabelling the agents cyclically there are 10 allocations, and each has an agent who lowers its cost by jumping to an empty vertex.
- **Lean.** `DPG.no_jump_stable` shows that every injective allocation of the three agents on `pathGraph 5` has a profitable jump, with costs measured by Mathlib's graph distance. `DPG.pathGraph_dist` identifies that distance on every path, and the 60 allocations are checked by `decide +kernel`.
- **Earlier claims.** We found no earlier proof. Jump-stable allocations were already known to fail on paths for exact distances with two agents (the paper's own proposition); the question is about "at least" and "at most" distances.

### 263. Weighted-median opinion dynamics with different prejudices need not converge

Folder: [weighted-median-prejudice-no-convergence](weighted-median-prejudice-no-convergence) · [Write-up](weighted-median-prejudice-no-convergence/writeup.md)

- **Question.** Zhang, Liu, Chen and Mei, *Convergence Analysis of Weighted-Median Opinion Dynamics with Prejudice* (arXiv 2408.01899; IEEE TAC 2025), prove convergence when all prejudices are equal and write: "if they have different prejudices the convergence of system (15) is still unknown."
- **Result.** It need not converge. Four agents, two prejudiced with prejudices 0 and 1, two unprejudiced followers: the followers swap opinions forever, although no cohesive set consists of unprejudiced agents only and every self-weight is positive. A second example has W symmetric, doubly stochastic and entrywise positive.
- **How it is proved.** Every weighted median along the cycle is unique, so the cycle holds for every tie rule and every susceptibility of the prejudiced agents.
- **Lean.** `WMed.not_convergent` and `WMed.not_convergent2` (with the weight and cohesive-set checks) are proved for any choice of weighted median at each step. A by-hand proposition (self-weight at least 1/2 for unprejudiced agents gives convergence, via the authors' Theorem 3.1) is not in Lean.
- **Earlier claims.** We found no earlier claim. Without prejudice, oscillation under synchronous updates was already known (Wu–Wang–Hu, ISAICS 2025).

### 265. Garg et al.'s Iterative Local Voting: Model A need not reach the social optimum, but its limits are directional equilibria

Folder: [iterative-local-voting-model-a-not-optimal](iterative-local-voting-model-a-not-optimal) · [Write-up](iterative-local-voting-model-a-not-optimal/writeup.md)

- **Question.** Garg, Kamble, Goel, Marn and Munagala, *Iterative Local Voting for Collective Decision-making in Continuous Spaces* (arXiv 1702.07984; JAIR 64, 2019): Table 1 leaves a "?" for Model A (exact local maximisation) with general dual norms 1/p + 1/q = 1, and Section 3.3 says: "We further conjecture that even under voter Model A, if Algorithm 1 converges, the fixed point is a Directional Equilibrium."
- **Result.** (1) For every p in (1, ∞) other than 2 there is a voter distribution on ℝ² satisfying their conditions C1 to C3 for which Model A converges to the social optimum with probability 0. (2) Almost surely, if Model A iterates converge to an interior point at which almost every voter's utility is strictly differentiable with non-zero gradient, that point is a directional equilibrium. On the boundary the statement can fail even under Model B, as the authors' own formalisation notes.
- **How it is proved.** (1) Three voter clusters are weighted so that the Model B field vanishes at the optimum while the Model A field does not; a martingale argument rules out convergence there. (2) Near a regular point the exact favourite step is close to the normalised gradient, so a non-zero mean direction pushes the process out of every small ball.
- **Lean.** `ILV.modelA_not_optimal`, `ILV.modelA_process_exists` (ILVModelA.lean) and `ILVDE.modelA_DE_random` with its fixed-limit and local forms (ModelADE.lean). Which utilities satisfy the regularity hypothesis (L^p with 1 < p < ∞, weighted Euclidean) is argued by hand.
- **Earlier claims.** We found no earlier claim. The authors' own Lean formalisation of the paper does not treat these two questions.

### 269. Frerix and Bruna: the entrywise ℓ1 norm on the orthogonal group has spurious local minima

Folder: [givens-l1-spurious-local-minima](givens-l1-spurious-local-minima) · [Write-up](givens-l1-spurious-local-minima/writeup.md)

- **Question.** T. Frerix and J. Bruna, *Approximating orthogonal matrices with effective Givens factorization* (ICML 2019, arXiv 1905.05796), minimise f(U) = ‖U‖₁/d over O(d) by Givens coordinate descent and write in Section 6: "we conjecture that the landscape of f does have spurious local minima."
- **Result.** True for every d ≥ 7. With W the 7×7 circulant weighing matrix with first row (1, −1, −1, 0, −1, 0, 0), U = W/2 ⊕ I_{d−7} is a strict local minimum of ‖·‖₁ on O(d), with ‖U‖₁ = d + 7 against the global minimum d. So greedy Givens descent started at or near U stalls. For d ≤ 3 there are no spurious local minima (by hand); d = 4, 5, 6 stay open.
- **How it is proved.** The first-order term vanishes because U·sign(U)ᵀ is symmetric, and the zero entries of U see every skew direction: a 21×21 integer matrix has determinant −65536, so the ℓ1 mass on the zeros grows linearly while the remainder is quadratic.
- **Lean.** `L1O.main` proves the statement for every d ≥ 7 (a neighbourhood in O(d) itself, entrywise), `L1O.strict_local_min` the block form with an explicit radius, and `L1O.global_min` the global minimum d. The d ≤ 3 remark is by hand.
- **Earlier claims.** We found no earlier proof.

### 270. Echzell et al.: one-versus-one Schelling games on regular graphs, the jump threshold is 1/(Δ−1)

Folder: [schelling-one-versus-one-jump-cycle](schelling-one-versus-one-jump-cycle) · [Write-up](schelling-one-versus-one-jump-cycle/writeup.md)

- **Question.** Echzell, Friedrich, Lenzner, Molitor, Pappik, Schöne, Sommer and Stangl, *Convergence and Hardness of Strategic Schelling Segregation* (WINE 2019, arXiv 1907.07513), conclusion: "It remains open whether IRD always converge for the 1-1-SSG with τ ∈ (1/Δ, 6/Δ), and for the 1-1-JSG with τ ∈ (1/Δ, 2/Δ)." In the one-versus-one games an agent compares its own-type neighbours only with the largest group of one other type.
- **Result.** Jumps: on every Δ-regular graph with Δ ≥ 3, improving jumps always stop for 0 < τ ≤ 1/(Δ−1); for every Δ ≥ 4 and every τ above 1/(Δ−1) a connected Δ-regular graph has an improving response cycle of six jumps. So for Δ ≥ 4 the jump range is settled. For Δ = 3, τ in (1/2, 2/3) stays open, and so does τ = 2/3, which neither of the paper's statements covers. Swaps: improving swaps always stop for 0 < τ ≤ 2/Δ. They stay open between 2/Δ and the cycle threshold, which is 6/Δ in the paper and 5/(Δ−1) in Molitor's dissertation (smaller when Δ ≥ 7).
- **How it is proved.** The number of same-type edges never falls along improving moves below these thresholds; for jumps, a move that keeps it fixed leaves a vertex that stays empty forever, and for swaps every improving swap raises it. The cycles come from a 9-vertex 4-regular graph, padded with extra agents and copies for larger Δ.
- **Lean.** `JSGGap.no_improving_cycle` and `JSGGap.fip` (jumps), `JSGGap.swap_no_improving_cycle` and `JSGGap.swap_fip` (swaps) on any finite Δ-regular graph; `JSG11.irc_regular` with `JSG11.GH_connected` (Δ ≥ 5) and `JSG11.irc4` with `JSG11.G4_connected` (Δ = 4) for the cycles.
- **Earlier claims.** We found no earlier proof. Molitor's dissertation (read in part) improves the swap cycle bound to 5/(Δ−1) but does not treat these ranges.

### 277. Li, Narayanan, Opatrny and Xu: difference-seeking swap games on cylinders and tori have price of anarchy t/(t−1)

Folder: [diversity-swap-games-poa-cylinder-torus](diversity-swap-games-poa-cylinder-torus) · [Write-up](diversity-swap-games-poa-cylinder-torus/writeup.md)

- **Question.** Y. Li, L. Narayanan, J. Opatrny and Y. T. Xu, *Diversity-seeking swap games in networks* (AAMAS 2025; arXiv 2502.13375). Agents of t types sit on the vertices of a graph; under the difference-seeking utility U# each agent counts its neighbours of another type, and two agents of different types swap when both strictly gain. Table 1 leaves a gap for U# on cylinders and tori, in both the social-welfare and the colourful-edges entries: "Except the PoA of CE for U# on cylinders and tori, all other bounds are tight." For t ≥ 3 the paper proves t/(t−1) ⪅ PoA ≤ t/(t−7/3) on cylinders and t/(t−1) ⪅ PoA ≤ min{t/(t−13/4), 4t/(3(t−1))} on tori (Theorems 5.8(b) and 5.9(b)).
- **Result.** On every 3- or 4-regular graph, in every swap equilibrium the number of same-type neighbour pairs, counted from both ends, is at most δK, where K is the size of the largest type. So the price of anarchy for social welfare and for colourful edges is at most n/(n−K), which is t/(t−1) for tk equitable agents. With the paper's lower bounds, the price of anarchy is t/(t−1) on cylinders and tori for every t ≥ 3. Degree 5 and higher stay open.
- **How it is proved.** The no-swap condition, with its adjacency term, is combined with a case analysis on the largest number of same-type neighbours a vertex has; each case ends with a type whose edges to every other type outnumber that type's own same-type edges.
- **Lean.** `DSG.main_bound` (every 3- or 4-regular finite graph, any number of types), `DSG.poa_equal_classes`, and `DSG.cylinder_poa` and `DSG.torus_poa` on C\_m □ K\_2 and C\_m □ C\_n, with the game defined from scratch. The matching lower bounds t/(t−1) are the paper's and are not in Lean.
- **Earlier claims.** We found no earlier proof. The one paper citing the source, on variety-seeking jump games, does not treat it. arXiv has only version 1, and we found no journal version beyond the AAMAS paper.

### 284. Kreczman, Prigioniero, Rowland and Stipulanti: the k-ranks of periodic sequences for two families of periods not coprime to k

Folder: [periodic-sequences-automatic-rank-values](periodic-sequences-automatic-rank-values) · [Write-up](periodic-sequences-automatic-rank-values/writeup.md)

- **Question.** S. Kreczman, L. Prigioniero, E. Rowland and M. Stipulanti, *Magic numbers in periodic sequences* (WORDS 2023, LNCS 13899; arXiv 2304.03268). The k-rank of a sequence is the size of its k-kernel, the number of states of a minimal automaton-type description. Their Theorem 1 gives the possible k-ranks of sequences of least period ℓ when gcd(k, ℓ) = 1; for the general case they write that it "looks more intricate" and that they are "currently working on the generalization".
- **Result.** Two more families, a partial answer. Theorem A: for ℓ = ab with 1 < a, a dividing k and b coprime to k, the ranks are exactly the numbers 1 + b₁d₁ + … + b\_r d\_r with 1 ≤ r ≤ a, each b\_i dividing b, d\_i dividing the order of k modulo b\_i, lcm(b₁, …, b\_r) = b, excluding r = 1 with b = 1. This covers every squarefree period. Theorem B: for ℓ = k^m the ranks form the whole interval [m + 2, 1 + k + … + k^m]. Computed examples outside both families (k = 2, ℓ = 12 gives [5, 22] ∪ {24, 27}) show the general answer has neither shape; it stays open.
- **How it is proved.** For Theorem A, the Chinese remainder theorem splits a sequence into a fibres, and the kernel becomes a union of orbits of an affine group acting on them; orbit sizes are b′d with d dividing the order of k modulo b′, and all combinations occur. For Theorem B, a position where the sequence is not k^(m−1)-periodic gives the lower bound, and an induction over the k subsequences fills the interval.
- **Lean.** `PerRank.theoremA` and `PerRank.theoremB`, with sequences, least periods, the k-kernel and its size defined from scratch, state both set equalities in full.
- **Earlier claims.** None found, including the three citing works and the authors' later papers.

### 293. Lin et al.: the skewness-of-score identifiability theorem for heteroscedastic symmetric noise fails as printed

Folder: [heteroscedastic-symmetric-noise-pearson-vii-nonidentifiable](heteroscedastic-symmetric-noise-pearson-vii-nonidentifiable) · [Write-up](heteroscedastic-symmetric-noise-pearson-vii-nonidentifiable/writeup.md)

- **Question.** Y. Lin, Y. Huang, W. Liu, H. Deng, I. Ng, K. Zhang, M. Gong, Y.-A. Ma and B. Huang, *A Skewness-Based Criterion for Addressing Heteroscedastic Noise in Causal Discovery* (ICLR 2025, [arXiv:2410.06407](https://arxiv.org/abs/2410.06407)). For the heteroscedastic symmetric noise model Y = f(X) + σ(X)N, their Theorem 1 says the score's Y-component has zero skewness (part 1) and, under Assumption 1, the X-component has non-zero skewness (part 2), so the causal direction is identifiable. We read the arXiv versions (v1 and v2 agree); the OpenReview camera-ready version was not read.
- **Result.** Part 2 fails as printed. Assumption 1 uses C = σ′/σ² where the derivative of u = (y − f)/σ gives −σ′/σ; this is a coefficient slip, and the method itself is not in question. With the printed coefficient there are models that meet every stated condition and Assumption 1 yet have zero skewness in the X-direction too, since they are heteroscedastic symmetric noise models in both directions. With the coefficient corrected, Assumption 1 is exactly the conclusion of part 2, so the corrected theorem assumes its own conclusion. Small.
- **How it is proved.** The counterexamples are the distributions with Pearson VII (Student-type) conditionals of Arnold, Castillo and Sarabia: p ∝ Q(x, y)^(−ν) with Q quadratic in each variable, here Q = 1 + x + x² + y² + 2x²y² and ν = 2. Completing the square in y or in x writes the law as a location-scale model with symmetric noise in either direction, so both skewnesses are 0. After rescaling Y by k, the printed Assumption 1 integral is a cubic in 1/k whose leading coefficient is a positive multiple of 56√2 − 45√3 > 0, so the cubic vanishes for at most three values of k.
- **Lean.** `lean/SkewnessCounterexample.lean` has the two factorisations, the integrability and σ bounds, the sign of 56√2 − 45√3 and the step that a cubic with non-zero leading coefficient is non-zero for some k > 0. **Not complete:** the zero skewness (symmetry of the conditionals, with Fubini), the exact value of the rational integral (sympy) and the noise moments are by hand or by computer algebra.
- **Earlier claims.** None found, in GitHub code, issue and README searches (including the authors' surnames), preprint indexes, and all ten works citing the paper in OpenAlex. A recent paper (arXiv 2511.14441) lists as non-identifiable location-scale classes only Gaussian, exponential-family and uniform or continuous-Bernoulli noise.

### 294. Carpi, D'Alessandro, Ibarra and McQuillan: a language with a rational commutative characteristic series whose complement's series is not rational

Folder: [rational-series-complement-not-rational](rational-series-complement-not-rational) · [Write-up](rational-series-complement-not-rational/writeup.md)

- **Question.** A. Carpi, F. D'Alessandro, O. H. Ibarra and I. McQuillan, *Relationships between bounded languages, counter machines, finite-index grammars, ambiguity, and commutative regularity* (Theoret. Comput. Sci. 2021; [arXiv:2212.03359](https://arxiv.org/abs/2212.03359)), Section 9, Question 1: "Does there exist a language with a rational characteristic series, whose complement does not have a rational characteristic series?" The commutative characteristic series of L counts, for each (i, j), the words of L with i letters a and j letters b. A related problem is in Section 7 of Carpi and D'Alessandro (IJFCS 32, 2021): a rational series bounded by the multinomial coefficients (their condition (13)) that is not the characteristic series of a regular set.
- **Result.** Yes, to both. With a\_n = Re (1+2i)^n, let K take exactly 2a\_n² words from the class (4n, 4n) of a regular set J that meets that class in 16^n words, and let L be the complement of K. Then the series of L is rational and the series of K is not. If the series of L were that of a regular R, the complement of R would give K's series, so L's series satisfies (13) but is the series of no regular language. Modest.
- **How it is proved.** The series of L is the sum of the series of the complement of J and a series with weight 16^n − 2a\_n² on one word per class; that sequence is N-rational, with an explicit 9×9 nonnegative integer matrix. For K, summing over words of length 8n would make 2a\_n² = uP^nv for a nonnegative integer matrix P. A pigeonhole argument on zero patterns gives a shift bound u P^(m+p) v ≤ C u P^m v, and the irrationality of arccos(1/√5)/π (from a\_n and b\_n mod 5) makes a\_n² arbitrarily small relative to a\_(n+p)², a contradiction. This is an elementary form of the classical dominant-root obstruction for N-rational sequences (Berstel; Soittola; Béal–Perrin).
- **Lean.** `CRS.main` and `CRS.main_regular` in `lean/RationalComplement.lean`, with characteristic series, rational commutative series (commutative images of N-weighted automata) and deterministic automata defined from scratch; `CRS.mainE` and `CRS.main_regularE` state the same over N ∪ {∞} (Mathlib's ℕ∞), as in the paper, through `CRS.cratE_iff`: a finite-valued series is rational over ℕ∞ exactly when it is rational over N.
- **Earlier claims.** None found, in GitHub issue, code and README searches (including the authors' surnames), preprint indexes, and the works citing both sources; the IJFCS 2021 paper still lists the related problem as open.

### 304. Currie: for two of Thue's classes of square-free ternary words, testing a morphism on factors of length 5 is enough, and 5 is optimal

Folder: [currie-squarefree-test-length-five](currie-squarefree-test-length-five) · [Write-up](currie-squarefree-test-length-five/writeup.md)

- **Question.** J. D. Currie, *Finite test sets for morphisms which are square-free on some of Thue's square-free ternary words* ([arXiv:1902.05651](https://arxiv.org/abs/1902.05651); J. Integer Sequences 22 (2019), Article 19.8.2). For an infinite square-free ternary word w avoiding {aba, cbc} or {aba, aca}, his Theorem 1 says a non-erasing morphism f has f(w) square-free if and only if f is square-free on the factors of w of length at most 7 (8 in the journal version). Problem 1 of the arXiv version: "Is the constant 7 in Theorem 1 optimal?"
- **Result.** No: length 5 is enough, for both classes, and 5 is optimal. The morphism a ↦ A, b ↦ B, c ↦ CDJBABCJ is square-free on all factors of length at most 4, but f(cbabc) contains a square, and cbabc occurs in every infinite word of either class. Modest.
- **How it is proved.** Currie's proof uses length 7 in one place (his Lemma 5). With three inner letters, his Lemmas 3 and 4 already need only factors of length 5; with fewer, they pin down the letters around the square, and a case analysis using the finitely many words each class must contain rules out the rest.
- **Lean.** `CU.currie_test_length_five` and `CU.currie_sharp` in the Lake project in `lean/` (about 70 s to build), for both classes and any target alphabet. Currie's lemmas are reproved, not cited, and the unavoidable finite words are found by a kernel-checked search.
- **Earlier claims.** No earlier treatment of Problem 1 found, in GitHub code, issue and README searches (including the author's surname), preprint indexes and the one work citing the paper. Problem 2 of the same paper (the class {aba, bab}) was treated in the MathNotSlop collection (30 Dec 2026), which makes no claim on Problem 1.

### 322. Dybizbański, Furmańczyk and Mkrtchyan: the equitable chromatic spectrum of the block graphs B\_l(n,k) is gap-free

**AI-assisted proof (Claude)** · [Folder](dybizbanski-furmanczyk-mkrtchyan-equitable-spectrum) · [Write-up](dybizbanski-furmanczyk-mkrtchyan-equitable-spectrum/writeup.md)

- **Question.** S. Dybizbański, H. Furmańczyk and V. Mkrtchyan, *Vizing-Goldberg type bounds for the equitable chromatic number of block graphs* ([arXiv:2002.10151](https://arxiv.org/abs/2002.10151)), Question 3.6: is the equitable chromatic spectrum of the block graphs B\_l(n,k) gap-free, that is, is B\_l(n,k) equitably t-colourable for every t ≥ ω = n? (B\_1(n,k) is a clique of size n; B\_l(n,k) hangs k − 1 pendant n-cliques on each simplicial vertex of B\_{l−1}(n,k).)
- **Result.** Yes, for all n, k ≥ 2, l ≥ 1 and t ≥ n. The authors' Theorem 3.3 gave t = n and Hajnal–Szemerédi gives t ≥ Δ + 1; the new range is n < t ≤ k(n − 1). Small.
- **How it is proved.** Colour level by level, keeping the colour classes equitable and the new level's colour counts balanced. At each step the new colours are a transportation problem (each parent supplies (k − 1)(n − 1) slots, each colour demands a balanced amount), solvable by the supply–demand theorem; a round-robin split of each parent's sorted multiset then makes every new clique rainbow.
- **Lean.** Complete: `EQ.question_3_6` in the Lake project in `lean/` (681 lines, from a concrete definition of B\_l(n,k); the transportation step via Hall's theorem in Mathlib). `scripts/construct.py` runs the construction on 1,178 cases.
- **Earlier claims.** None found, in the papers by the same authors and their citers (Furmańczyk–Mkrtchyan arXiv:2402.05289 treats a different family; Lauri arXiv:2608.14517 disproves the gap-one conjecture, a different question), GitHub issue, code and README searches and preprint indexes. We could not read the journal version (Discrete Applied Mathematics 354 (2024) 15–28, *Gap one bounds for the equitable chromatic number of block graphs*), which may contain the question or an answer.

### 331. Manthey and van Rhijn: quenched tour lengths dominate annealed ones in simulated annealing

**AI-assisted proof (Claude)** · [Folder](simulated-annealing-quenched-dominates-annealed) · [Write-up](simulated-annealing-quenched-dominates-annealed/writeup.md)

- **Question.** B. Manthey and J. van Rhijn, *Towards a lower bound for the average case runtime of simulated annealing on TSP* ([arXiv:2208.11444](https://arxiv.org/abs/2208.11444), 2022), Conjecture 5.1: for random TSP on K<sub>n</sub> with i.i.d. uniform edge weights, at every inverse temperature β the quenched tour length (weights drawn first, then a tour from the Gibbs measure) stochastically dominates the annealed one (density proportional to e<sup>−βj</sup> times the density of one tour's length). The paper proves n = 3 and gives numerical evidence.
- **Result.** True for every n ≥ 3 and β > 0. More generally it holds for any finite family of edge sets of equal size and any i.i.d. edge weights, discrete ones included. For log-concave weight densities the two laws are even ordered in likelihood ratio. Small to modest.
- **How it is proved.** Tilting the weights of one tour by e<sup>−βw</sup> gives a product measure under which that tour's length has the annealed law. The quenched tail is a sum over tours of expectations of the product of two nondecreasing functions of the weights (the tail indicator and the reciprocal partition function), and Harris' inequality splits each product.
- **Lean.** Not complete: by hand; a Lean proof is in progress.
- **Earlier claims.** None found, in GitHub issue, README and code searches (the arXiv id, the authors with the topic), preprint indexes, other public collections of results, and the three works citing the paper in OpenAlex.
