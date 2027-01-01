# The numbers B(π) for β-shifts are exactly 1 and the Parry numbers

**AI-assisted proof (Claude)**

Status: proved, and **complete in Lean** (both directions, from the definitions, no hypotheses, standard axioms). The Lean proof uses only the map x ↦ {βx}. The hand proof of Part 2 given first below also uses Elizalde's Theorem 6.1 (arXiv 1008.4167); the section "A direct proof of Part 2" avoids it.

## Question

S. Elizalde, *Permutations and β-shifts*, J. Combin. Theory Ser. A 118 (2011), arXiv 1008.4167.

- For β > 1, let M_β(x) = {βx} on [0,1).
- A permutation π ∈ S_n is *allowed* if some x has orbit x, M_β x, …, M_β^{n−1} x in the relative order π.
- B(π) = inf{β > 1 : π is allowed}.

At the end of Section 6 Elizalde writes: "One of them is to describe which algebraic numbers are obtained in this way, and what are the accumulation points." For the negative β-transformation, Charlier and Steiner (arXiv 1702.00652, IJFCS 2018, Theorem 4) showed that the values B⁻(π) are exactly the "Yrrap numbers". They add: "The corresponding question for B⁺(π) is an open problem of Elizalde."

A **Parry number** is a β > 1 whose greedy β-expansion of 1, d_β(1), is finite or eventually periodic.

## Result

**Theorem.** {B(π) : n ≥ 1, π ∈ S_n} = {1} ∪ {Parry numbers}.

The inclusion "every B(π) is 1 or a Parry number" is known: it follows from Elizalde's 2011 theorem and is stated in É. Charlier's survey *Permutations and shifts* (DLT 2016), Theorem 10. Our Part 1 is a self-contained proof of that known statement. We add that every Parry number occurs (Part 2), which we did not find in earlier work. For β < 2 we also show, by hand, which values occur on S_n for each n (Theorem 2 below).

Since Parry numbers are dense in (1, ∞), every β ≥ 1 is an accumulation point. This part is immediate.

Together these answer both parts of Elizalde's question: which numbers occur, and what the accumulation points are.

## Notation from Elizalde's paper

- For a word v over {0,1,2,…}, b̂(v) is the root β ≥ 1 of π_β(v) := Σ_{i≥1} v_i β^{−i} = 1.
- b(w) = sup_i b̂(w_{i→}), where w_{i→} = w_i w_{i+1} ⋯.
- A word w *induces* π if its shifts w_{1→}, …, w_{n→} (in lexicographic order) are ordered as π.
- Prop. 4.5: B(π) = inf{b(w) : w induces π}.
- ζ(π) = z_1 ⋯ z_{n−1} is computed by the bar rule quoted in Section 5 of the paper:
  1. List z_{π^{−1}(1)}, …, z_{π^{−1}(n)} and delete z_n.
  2. Put a bar between neighbours z_i z_j (z_i on the left) if π(i+1) > π(j+1).
  3. Put one extra bar at the front if π(n) = 1 and π(n−1) = 2.
  4. Each z_i is the number of bars to its left.
- Write c = π(n), ℓ = π^{−1}(n), and k = π^{−1}(c−1) if c ≠ 1.
- **Theorem 6.1 (Elizalde).**
  - If c = 1, B(π) is the root ≥ 1 of p_{z_ℓ⋯z_{n−1}}, where p_{u_1⋯u_r}(β) = β^r − u_1β^{r−1} − ⋯ − u_r.
  - If c ≠ 1 and ℓ < k, and π does not end in 12⋯c, B(π) is the root of p_{z_ℓ⋯z_{n−1}} − p_{z_ℓ⋯z_{k−1}}.

  A short computation turns these into:
  - c = 1: B(π) = b̂(z_ℓ⋯z_{n−1} 0^∞).
  - c ≠ 1, ℓ < k: B(π) = b̂(A P^∞) with A = z_ℓ⋯z_{k−1} and P = z_k⋯z_{n−1}.

  For the second, p_{AP} = p_A, divided by β^{|A|+|P|}, reads (1 − A/β^{|A|})(1 − β^{−|P|}) = P/β^{|A|+|P|}, where A and P also stand for the numbers Σ a_i β^{|A|−i} and Σ p_i β^{|P|−i}. That is 1 = π_β(A P^∞).

**Parry's criterion.** A sequence c of non-negative integers is the greedy β-expansion of π_β(c) ∈ [0,1] if and only if π_β(σ^j c) < 1 for every j ≥ 1.

## Part 1: every value B(π) > 1 is a Parry number

(Known: Elizalde 2011, as stated in Charlier's DLT 2016 survey, Theorem 10. The proof below is self-contained.)

This part uses only the definition of B(π) and the map T(x) = {βx}. It needs no bar rule and none of Elizalde's words. The details below are the ones checked in Lean.

**Lemma 1.** Let β > 1. Let v be a bounded, eventually periodic sequence of non-negative integers with π_β(v) = 1 and π_β(σ^j v) ≤ 1 for all j. Then the orbit of 1 under T is finite, so β is a Parry number.

*Proof.* Follow the orbit of 1 along v. Write r_k = T^k(1) and V_j = π_β(σ^j v).

- If V_j < 1 for every j ≥ 1, then r_k = V_k for every k. Indeed r_{k+1} = {β V_k} = {v_k + V_{k+1}} = V_{k+1}. The V_k take finitely many values, since v is eventually periodic.
- Otherwise let d ≥ 1 be least with V_d = 1. Then r_k = V_k for k < d, and r_d = {v_{d−1} + 1} = 0. So the orbit is finite. ∎

**Proposition 1.** If β = B(π) > 1 for some π ∈ S_{N+1}, then β is a Parry number.

*Proof.*

*Setup.* Take a realisation at β′ with points x_0, …, x_N, digits e_i = ⌊β′x_i⌋ (i < N), and last point t = x_N. Then x_i = X_i(β′, t) := Σ_{k=i}^{N−1} e_k β′^{−(k−i+1)} + β′^{−(N−i)} t.

Conversely, fix a digit string e. If t satisfies the *strict system*
- t ≥ 0,
- X_i < 1 for all i,
- X_i < X_j whenever π(i) < π(j),

then x = X_0 realises π at β′.

*The strict system fails at β.* Suppose it held at β for some t. Each inequality is strict and continuous in β′, so it would also hold at some β′ ∈ (1, β). That contradicts the definition of B(π).

*A limit point.* Take realisations at β_m ↓ β (they exist, since β is an infimum). Digits are at most ⌊β_0⌋, so pass to a subsequence with one digit string e. Then pass to a further subsequence with t_m → t* ∈ [0,1]. Write Y_i = X_i(β, t*). In the limit, t* ≥ 0, Y_i ≤ 1, and Y_i ≤ Y_j whenever π(i) < π(j).

Every inequality is affine in t. In t, the constraint X_i < 1 and the constraints X_i < X_j with j < i are upper bounds; the constraints with i < j are lower bounds. This is because the coefficient of t in X_i is β^{−(N−i)}, which increases with i.

- **Step 1.** Some upper constraint is tight at t*. Otherwise t slightly above t* solves the strict system at β.
- **Step 2.** Either t* = 0, or some lower constraint is tight at t*. Otherwise t slightly below t* solves the strict system.

*A combinatorial fact.* Take any realisation at β_m, and i, j < N with π(i) < π(j) and e_i = e_j. Then π(i+1) < π(j+1), because T is increasing on a digit class.

*Following equal points.* Suppose Y_p = Y_q with p < q.
- If e_p = e_q, then Y_{p+1} = Y_{q+1}, and the order relation moves to (p+1, q+1) by the combinatorial fact.
- If e_p ≠ e_q, then Y_{p+1} − Y_{q+1} = e_q − e_p, which has absolute value at least 1. So one of these points is 1 and the other is 0. A point equal to 0 forces every later point, t* included, to be 0.

So a tight order constraint gives one of two things:
- a point equal to 1, together with t* = 0;
- a point a < N with Y_a = t*, on the same side of point N as the original pair.

Hence:
- (S1) some Y_k = 1, or some c < N with Y_c = t* and π(c) > π(N);
- (S2) t* = 0, or some a < N with Y_a = t* and π(a) < π(N).

*Case A: some Y_k = 1.* Let v = e_k ⋯ e_{N−1} followed by 0^∞ if t* = 0, or by (e_a ⋯ e_{N−1})^∞ if Y_a = t*. The periodic word has value t*, because t* is the unique fixed point of its block. Every tail of v has value equal to some Y_i ≤ 1 (or 0), and v has value Y_k = 1. Lemma 1 gives that β is Parry.

*Case B: all Y_i < 1.* Then (S1) gives c.
- If t* = 0, then Y_c = 0, so e_c = ⋯ = e_{N−1} = 0. At β_m this gives X_c = t_m β_m^{−(N−c)} ≤ t_m. But π(c) > π(N) requires X_c > t_m. Contradiction.
- If Y_a = t* = Y_c, then the orbit of t* under T_β runs through the Y_i of each periodic block, since all lie in [0,1). So the words (e_a ⋯ e_{N−1})^∞ and (e_c ⋯ e_{N−1})^∞ are both the digit sequence of t*, and they are equal. Their common value F at β_m is the fixed point of both blocks. Then X_a < t_m forces F < t_m, and t_m < X_c forces t_m < F. Contradiction. ∎

*Remark.* Part 1 can also be read off Elizalde's Props 5.3, 5.4 and 5.7: the words there give an eventually periodic v with b̂(v) = B(π) and all tails ≤ 1 (after a limit in the case of Thm 5.7), and Lemma 1 applies. The proof above avoids that.

## Part 2: every Parry number is a value B(π)

Let β be a Parry number and D = ⌊β⌋ ≥ 1. Either

- (i) d_β(1) = t = t_1⋯t_m is finite with t_m ≥ 1, or
- (ii) d_β(1) = a = u p^∞ is infinite, written with the shortest preperiod and the shortest period.

In case (ii):

- u is non-empty. If d_β(1) were purely periodic, σ^{|p|}d_β(1) = d_β(1) would be a proper tail of value 1.
- p is not all zeros.
- p is not D^{|p|}. The tail D^∞ has value D/(β−1) > 1.

The first letter is D in both cases.

**The prefix.** Let L ≥ 3, and let L also exceed the longest run of zeros in t (or in u p p). Set

x = 0^L y, with y = (1 0)(2 0)⋯((D−1) 0) · (0 (D−1))(1 (D−1))⋯((D−2)(D−1)) when D ≥ 2,

and y empty when D = 1. In both cases x ends with the letter D−1.

**The word and the pattern.**

- (i) w = x t 0^∞ and n = |x| + m + 1.
- (ii) w = x u p^M D^∞ with M large, and n = |x| + |u| + |p| + 1.

Let π be the pattern induced by w. "Point i" means the shift w_{i→}. Put ℓ₀ = |x| + 1; point ℓ₀ is "T1".

**Facts.**

- **F1. The points 1, …, n are distinct.** Two equal shifts would make w periodic from the earlier index on. In (i) that forces that shift to be 0^∞, but only point n is 0^∞. In (ii) it forces D^∞, which is none of the first n points.
- **F2. Point ℓ₀ is the largest.**
  - Prefix points start with a letter ≤ D−1 < D.
  - The proper tails of d_β(1) are lexicographically smaller than it (Parry). In (ii), take M large.
- **F3. Every digit 0, 1, …, D is the first letter of some point in 1, …, n−1 other than point n.**
  - The prefix contains 0, and the letters 1, …, D−1 (in the pairs (k 0)).
  - T1 starts with D.
- **F4. Condition C_k holds for each k = 1, …, D:** some point X with first letter k−1 and some point Y with first letter k satisfy σX > σY, where σ moves to the next point.
  - For k ≤ D−1, take X = the point beginning "(k−1)(D−1)" and Y = the point beginning "k 0". Then σX starts with D−1 ≥ 1 and σY starts with 0.
  - For k = D, take X = the last prefix point (D−1)·T1 and Y = T1. Then σX = T1 > σY = point ℓ₀+1, by F2.
- **F5. Where the smallest points sit.**
  - (i) Point n = 0^∞ is the smallest, so c = 1. The point 0^L y t⋯ lies between 0^∞ and point n−1 = t_m 0^∞, so π(n−1) ≠ 2.
  - (ii) The point 0^L y u⋯ is the global minimum, because no other point begins with L zeros. (When D ≥ 2, y contains the run "0 0" where ((D−1) 0) meets (0 (D−1)); this is why L ≥ 3 is needed.)
- **F6. (ii) only: point n lies directly above point k₀ = ℓ₀ + |u| in rank.**
  - Point k₀ = p^M D^∞ and point n = p^{M−1} D^∞. Point n is larger because D^∞ > p D^∞, which holds since p ≠ D^{|p|}.
  - Every other point agrees with p^∞ on a bounded prefix only:
    - the tails σ^i a with 0 < i < |u| are not purely periodic, by minimality of the preperiod;
    - the rotations of p^∞ differ from p^∞, since p is primitive;
    - a prefix point followed by u p^∞ is not purely periodic.
  - So for M large no point lies between points k₀ and n. Hence c = π(n) ≥ 2, k = π^{−1}(c−1) = k₀ > ℓ = ℓ₀.
- **F7. (ii) only: π does not end in 12⋯c.** If it did, the rank-1 point would sit at position n−c+1, and every later position would have value ≤ c. By F5 the rank-1 point is a prefix point, at a position m ≤ |x| < ℓ₀. So position ℓ₀ comes after it, but π(ℓ₀) = n > c (by F2 and c ≤ n−1), a contradiction.

**Lemma 2. ζ(π) = w_1 ⋯ w_{n−1}.**

*Proof.* Apply the bar rule to the points 1, …, n−1 in rank order (point n deleted).

- *Same first letter.* Two rank-neighbours X < Y with the same first letter have σX < σY. So no bar falls inside a class of equal first letters.
- *Different first letters.* By F3 the classes for 0, …, D are all non-empty. So rank-neighbours with different first letters are the top of class k−1 and the bottom of class k, for some k.
  - The top of class k−1 has the largest successor in its class, hence a successor ≥ σX.
  - The bottom of class k has the smallest successor in its class, hence a successor ≤ σY.
  - By F4, σX > σY, so there is a bar there.
- *The extra front bar.* It does not occur: in (i) π(n−1) ≠ 2, and in (ii) π(n) ≥ 2.
- *The lowest entry.* It starts with 0 and has no bar to its left.

So each z_i is the number of class boundaries below point i, which is w_i. ∎

**Proposition 2.** B(π) = β.

*Proof.*

- (i) c = 1 and ℓ = ℓ₀. Theorem 6.1 with Lemma 2 gives B(π) = b̂(t 0^∞). Since t = d_β(1), that equals β.
- (ii) c ≥ 2, ℓ = ℓ₀ < k = ℓ₀ + |u|, and π does not end in 12⋯c. Theorem 6.1 with Lemma 2 gives B(π) = b̂(u p^∞) = b̂(d_β(1)) = β. ∎

Propositions 1 and 2, together with B(π) = 1 for π = 12⋯n, prove the Theorem.

## A direct proof of Part 2 (the one checked in Lean)

This route uses only the map T(x) = {βx}. It does not use Elizalde's Theorem 6.1 or the bar rule.

Notation:

- D = ⌊β⌋.
- r_k = T^k(1) and c_k = ⌊β r_k⌋, so c = d_β(1).
- Case (i): r_m = 0 for some m (take m least).
- Case (ii): r_k ≠ 0 for every k. Take i₀ least with r_{i₀+s} = r_{i₀} for some s ≥ 1, and p least such s. Then i₀ ≥ 1.
- Prefix: x = (1 0)(2 0)⋯((D−1) 0)(0 (D−1))⋯((D−2)(D−1))(D−1). Every letter is ≤ D−1, and x ends with D−1.
- Word: A = x·c, with ℓ₀ = |x|.
- The pattern has n = ℓ₀ + N + 1 points, where N = m in case (i) and N = i₀ + p in case (ii).

**Digit lemma.** Suppose two orbits have the same order on points 0, …, n−1. Suppose also that in the first orbit, for each k = 1, …, D, some point X of digit k−1 and some point Y of digit k satisfy T Y < T X. Then every digit of the second orbit (at points with a successor) is at least the digit of the first orbit.

*Proof.* Induction on k. Compare the top point of digit ≤ k−1 with the bottom point of digit ≥ k. Their successors are reversed, because T is increasing on each digit class. So the second orbit's digits strictly increase across that boundary.

The pairs (X, Y) come from the prefix:

- For k ≤ D−1, take ((k−1)(D−1), k 0).
- For k = D, take the last prefix point and point ℓ₀. Here T(point ℓ₀) < point ℓ₀ because β′ < D+1.

**Lower bound.** Take any realisation at b ≤ β, with digits e ≥ A.

- Case (i): point ℓ₀ is at least V_b(c_0⋯c_{m−1}, 0) ≥ V_β(c_0⋯c_{m−1}, 0) = 1. This contradicts point ℓ₀ < 1.
- Case (ii): the pattern puts point ℓ₀+i₀ below point n−1. Then:
  - point n−1 is above the b-value of p^∞;
  - point ℓ₀+i₀ is at least that value;
  - point ℓ₀ is at least the b-value of u p^∞, which is ≥ its β-value, which is 1.

  This again contradicts point ℓ₀ < 1.

**Upper bound.** No single word works near β in case (ii). Any realising word has T1 lexicographically above d_β(1), so its value at β is above 1. So for each β′ > β, take:

- x₀ = V_{β′}(x u p^{m}, z) with z = r_{i₀} + δ, where δ = (1 − max_{j≥1} r_j)/2;
- m large, depending on β′.

Every suffix value is < 1:

- The prefix needs only digits ≤ D−1 and D ≤ β < β′.
- The suffixes starting at j ≥ 1 of the d-part are at most r_j + δ < 1.
- The suffix at j = 0 is at most F(β′) + 1/β′^{K}, where F(β′) = V_{β′}(u, value of p^∞) < 1.

So the orbit of x₀ has digits A on the whole window. The first n points are then ordered by first differences of the tails of A, at offsets below the window. This holds for all pairs but one: the pair (ℓ₀+i₀, n−1) is ordered by z > value of p^∞.

Distinct tails come from the minimality of m, or of i₀ and p. Equal digit sequences from two orbit points of 1 force equal points.

So one permutation is realised at every β′ > β and at no b ≤ β. By definition, B(π) = β. In case (i) the same word x c works for every β′ > β.

## How many points each value needs (β < 2)

This section is proved by hand. It is not in the Lean files.

For a Parry number β, let N(β) be the length of d_β(1) when it is finite, and its preperiod plus its period (smallest possible) when it is infinite. For example N(golden ratio) = 2 (d(1) = 11) and N = 5 for d(1) = 1(0010)^∞.

**Theorem 2.** Let n ≥ 2.
1. (All β.) If π ∈ S_n and B(π) > 1, then N(B(π)) ≤ n − 1.
2. (β < 2.) If β ∈ (1, 2) is a Parry number with N(β) ≤ n − 1, then β = B(π) for some π ∈ S_n.

So for β < 2 the values of B on S_n are exactly the Parry numbers with N(β) ≤ n − 1. This confirms the pattern seen in the tables for n ≤ 6. For β > 2 part 2 fails: d_β(1) = 2001 has N = 4 but first appears at n = 6.

*Proof of 1.* Use the proof of Proposition 1 with N = n − 1. Only Case A occurs, and there v = e_k ⋯ e_{N−1} followed by 0^∞, or by (e_a ⋯ e_{N−1})^∞.
- If v ends in 0^∞, v is finite of length at most N − k.
- If a ≥ k, v has preperiod a − k and period N − a, so preperiod plus period is N − k.
- If a < k, v = (e_k ⋯ e_{N−1} e_a ⋯ e_{k−1})^∞ is purely periodic with period N − a.

In every case v has "preperiod plus period" (or finite length) at most N. Now follow Lemma 1.
- If every tail V_j (j ≥ 1) is below 1, the orbit of 1 is read off v, so d_β(1) = v. The greedy expansion is characterised by "value 1, all proper tails below 1". So N(β) ≤ N.
- Otherwise the first d ≥ 1 with V_d = 1 is at most the preperiod plus period of v, because the tails repeat from then on. Then d_β(1) = v_0 ⋯ v_{d−1} is finite, so N(β) = d ≤ N. ∎

*Proof of 2.* Here every β′ < 2 has digits 0 and 1 only. Two standard facts about the greedy expansion e(y) of y ∈ [0, 1) are used: y < y′ iff e(y) < e(y′) lexicographically; and every shift of e(y) is lexicographically below the quasi-greedy expansion d*_{β′}(1), which increases strictly with β′.

*Key observation: for β′ ≤ 2, a pattern fixes the digits.* If a point y > 0 of an orbit has digit 0, the next point is β′y > y. If it has digit 1, the next point is β′y − 1 < y, since y(β′ − 1) < 1. So in any realisation of π at any β′ ≤ 2, the digit of the i-th point is 1 exactly when π(i+1) < π(i) (a descent). The pattern alone fixes the first n − 1 digits.

*The pattern.* For β′ slightly above β and ε > 0 small enough, let π_{β′} be the pattern of the first n points of the orbit of x = 1 − ε at β′. Its first N = N(β) digits are those of d*_{β′}(1), which tend to d_β(1) as β′ ↓ β. There are finitely many patterns, so one π occurs for β′ arbitrarily close to β. Then B(π) ≤ β. It remains to show that π is not realised at any β″ ≤ β. Take a realisation at β″ with points y_0, y_1, …; by the key observation its digits agree with those of x at β′.

- *d_β(1) = t finite, of length N.* The first N digits of y_0 are t. So e(y_0) ≥ t 0^∞ = d_β(1) > d*_β(1). But e(y_0) < d*_{β″}(1). So d*_{β″}(1) > d*_β(1), and β″ > β.
- *d_β(1) = u p^∞ infinite, N = |u| + |p|.* Write d*_{β′}(1) = u p w′ (for β′ close to β). It is above u p^∞, so w′ > p^∞, and hence w′ > p w′: write w′ = p^k q with q not starting with p; then q exceeds p on its first |p| letters, so q > p q. Taking ε small, x_N > x_{|u|} in the orbit of x. So the realisation at β″ has y_N > y_{|u|}. Write e(y_0) = u p e″, where e″ = e(y_N) and p e″ = e(y_{|u|}). Then e″ > p e″ > p p e″ > ⋯, so e″ ≥ p^∞, with equality impossible. Hence e(y_0) > u p p^∞ = d*_β(1). As before, β″ > β.

So B(π) = β, and π ∈ S_n. ∎

*Remarks.*
- Part 2 of Theorem 2 gives B(decreasing permutation of length n) = the root of x^{n−1} = x^{n−2} + ⋯ + 1, since its digits are 1^{n−1}.
- The key observation is what lets N + 1 points suffice here: the construction of Part 2 needs the extra prefix 0^L to pin the digits down, and for β < 2 the descents already do that.
- Computed check: for every Parry β < 2 with N(β) ≤ 7, the pattern of 1 − 10^{−20} at β(1 + 10^{−8}) on N(β) + 1 points has B(π) = β: 137 numbers, no failures (`scripts/lowtest.py`, `scripts/low7.txt`).

## Lean

Folder `lean/` is a Lake project (Mathlib v4.36.0; run `lake exe cache get` and `lake build`, then `lake env lean Check.lean`). It has 6 files, 1,806 lines, and uses standard axioms only. There is no hypothesis anywhere.

Definitions (`BP/Basic.lean`, `BP/Frame.lean`):
- `gT β x = Int.fract (β x)`.
- `Allowed β π`: some x ∈ [0,1) has its first n orbit points in the order π.
- `Bplus π = sInf {β | 1 < β ∧ Allowed β π}`. This is Elizalde's B(π) = inf{β : π ∈ Allow(M_β)}, with M_β : [0,1) → [0,1).
- `IsParry β`: 1 < β and the orbit of 1 under `gT β` is a finite set.

Theorems:
- `BP.values`: {B(π) : π realised for some β > 1} = {1} ∪ {β | IsParry β}. The qualifier matters only because sInf ∅ = 0 in Lean; Elizalde shows every π is realised once β ≥ N(π).
- `BP.parry_is_B` (Part 2): `IsParry β → ∃ n (π : Equiv.Perm (Fin n)), Bplus π = β`.
- `BP.B_is_parry` (Part 1): `1 < Bplus π → IsParry (Bplus π)`.
- `BP.B_one`: B(12) = 1.
- `BP.parry_of_word`: Lemma 1.

## Checks (computed, not part of the proof)

- `scripts/B.py` computes B(π) directly. It splits [0,1) into cylinders on which M_β^i is affine, checks the pattern inequalities on each, and bisects in β.
  - For n = 4 and 5 it reproduces Elizalde's table.
  - For n ≤ 6, every value > 1 is a Parry number whose expansion has preperiod + period ≤ n−1 (`b5.txt`, `b6.txt`, `par.py`, `cmp.py`).
  - For β < 2, the values on S_n (n = 4, 5, 6) are exactly the Parry numbers with N(β) ≤ n−1. Theorem 2 now proves this for every n.
  - A floating-point fault in an earlier version of `B.py` gave B = 1 to nine permutations ending in a long descent, such as 54321. They were rechecked with the fixed script: their values are Parry numbers already in the tables (54321 gives 1.92756, the root of x⁴ = x³ + x² + x + 1). The list of values did not change; only the counts for the value 1 did.
- `scripts/construct.py` and `scripts/bulkcheck.py` build the pattern of Part 2. They check Lemma 2 and F5–F7 for all 15,982 Parry expansions with digits ≤ 4 and preperiod + period ≤ 6 (finite and infinite). No failures.
- `scripts/verify2.py` computes B(π) directly for the constructed π. It gets 2.24698 for 2(01)^∞, 2.10692 for 2001, 1.80194 for 1(10)^∞, 1.38028 for 1001, 2.61803 for 21^∞ and 1.43842 for 1(0010)^∞. These match b̂(d_β(1)).

## Earlier claims

- Part 1 is known: Charlier's DLT 2016 survey *Permutations and shifts*, Theorem 10 (attributed to Elizalde 2011), says "B+(π) is 1 or a Parry number". The survey does not say whether every Parry number occurs.
- Charlier and Steiner (arXiv 1702.00652, IJFCS 2018) still call the question of which numbers occur as B⁺(π) an open problem of Elizalde; Steiner's habilitation thesis says nothing more about it.
- Searched 1 January 2027, no earlier proof of Part 2 found: OpenAlex citers of Elizalde's paper (14), of Elizalde–Moore (arXiv 1512.04479) and of Charlier–Steiner; GitHub issue, README and code searches (arXiv id, title, "beta-shift", "Parry numbers" with "permutations", "shift-complexity"); the public collections of AI-written results we know of; Z. He's preprint index; DataCite.

## Rerunning the checks

In `scripts/`: `python3 B.py 4` and `python3 B.py 5` reproduce Elizalde's tables; `python3 verify2.py "2|01" "2001" "1|10" "1001" "2|1" "1|0010"` computes B(π) for the constructed patterns (preperiod|period); `python3 bulkcheck.py D M` checks the construction for digits ≤ D and preperiod + period ≤ M. `python3 lowtest.py 7` (about ten minutes) checks Theorem 2 (part 2) for every Parry β < 2 with N(β) ≤ 7 (needs mpmath; output as in `low7.txt`).
