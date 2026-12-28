import Mathlib
open Finset BigOperators

noncomputable section
namespace Neme

/-! Rooted binary phylogenetic trees with leaf labels in ℕ. -/
inductive Tr | leaf (x : ℕ) | node (l r : Tr)

/-- Normalized equidistant weightings, given by the height of each branching vertex. -/
def Hts : Tr → Type
  | .leaf _ => Unit
  | .node l r => ℝ × Hts l × Hts r

def lv : Tr → Finset ℕ
  | .leaf x => {x}
  | .node l r => lv l ∪ lv r

def WF : Tr → Prop
  | .leaf _ => True
  | .node l r => WF l ∧ WF r ∧ Disjoint (lv l) (lv r)

def top : (T : Tr) → Hts T → ℝ
  | .leaf _, _ => 0
  | .node _ _, w => w.1

/-- Edge weights below the branching vertices (height differences). -/
def edges : (T : Tr) → Hts T → List ℝ
  | .leaf _, _ => []
  | .node l r, w => (w.1 - top l w.2.1) :: (w.1 - top r w.2.2) :: (edges l w.2.1 ++ edges r w.2.2)

/-- Total length: the edges below branching vertices, plus the edge above the top
vertex, whose weight is minus the top height. -/
def length (T : Tr) (w : Hts T) : ℝ := (edges T w).sum - top T w

def sumH : (T : Tr) → Hts T → ℝ
  | .leaf _, _ => 0
  | .node l r, w => w.1 + sumH l w.2.1 + sumH r w.2.2

/-- Formula (1): the length is the sum of the heights of the branching vertices. -/
theorem formula1 : ∀ (T : Tr) (w : Hts T), length T w = sumH T w
  | .leaf _, _ => by simp [length, edges, top, sumH]
  | .node l r, w => by
    have hl := formula1 l w.2.1
    have hr := formula1 r w.2.2
    simp only [length] at hl hr
    have ht : top (.node l r) w = w.1 := rfl
    simp only [length, edges, sumH, List.sum_cons, List.sum_append, ht]
    linarith

/-- Induced (ultrametric) distance: twice the height of the last common ancestor. -/
def dist : (T : Tr) → Hts T → ℕ → ℕ → ℝ
  | .leaf _, _, _, _ => 0
  | .node l r, w, x, y =>
    if (x ∈ lv l ∧ y ∈ lv r) ∨ (x ∈ lv r ∧ y ∈ lv l) then 2 * w.1
    else if x ∈ lv l then dist l w.2.1 x y else dist r w.2.2 x y

def offsum (f : ℕ → ℕ → ℝ) (S : Finset ℕ) : ℝ :=
  ∑ x ∈ S, ∑ y ∈ S, if x = y then 0 else f x y

/-- Least-squares objective (over ordered pairs of distinct leaves). -/
def Q (D : ℕ → ℕ → ℝ) (T : Tr) (w : Hts T) : ℝ :=
  offsum (fun x y => (D x y - dist T w x y) ^ 2) (lv T)

def cross (D : ℕ → ℕ → ℝ) (A B : Finset ℕ) : ℝ := ∑ x ∈ A, ∑ y ∈ B, D x y
def avg (D : ℕ → ℕ → ℝ) (A B : Finset ℕ) : ℝ := cross D A B / ((A.card : ℝ) * B.card)

/-- The least-squares weighting: each height is half the average cross distance. -/
def lsw (D : ℕ → ℕ → ℝ) : (T : Tr) → Hts T
  | .leaf _ => ()
  | .node l r => ((avg D (lv l) (lv r) / 2, lsw D l, lsw D r) : ℝ × Hts l × Hts r)

/-- NEME score: the length at the least-squares weighting. -/
def score (D : ℕ → ℕ → ℝ) (T : Tr) : ℝ := length T (lsw D T)

theorem score_leaf (D) (x : ℕ) : score D (.leaf x) = 0 := by
  simp [score, formula1, sumH]

/-- Formula (4): each branching vertex contributes half the average cross distance. -/
theorem score_node (D) (a b : Tr) :
    score D (.node a b) = avg D (lv a) (lv b) / 2 + score D a + score D b := by
  simp only [score, formula1]; rfl

theorem lv_nonempty : ∀ T : Tr, (lv T).Nonempty
  | .leaf x => by simp [lv]
  | .node l r => by simp only [lv]; exact (lv_nonempty l).mono subset_union_left

/-! Least squares. -/

theorem sq_dev {ι : Type*} (s : Finset ι) (g : ι → ℝ) (t : ℝ) :
    ∑ i ∈ s, (g i - (∑ j ∈ s, g j) / s.card) ^ 2 ≤ ∑ i ∈ s, (g i - t) ^ 2 := by
  have e : ∀ u : ℝ, ∑ i ∈ s, (g i - u) ^ 2
      = ∑ i ∈ s, g i ^ 2 - 2 * u * ∑ i ∈ s, g i + s.card * u ^ 2 := by
    intro u
    have : ∀ i ∈ s, (g i - u) ^ 2 = g i ^ 2 - 2 * u * g i + u ^ 2 := fun i _ => by ring
    rw [sum_congr rfl this, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const,
      nsmul_eq_mul]
  rcases s.eq_empty_or_nonempty with hs | hs
  · simp [hs]
  rw [e, e]
  have hN : (0 : ℝ) < s.card := by exact_mod_cast hs.card_pos
  set S := ∑ i ∈ s, g i
  set N : ℝ := (s.card : ℝ) with hNdef
  have h1 : N * (S / N) ^ 2 - 2 * (S / N) * S = -(S ^ 2 / N) := by field_simp; ring
  have h2 : N * t ^ 2 - 2 * t * S + S ^ 2 / N = N * (t - S / N) ^ 2 := by field_simp; ring
  nlinarith [mul_nonneg hN.le (sq_nonneg (t - S / N))]

theorem offsum_union (f : ℕ → ℕ → ℝ) {A B : Finset ℕ} (h : Disjoint A B) :
    offsum f (A ∪ B) = offsum f A + offsum f B + (∑ x ∈ A, ∑ y ∈ B, f x y)
      + ∑ x ∈ B, ∑ y ∈ A, f x y := by
  unfold offsum
  rw [sum_union h]
  simp_rw [sum_union h, sum_add_distrib]
  have h1 : ∑ x ∈ A, ∑ y ∈ B, (if x = y then (0:ℝ) else f x y) = ∑ x ∈ A, ∑ y ∈ B, f x y := by
    refine sum_congr rfl fun x hx => sum_congr rfl fun y hy => ?_
    rw [if_neg (by rintro rfl; exact disjoint_left.1 h hx hy)]
  have h2 : ∑ x ∈ B, ∑ y ∈ A, (if x = y then (0:ℝ) else f x y) = ∑ x ∈ B, ∑ y ∈ A, f x y := by
    refine sum_congr rfl fun x hx => sum_congr rfl fun y hy => ?_
    rw [if_neg (by rintro rfl; exact disjoint_left.1 h hy hx)]
  rw [h1, h2]; ring

theorem offsum_congr {f g : ℕ → ℕ → ℝ} {S : Finset ℕ}
    (h : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → f x y = g x y) : offsum f S = offsum g S := by
  unfold offsum
  refine sum_congr rfl fun x hx => sum_congr rfl fun y hy => ?_
  by_cases hxy : x = y
  · simp [hxy]
  · simp [hxy, h x hx y hy hxy]

theorem Q_node (D : ℕ → ℕ → ℝ) (hs : ∀ x y, D x y = D y x) (l r : Tr)
    (hd : Disjoint (lv l) (lv r)) (w : Hts (.node l r)) :
    Q D (.node l r) w = Q D l w.2.1 + Q D r w.2.2
      + 2 * ∑ x ∈ lv l, ∑ y ∈ lv r, (D x y - 2 * w.1) ^ 2 := by
  unfold Q
  simp only [lv]
  rw [offsum_union _ hd]
  have e1 : offsum (fun x y => (D x y - dist (.node l r) w x y) ^ 2) (lv l)
      = offsum (fun x y => (D x y - dist l w.2.1 x y) ^ 2) (lv l) := by
    refine offsum_congr fun x hx y hy _ => ?_
    have hx' : x ∉ lv r := disjoint_left.1 hd hx
    have hy' : y ∉ lv r := disjoint_left.1 hd hy
    simp [dist, hx, hx', hy']
  have e2 : offsum (fun x y => (D x y - dist (.node l r) w x y) ^ 2) (lv r)
      = offsum (fun x y => (D x y - dist r w.2.2 x y) ^ 2) (lv r) := by
    refine offsum_congr fun x hx y hy _ => ?_
    have hx' : x ∉ lv l := disjoint_right.1 hd hx
    have hy' : y ∉ lv l := disjoint_right.1 hd hy
    simp [dist, hx, hx', hy, hy']
  have e3 : ∑ x ∈ lv l, ∑ y ∈ lv r, (D x y - dist (.node l r) w x y) ^ 2
      = ∑ x ∈ lv l, ∑ y ∈ lv r, (D x y - 2 * w.1) ^ 2 := by
    refine sum_congr rfl fun x hx => sum_congr rfl fun y hy => ?_
    simp [dist, hx, hy]
  have e4 : ∑ x ∈ lv r, ∑ y ∈ lv l, (D x y - dist (.node l r) w x y) ^ 2
      = ∑ x ∈ lv l, ∑ y ∈ lv r, (D x y - 2 * w.1) ^ 2 := by
    rw [sum_comm]
    refine sum_congr rfl fun x hx => sum_congr rfl fun y hy => ?_
    simp [dist, hx, hy, hs y x]
  rw [e1, e2, e3, e4]; ring

/-- The least-squares weighting minimises the least-squares objective. -/
theorem lsw_min (D : ℕ → ℕ → ℝ) (hs : ∀ x y, D x y = D y x) :
    ∀ (T : Tr), WF T → ∀ w : Hts T, Q D T (lsw D T) ≤ Q D T w
  | .leaf _, _, _ => le_refl _
  | .node l r, hT, w => by
    obtain ⟨hl, hr, hd⟩ := hT
    rw [Q_node D hs l r hd, Q_node D hs l r hd]
    have h1 := lsw_min D hs l hl w.2.1
    have h2 := lsw_min D hs r hr w.2.2
    have h3 : ∑ x ∈ lv l, ∑ y ∈ lv r, (D x y - 2 * (lsw D (.node l r)).1) ^ 2
        ≤ ∑ x ∈ lv l, ∑ y ∈ lv r, (D x y - 2 * w.1) ^ 2 := by
      have : 2 * (lsw D (.node l r)).1 = avg D (lv l) (lv r) := by
        show 2 * (avg D (lv l) (lv r) / 2) = _; ring
      rw [this, avg, cross]
      simp only [← sum_product']
      have hc : ((lv l).card : ℝ) * (lv r).card = ((lv l ×ˢ lv r).card : ℝ) := by
        rw [card_product]; push_cast; ring
      rw [hc]
      exact sq_dev (lv l ×ˢ lv r) (fun p => D p.1 p.2) (2 * w.1)
    show Q D l (lsw D l) + Q D r (lsw D r) + _ ≤ _
    linarith


/-! ## UPGMA -/

def inner (D : ℕ → ℕ → ℝ) : Tr → ℝ
  | .leaf _ => 0
  | .node a b => cross D (lv a) (lv b) + inner D a + inner D b

theorem cross_nonneg (D : ℕ → ℕ → ℝ) (h0 : ∀ x y, 0 ≤ D x y) (A B) : 0 ≤ cross D A B :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => h0 _ _

theorem score_nonneg (D : ℕ → ℕ → ℝ) (h0 : ∀ x y, 0 ≤ D x y) : ∀ T, 0 ≤ score D T
  | .leaf x => by rw [score_leaf]
  | .node a b => by
    rw [score_node]
    have := score_nonneg D h0 a
    have := score_nonneg D h0 b
    have : 0 ≤ avg D (lv a) (lv b) := div_nonneg (cross_nonneg D h0 _ _) (by positivity)
    linarith

theorem card_lv_node (a b : Tr) (h : Disjoint (lv a) (lv b)) :
    ((lv (.node a b)).card : ℝ) = (lv a).card + (lv b).card := by
  simp only [lv]; rw [card_union_of_disjoint h]; push_cast; ring

/-- Lemma 1(ii) in the form used: every tree scores at least 2/s² times its pair sum. -/
theorem inner_le_score (D : ℕ → ℕ → ℝ) (h0 : ∀ x y, 0 ≤ D x y) :
    ∀ T, WF T → 2 * inner D T ≤ ((lv T).card : ℝ) ^ 2 * score D T
  | .leaf x, _ => by simp [inner, score_leaf]
  | .node a b, ⟨ha, hb, hd⟩ => by
    have ia := inner_le_score D h0 a ha
    have ib := inner_le_score D h0 b hb
    have sa := score_nonneg D h0 a
    have sb := score_nonneg D h0 b
    rw [card_lv_node a b hd, score_node]
    simp only [inner]
    set p : ℝ := ((lv a).card : ℝ) with hpdef
    set q : ℝ := ((lv b).card : ℝ) with hqdef
    have hp : 0 < p := by simp only [p]; exact_mod_cast (lv_nonempty a).card_pos
    have hq : 0 < q := by simp only [q]; exact_mod_cast (lv_nonempty b).card_pos
    set X := avg D (lv a) (lv b) / 2 with hX
    have hX0 : 0 ≤ X := by
      simp only [hX, avg]; have := cross_nonneg D h0 (lv a) (lv b); positivity
    have hc : cross D (lv a) (lv b) = 2 * p * q * X := by
      simp only [hX, avg]; rw [← hpdef, ← hqdef]; field_simp
    have h1 : 2 * cross D (lv a) (lv b) ≤ (p + q) ^ 2 * X := by
      rw [hc]; nlinarith [mul_nonneg (sq_nonneg (p - q)) hX0]
    have h2 : p ^ 2 * score D a ≤ (p + q) ^ 2 * score D a :=
      mul_le_mul_of_nonneg_right (by nlinarith) sa
    have h3 : q ^ 2 * score D b ≤ (p + q) ^ 2 * score D b :=
      mul_le_mul_of_nonneg_right (by nlinarith) sb
    nlinarith

theorem inner_eq_offsum (D : ℕ → ℕ → ℝ) (hs : ∀ x y, D x y = D y x) :
    ∀ T, WF T → 2 * inner D T = offsum D (lv T)
  | .leaf x, _ => by simp [inner, offsum, lv]
  | .node a b, ⟨ha, hb, hd⟩ => by
    simp only [inner, lv]
    rw [offsum_union D hd, ← inner_eq_offsum D hs a ha, ← inner_eq_offsum D hs b hb]
    have : ∑ x ∈ lv b, ∑ y ∈ lv a, D x y = cross D (lv a) (lv b) := by
      rw [sum_comm]; simp only [cross]
      exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => hs y x
    rw [this, cross]; ring

/-- A forest: its trees are well formed, and any two distinct members have disjoint leaves. -/
def Good (F : Multiset Tr) : Prop :=
  (∀ t ∈ F, WF t) ∧ ∀ x y r, F = x ::ₘ y ::ₘ r → Disjoint (lv x) (lv y)

/-- UPGMA as a process: from a forest, merge any pair of distinct members whose average
distance is least among all pairs of distinct members (any tie-breaking). `Run D F T` says
the process can lead from `F` to the single tree `T`. -/
inductive Run (D : ℕ → ℕ → ℝ) : Multiset Tr → Tr → Prop
  | done (T : Tr) : Run D {T} T
  | step (a b : Tr) (r : Multiset Tr) (T : Tr)
      (hmin : ∀ x y r', a ::ₘ b ::ₘ r = x ::ₘ y ::ₘ r' →
        avg D (lv a) (lv b) ≤ avg D (lv x) (lv y))
      (hrun : Run D (.node a b ::ₘ r) T) : Run D (a ::ₘ b ::ₘ r) T

/-- The pairs of the forest after a merge. -/
theorem pairs_after {a b : Tr} {r : Multiset Tr} {x y : Tr} {r' : Multiset Tr}
    (h : Tr.node a b ::ₘ r = x ::ₘ y ::ₘ r') :
    (x = .node a b ∧ ∃ s, a ::ₘ b ::ₘ r = a ::ₘ y ::ₘ (b ::ₘ s) ∧
        a ::ₘ b ::ₘ r = b ::ₘ y ::ₘ (a ::ₘ s)) ∨
    (y = .node a b ∧ ∃ s, a ::ₘ b ::ₘ r = a ::ₘ x ::ₘ (b ::ₘ s) ∧
        a ::ₘ b ::ₘ r = b ::ₘ x ::ₘ (a ::ₘ s)) ∨
    (∃ s, a ::ₘ b ::ₘ r = x ::ₘ y ::ₘ s) := by
  rcases Multiset.cons_eq_cons.1 h with ⟨hx, hr⟩ | ⟨_, cs, hr, hc⟩
  · left; refine ⟨hx.symm, r', ?_, ?_⟩ <;> rw [hr] <;>
      simp only [← Multiset.singleton_add] <;> abel
  · rcases Multiset.cons_eq_cons.1 hc with ⟨hy, _⟩ | ⟨_, cs2, hcs, _⟩
    · right; left; refine ⟨hy, cs, ?_, ?_⟩ <;> rw [hr] <;>
        simp only [← Multiset.singleton_add] <;> abel
    · right; right; refine ⟨a ::ₘ b ::ₘ cs2, ?_⟩; rw [hr, ‹cs = y ::ₘ cs2›]
      simp only [← Multiset.singleton_add]; abel

theorem cross_node (D : ℕ → ℕ → ℝ) (a b : Tr) (hd : Disjoint (lv a) (lv b)) (B) :
    cross D (lv (.node a b)) B = cross D (lv a) B + cross D (lv b) B := by
  simp only [cross, lv]; rw [sum_union hd]

theorem cross_comm (D : ℕ → ℕ → ℝ) (hs : ∀ x y, D x y = D y x) (A B) :
    cross D A B = cross D B A := by
  simp only [cross]; rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => hs _ _

theorem avg_comm (D : ℕ → ℕ → ℝ) (hs : ∀ x y, D x y = D y x) (A B) :
    avg D A B = avg D B A := by
  simp only [avg]; rw [cross_comm D hs, mul_comm]

/-- Reducibility of average linkage. -/
theorem avg_node_ge (D : ℕ → ℕ → ℝ) (a b y : Tr) (hd : Disjoint (lv a) (lv b)) (h : ℝ)
    (ha : h ≤ avg D (lv a) (lv y)) (hb : h ≤ avg D (lv b) (lv y)) :
    h ≤ avg D (lv (.node a b)) (lv y) := by
  have pa : (0 : ℝ) < (lv a).card := by exact_mod_cast (lv_nonempty a).card_pos
  have pb : (0 : ℝ) < (lv b).card := by exact_mod_cast (lv_nonempty b).card_pos
  have py : (0 : ℝ) < (lv y).card := by exact_mod_cast (lv_nonempty y).card_pos
  simp only [avg] at ha hb ⊢
  rw [le_div_iff₀ (by positivity)] at ha hb
  rw [card_lv_node a b hd, cross_node D a b hd, le_div_iff₀ (by positivity)]
  nlinarith

def sz (t : Tr) : ℝ := (lv t).card

/-- The cross pairs of a forest with sizes s_i: (n² − Σ s_i²)/2 ≥ n(m − 1)/2. -/
theorem pairs_bound : ∀ F : Multiset Tr,
    ((F.map sz).sum) * (Multiset.card F - 1 : ℝ) ≤ ((F.map sz).sum) ^ 2 - (F.map (fun t => sz t ^ 2)).sum := by
  intro F
  induction F using Multiset.induction_on with
  | empty => simp
  | cons t F ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons]
    have ht : (1 : ℝ) ≤ sz t := by
      simp only [sz]; exact_mod_cast (lv_nonempty t).card_pos
    have hF : (Multiset.card F : ℝ) ≤ (F.map sz).sum := by
      have : ∀ u ∈ F.map sz, (1 : ℝ) ≤ u := by
        intro u hu; obtain ⟨t', _, rfl⟩ := Multiset.mem_map.1 hu
        simp only [sz]; exact_mod_cast (lv_nonempty t').card_pos
      have := Multiset.card_nsmul_le_sum (s := F.map sz) (a := 1) this
      simpa using this
    push_cast
    nlinarith

def Pf (n : ℝ) (F : Multiset Tr) : ℝ := (n ^ 2 - (F.map (fun t => sz t ^ 2)).sum) / 2

theorem good_after (a b : Tr) (r : Multiset Tr) (hG : Good (a ::ₘ b ::ₘ r)) :
    Good (.node a b ::ₘ r) := by
  obtain ⟨hw, hdj⟩ := hG
  have hab := hdj a b r rfl
  refine ⟨?_, ?_⟩
  · intro t ht
    rcases Multiset.mem_cons.1 ht with rfl | ht
    · exact ⟨hw a (by simp), hw b (by simp), hab⟩
    · exact hw t (by simp [ht])
  · intro x y r' h
    rcases pairs_after h with ⟨rfl, s, h1, h2⟩ | ⟨rfl, s, h1, h2⟩ | ⟨s, h1⟩
    · simp only [lv]; exact disjoint_union_left.2 ⟨hdj _ _ _ h1, hdj _ _ _ h2⟩
    · simp only [lv]
      exact disjoint_union_right.2 ⟨(hdj _ _ _ h1).symm, (hdj _ _ _ h2).symm⟩
    · exact hdj _ _ _ h1

/-- The invariant behind the Abel-summation argument. -/
theorem key (D : ℕ → ℕ → ℝ) (hs : ∀ x y, D x y = D y x) (n : ℝ) :
    ∀ F T, Run D F T → Good F → (F.map sz).sum = n → ∀ c : ℝ, 0 ≤ c →
      (∀ x y r, F = x ::ₘ y ::ₘ r → c ≤ avg D (lv x) (lv y)) →
      n * (score D T - (F.map (score D)).sum)
        + c * (Pf n F - n / 2 * (Multiset.card F - 1 : ℝ))
        ≤ inner D T - (F.map (inner D)).sum := by
  intro F T hr
  induction hr with
  | done T =>
    intro _ hn c _ _
    simp only [Multiset.map_singleton, Multiset.sum_singleton, Multiset.card_singleton,
      Pf] at hn ⊢
    rw [← hn]; simp [sz]
  | step a b r T hmin hrun ih =>
    intro hG hn c hc hcmin
    have hab : Disjoint (lv a) (lv b) := hG.2 a b r rfl
    have hG' := good_after a b r hG
    set h := avg D (lv a) (lv b) with hh
    have hch : c ≤ h := hcmin a b r rfl
    have hn' : ((Tr.node a b ::ₘ r).map sz).sum = n := by
      rw [← hn]; simp only [Multiset.map_cons, Multiset.sum_cons, sz, card_lv_node a b hab]
      ring
    have hmin' : ∀ x y r', Tr.node a b ::ₘ r = x ::ₘ y ::ₘ r' → h ≤ avg D (lv x) (lv y) := by
      intro x y r' hx
      rcases pairs_after hx with ⟨rfl, s, h1, h2⟩ | ⟨rfl, s, h1, h2⟩ | ⟨s, h1⟩
      · exact avg_node_ge D a b y hab h (hmin _ _ _ h1) (hmin _ _ _ h2)
      · rw [avg_comm D hs]
        exact avg_node_ge D a b x hab h (hmin _ _ _ h1) (hmin _ _ _ h2)
      · exact hmin _ _ _ h1
    have h0h : 0 ≤ h := le_trans hc hch
    have IH := ih hG' hn' h h0h hmin'
    have hbound := pairs_bound (a ::ₘ b ::ₘ r)
    rw [hn] at hbound
    have pa : (0 : ℝ) < (lv a).card := by exact_mod_cast (lv_nonempty a).card_pos
    have pb : (0 : ℝ) < (lv b).card := by exact_mod_cast (lv_nonempty b).card_pos
    have hcr : cross D (lv a) (lv b) = h * (sz a * sz b) := by
      simp only [hh, avg, sz]; field_simp
    simp only [Pf, Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, score_node,
      inner] at IH hbound ⊢
    rw [hcr] at IH
    rw [← hh] at IH
    have hsz : sz (Tr.node a b) = sz a + sz b := by simp only [sz]; exact card_lv_node a b hab
    rw [hsz] at IH
    push_cast at IH hbound ⊢
    have hm := mul_nonneg (sub_nonneg.2 hch) (show 0 ≤ (n ^ 2 - (sz a ^ 2 + (sz b ^ 2 +
      (r.map (fun t => sz t ^ 2)).sum))) / 2 - n / 2 * ((Multiset.card r : ℝ) + 1 + 1 - 1) by
        nlinarith)
    nlinarith

theorem run_lv (D : ℕ → ℕ → ℝ) : ∀ F T, Run D F T → Good F →
    WF T ∧ lv T = (F.map lv).sup := by
  intro F T hr
  induction hr with
  | done T => intro hG; exact ⟨hG.1 T (by simp), by simp⟩
  | step a b r T _ _ ih =>
    intro hG
    obtain ⟨h1, h2⟩ := ih (good_after a b r hG)
    refine ⟨h1, ?_⟩
    rw [h2]; simp [lv, union_assoc]

def leaves (n : ℕ) : Multiset Tr := (range n).val.map Tr.leaf

theorem good_leaves (n : ℕ) : Good (leaves n) := by
  refine ⟨fun t ht => ?_, fun x y r h => ?_⟩
  · obtain ⟨i, _, rfl⟩ := Multiset.mem_map.1 ht; trivial
  · have hnd : (leaves n).Nodup :=
      Multiset.Nodup.map (fun i j h => by cases h; rfl) (range n).nodup
    rw [h] at hnd
    have hxy : x ≠ y := fun e => by
      rw [Multiset.nodup_cons] at hnd; exact hnd.1 (by rw [e]; simp)
    have hx : x ∈ leaves n := by rw [h]; simp
    have hy : y ∈ leaves n := by rw [h]; simp
    obtain ⟨i, _, rfl⟩ := Multiset.mem_map.1 hx
    obtain ⟨j, _, rfl⟩ := Multiset.mem_map.1 hy
    simp only [lv, disjoint_singleton]
    exact fun e => hxy (by rw [e])

/-- **UPGMA is within a factor n/2 of the minimum NEME score.** For every non-negative
symmetric dissimilarity on n ≥ 2 leaves, every tree that UPGMA can output (any tie-breaking)
scores at most n/2 times the score of any rooted binary tree on the same leaves. -/
theorem upgma_factor (n : ℕ) (hn : 2 ≤ n) (D : ℕ → ℕ → ℝ) (h0 : ∀ x y, 0 ≤ D x y)
    (hs : ∀ x y, D x y = D y x) (U : Tr) (hU : Run D (leaves n) U)
    (T : Tr) (hT : WF T) (hTl : lv T = range n) :
    score D U ≤ (n / 2 : ℝ) * score D T := by
  have hsum : ((leaves n).map sz).sum = n := by
    have h1 : ∀ i, sz (Tr.leaf i) = 1 := by simp [sz, lv]
    simp [leaves, Multiset.map_map, Function.comp_def, h1]
  have K := key D hs n _ _ hU (good_leaves n) hsum 0 le_rfl (fun _ _ _ _ =>
    div_nonneg (cross_nonneg D h0 _ _) (by positivity))
  obtain ⟨hUw, hUl⟩ := run_lv D _ _ hU (good_leaves n)
  have hUl' : lv U = range n := by
    rw [hUl, leaves, Multiset.map_map, ← Finset.sup_def]; ext i; simp [Finset.mem_sup, lv]
  have hsc : ((leaves n).map (score D)).sum = 0 := by
    simp [leaves, Multiset.map_map, Function.comp_def, score_leaf]
  have hin : ((leaves n).map (inner D)).sum = 0 := by
    simp [leaves, Multiset.map_map, Function.comp_def, inner]
  rw [hsc, hin] at K
  simp only [zero_mul, add_zero, sub_zero] at K
  have e : inner D U = inner D T := by
    have h1 := inner_eq_offsum D hs U hUw
    have h2 := inner_eq_offsum D hs T hT
    rw [hUl'] at h1; rw [hTl] at h2; linarith
  have L := inner_le_score D h0 T hT
  rw [hTl, card_range] at L
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  rw [e] at K
  rw [div_mul_eq_mul_div, le_div_iff₀ (by norm_num)]
  nlinarith

/-! ## The safety radius of NEME tends to 0 -/

def HPos : (T : Tr) → Hts T → Prop
  | .leaf _, _ => True
  | .node l r, w => 0 ≤ w.1 ∧ HPos l w.2.1 ∧ HPos r w.2.2

theorem dist_nonneg : ∀ (T : Tr) (w : Hts T), HPos T w → ∀ x y, 0 ≤ dist T w x y
  | .leaf _, _, _, _, _ => by simp [dist]
  | .node l r, w, ⟨h0, hl, hr⟩, x, y => by
    unfold dist
    split_ifs
    · linarith
    · exact dist_nonneg l _ hl x y
    · exact dist_nonneg r _ hr x y

theorem dist_symm : ∀ (T : Tr) (w : Hts T), WF T → ∀ x ∈ lv T, ∀ y ∈ lv T,
    dist T w x y = dist T w y x
  | .leaf _, _, _, _, _, _, _ => by simp [dist]
  | .node l r, w, ⟨hl, hr, hd⟩, x, hx, y, hy => by
    simp only [lv, mem_union] at hx hy
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · have hx' := disjoint_left.1 hd hx
      have hy' := disjoint_left.1 hd hy
      simp [dist, hx, hy, hx', hy', dist_symm l _ hl x hx y hy]
    · simp [dist, hx, hy]
    · simp [dist, hx, hy]
    · have hx' := disjoint_right.1 hd hx
      have hy' := disjoint_right.1 hd hy
      simp [dist, hx, hy, hx', hy', dist_symm r _ hr x hx y hy]

/-- Rooted caterpillars, with the branching vertex above the i-th leaf from the bottom at height i. -/
def catT : List ℕ → Tr
  | [] => .leaf 0
  | [x] => .leaf x
  | x :: y :: rest => .node (catT (y :: rest)) (.leaf x)

def catW : (L : List ℕ) → Hts (catT L)
  | [] => ()
  | [_] => ()
  | x :: y :: rest =>
    ((((rest.length + 1 : ℕ) : ℝ), catW (y :: rest), ()) : ℝ × Hts (catT (y :: rest)) × Hts (.leaf x))

theorem lv_cat : ∀ L : List ℕ, L ≠ [] → lv (catT L) = L.toFinset
  | [], h => absurd rfl h
  | [x], _ => by simp [catT, lv]
  | x :: y :: rest, _ => by
    show lv (catT (y :: rest)) ∪ lv (.leaf x) = _
    rw [lv_cat (y :: rest) (by simp)]
    ext z; simp [lv]; tauto

theorem WF_cat : ∀ L : List ℕ, L.Nodup → WF (catT L)
  | [], _ => trivial
  | [_], _ => trivial
  | x :: y :: rest, h => by
    have h' := List.nodup_cons.1 h
    show WF (catT (y :: rest)) ∧ WF (.leaf x) ∧ Disjoint (lv (catT (y :: rest))) (lv (.leaf x))
    refine ⟨WF_cat (y :: rest) h'.2, trivial, ?_⟩
    rw [lv_cat (y :: rest) (by simp)]
    simp only [lv, disjoint_singleton_right, List.mem_toFinset]
    exact h'.1

theorem top_cat : ∀ L : List ℕ, L ≠ [] → top (catT L) (catW L) = (L.length : ℝ) - 1
  | [], h => absurd rfl h
  | [_], _ => by show (0 : ℝ) = _; simp
  | x :: y :: rest, _ => by
    show (((rest.length + 1 : ℕ)) : ℝ) = _
    simp only [List.length_cons]; push_cast; ring

theorem edges_cat : ∀ L : List ℕ, L ≠ [] → ∀ e ∈ edges (catT L) (catW L), 1 ≤ e
  | [], h => absurd rfl h
  | [_], _ => by intro e he; change e ∈ ([] : List ℝ) at he; simp at he
  | x :: y :: rest, _ => by
    intro e he
    change e ∈ ((((rest.length + 1 : ℕ) : ℝ) - top (catT (y :: rest)) (catW (y :: rest))) ::
      (((rest.length + 1 : ℕ) : ℝ) - 0) ::
      (edges (catT (y :: rest)) (catW (y :: rest)) ++ ([] : List ℝ))) at he
    rw [top_cat (y :: rest) (by simp)] at he
    simp only [List.mem_cons, List.append_nil] at he
    rcases he with rfl | rfl | he
    · simp
    · push_cast; linarith [(Nat.cast_nonneg rest.length : (0 : ℝ) ≤ rest.length)]
    · exact edges_cat (y :: rest) (by simp) e he

theorem hpos_cat : ∀ L : List ℕ, HPos (catT L) (catW L)
  | [] => trivial
  | [_] => trivial
  | x :: y :: rest => by
    show 0 ≤ (((rest.length + 1 : ℕ)) : ℝ) ∧ HPos (catT (y :: rest)) (catW (y :: rest)) ∧ True
    exact ⟨by positivity, hpos_cat (y :: rest), trivial⟩

/-- The clusters of a tree; two trees have the same topology iff they have the same clusters. -/
def clusters : Tr → Finset (Finset ℕ)
  | .leaf x => {{x}}
  | .node l r => insert (lv l ∪ lv r) (clusters l ∪ clusters r)

theorem clusters_sub : ∀ T : Tr, ∀ C ∈ clusters T, C ⊆ lv T
  | .leaf x, C, h => by simp [clusters] at h; simp [h, lv]
  | .node l r, C, h => by
    simp only [clusters, mem_insert, mem_union] at h
    rcases h with rfl | h | h
    · exact subset_refl _
    · exact (clusters_sub l C h).trans (by simp [lv])
    · exact (clusters_sub r C h).trans (by simp [lv])

theorem construction (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hδ : 2 * ((a : ℝ) + b) < δ * a * (b + 1)) :
    ∃ (T : Tr) (w : Hts T), WF T ∧ lv T = range (a + b + 1) ∧ (∀ e ∈ edges T w, 1 ≤ e) ∧
      (1 : ℝ) ∈ edges T w ∧ ∃ D : ℕ → ℕ → ℝ, (∀ x y, D x y = D y x) ∧ (∀ x y, 0 ≤ D x y) ∧
      (∀ x ∈ range (a + b + 1), ∀ y ∈ range (a + b + 1), |D x y - dist T w x y| ≤ δ) ∧
      ∃ T' : Tr, WF T' ∧ lv T' = range (a + b + 1) ∧ clusters T' ≠ clusters T ∧
        score D T' < score D T := by
  set LA := List.range a
  set LB := List.range' a b
  set c := a + b
  have hLA : LA ≠ [] := by simp [LA]; omega
  have hLB : LB ≠ [] := by simp [LB]; omega
  set TA := catT LA
  set TB := catT LB
  set A := lv TA with hAdef
  set B := lv TB with hBdef
  have memA : ∀ z, z ∈ A ↔ z < a := by
    intro z; rw [hAdef, lv_cat LA hLA]; simp [LA]
  have memB : ∀ z, z ∈ B ↔ a ≤ z ∧ z < a + b := by
    intro z; rw [hBdef, lv_cat LB hLB]; simp [LB, List.mem_range'_1]
  have cardA : A.card = a := by
    rw [hAdef, lv_cat LA hLA, List.toFinset_card_of_nodup (List.nodup_range)]; simp [LA]
  have cardB : B.card = b := by
    rw [hBdef, lv_cat LB hLB, List.toFinset_card_of_nodup List.nodup_range']; simp [LB]
  have hAB : Disjoint A B := by
    rw [disjoint_left]; intro z h1 h2; rw [memA] at h1; rw [memB] at h2; omega
  have cA : c ∉ A := by rw [memA]; omega
  have cB : c ∉ B := by rw [memB]; omega
  set h1 : ℝ := (a : ℝ) + b
  set h2 : ℝ := (a : ℝ) + b + 1
  let T : Tr := .node (.node TA TB) (.leaf c)
  let w : Hts T := ((h2, ((h1, catW LA, catW LB) : ℝ × Hts TA × Hts TB), ()) :
    ℝ × Hts (.node TA TB) × Hts (.leaf c))
  have hWF : WF T := by
    refine ⟨⟨WF_cat LA List.nodup_range, WF_cat LB List.nodup_range', hAB⟩, trivial, ?_⟩
    simp only [lv, disjoint_singleton_right, mem_union, not_or]; exact ⟨cA, cB⟩
  have hlv : lv T = range (a + b + 1) := by
    ext z; simp only [T, lv, mem_union, mem_singleton, mem_range]
    rw [memA, memB]; omega
  have topA : top TA (catW LA) = (a : ℝ) - 1 := by rw [top_cat LA hLA]; simp [LA]
  have topB : top TB (catW LB) = (b : ℝ) - 1 := by rw [top_cat LB hLB]; simp [LB]
  have hedges : edges T w = (h2 - h1) :: (h2 - 0) :: ((h1 - top TA (catW LA)) ::
      (h1 - top TB (catW LB)) :: (edges TA (catW LA) ++ edges TB (catW LB)) ++ []) := rfl
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hb' : (1 : ℝ) ≤ b := by exact_mod_cast hb
  refine ⟨T, w, hWF, hlv, ?_, ?_, ?_⟩
  · intro e he
    rw [hedges, topA, topB] at he
    simp only [List.mem_cons, List.append_nil, List.mem_append] at he
    rcases he with rfl | rfl | rfl | rfl | he | he
    · simp [h1, h2]
    · simp only [h2, sub_zero]; linarith
    · simp only [h1]; linarith
    · simp only [h1]; linarith
    · exact edges_cat LA hLA e he
    · exact edges_cat LB hLB e he
  · rw [hedges]; simp [h1, h2]
  -- distances
  have hpos : HPos T w := ⟨by positivity, ⟨by positivity, hpos_cat LA, hpos_cat LB⟩, trivial⟩
  have dAB : ∀ x ∈ A, ∀ y ∈ B, dist T w x y = 2 * h1 ∧ dist T w y x = 2 * h1 := by
    intro x hx y hy
    have hxB : x ∉ B := disjoint_left.1 hAB hx
    have hyA : y ∉ A := disjoint_right.1 hAB hy
    have hxc : x ≠ c := fun e => cA (e ▸ hx)
    have hyc : y ≠ c := fun e => cB (e ▸ hy)
    simp [T, w, dist, lv, hx, hy, hxB, hyA, hxc, hyc, ← hAdef, ← hBdef]
  have dXc : ∀ x ∈ A ∪ B, dist T w x c = 2 * h2 ∧ dist T w c x = 2 * h2 := by
    intro x hx
    have hxc : x ≠ c := by
      rcases mem_union.1 hx with h | h
      · exact fun e => cA (e ▸ h)
      · exact fun e => cB (e ▸ h)
    simp only [mem_union] at hx
    simp [T, w, dist, lv, hx, hxc, ← hAdef, ← hBdef]
  let D : ℕ → ℕ → ℝ := fun x y => (dist T w x y + dist T w y x) / 2 -
    if (x ∈ B ∧ y = c) ∨ (x = c ∧ y ∈ B) then δ else 0
  have DAB : ∀ x ∈ A, ∀ y ∈ B, D x y = 2 * h1 := by
    intro x hx y hy
    have hxB : x ∉ B := disjoint_left.1 hAB hx
    have hxc : x ≠ c := fun e => cA (e ▸ hx)
    obtain ⟨e1, e2⟩ := dAB x hx y hy
    simp only [D, e1, e2, hxB, hxc, false_and, or_self, if_false]; ring
  have DAc : ∀ x ∈ A, D x c = 2 * h2 := by
    intro x hx
    have hxB : x ∉ B := disjoint_left.1 hAB hx
    have hxc : x ≠ c := fun e => cA (e ▸ hx)
    obtain ⟨e1, e2⟩ := dXc x (mem_union_left _ hx)
    simp only [D, e1, e2, hxB, hxc, cB, false_and, and_false, or_self, if_false]; ring
  have DBc : ∀ x ∈ B, D x c = 2 * h2 - δ := by
    intro x hx
    obtain ⟨e1, e2⟩ := dXc x (mem_union_right _ hx)
    simp only [D, e1, e2, hx, true_and, and_true, true_or, if_true]; ring
  refine ⟨D, ?_, ?_, ?_, ?_⟩
  · intro x y; simp only [D]; rw [add_comm]; congr 2; apply propext; tauto
  · intro x y
    have n1 := dist_nonneg T w hpos x y
    have n2 := dist_nonneg T w hpos y x
    simp only [D]
    split_ifs with hc
    · rcases hc with ⟨hx, rfl⟩ | ⟨rfl, hy⟩
      · obtain ⟨e1, e2⟩ := dXc x (mem_union_right _ hx); rw [e1, e2]; linarith
      · obtain ⟨e1, e2⟩ := dXc y (mem_union_right _ hy); rw [e1, e2]; linarith
    · linarith
  · intro x hx y hy
    rw [← hlv] at hx hy
    have hs := dist_symm T w hWF x hx y hy
    simp only [D, hs]
    split_ifs
    · rw [abs_le]; constructor <;> linarith
    · rw [abs_le]; constructor <;> linarith
  -- the competitor
  let T' : Tr := .node TA (.node TB (.leaf c))
  have hWF' : WF T' := by
    refine ⟨WF_cat LA List.nodup_range, ⟨WF_cat LB List.nodup_range', trivial, ?_⟩, ?_⟩
    · simp only [lv, disjoint_singleton_right]; exact cB
    · simp only [lv, disjoint_union_right, disjoint_singleton_right]; exact ⟨hAB, cA⟩
  refine ⟨T', hWF', ?_, ?_, ?_⟩
  · ext z; simp only [T', lv, mem_union, mem_singleton, mem_range]
    rw [memA, memB]; omega
  · intro h
    have hin : A ∪ B ∈ clusters T := by
      simp [T, clusters, ← hAdef, ← hBdef]
    rw [← h] at hin
    rw [show clusters T' = insert (lv TA ∪ lv (.node TB (.leaf c)))
      (clusters TA ∪ clusters (.node TB (.leaf c))) from rfl] at hin
    simp only [mem_insert, mem_union] at hin
    rcases hin with e | hin | hin
    · have : c ∈ A ∪ B := by rw [e]; simp [lv]
      rcases mem_union.1 this with h' | h'
      · exact cA h'
      · exact cB h'
    · have := clusters_sub _ _ hin
      have hm : a ∈ A ∪ B := mem_union_right _ ((memB a).2 ⟨le_refl _, by omega⟩)
      have := (memA a).1 (this hm); omega
    · have := clusters_sub _ _ hin
      have hm : 0 ∈ A ∪ B := mem_union_left _ ((memA 0).2 (by omega))
      have h0 := this hm
      simp only [lv, mem_union, mem_singleton] at h0
      rcases h0 with h0 | h0
      · rw [← hBdef, memB] at h0; omega
      · simp [c] at h0; omega
  -- the scores
  have sT : score D T = avg D (A ∪ B) {c} / 2 + (avg D A B / 2 + score D TA + score D TB) := by
    simp only [T, score_node, score_leaf, lv]; ring
  have sT' : score D T' = avg D A (B ∪ {c}) / 2 + score D TA + (avg D B {c} / 2 + score D TB) := by
    simp only [T', score_node, score_leaf, lv]; ring
  have cAB : cross D A B = a * b * (2 * h1) := by
    simp only [cross]
    rw [sum_congr rfl fun x hx => sum_congr rfl fun y hy => DAB x hx y hy]
    simp [cardA, cardB]; ring
  have cXc : cross D (A ∪ B) {c} = a * (2 * h2) + b * (2 * h2 - δ) := by
    simp only [cross, sum_singleton]
    rw [sum_union hAB, sum_congr rfl DAc, sum_congr rfl DBc]
    simp [cardA, cardB]; ring
  have cAX : cross D A (B ∪ {c}) = a * (b * (2 * h1) + 2 * h2) := by
    simp only [cross]
    rw [sum_congr rfl fun x hx => by
      rw [sum_union (disjoint_singleton_right.2 cB), sum_singleton,
        sum_congr rfl fun y hy => DAB x hx y hy, DAc x hx]]
    simp [cardA, cardB]; ring
  have cBc : cross D B {c} = b * (2 * h2 - δ) := by
    simp only [cross, sum_singleton]; rw [sum_congr rfl DBc]; simp [cardB]; ring
  have kAB : ((A ∪ B).card : ℝ) = a + b := by rw [card_union_of_disjoint hAB]; push_cast [cardA, cardB]; ring
  have kBc : ((B ∪ {c}).card : ℝ) = b + 1 := by
    rw [card_union_of_disjoint (disjoint_singleton_right.2 cB)]; push_cast [cardB]; simp
  rw [sT, sT']
  simp only [avg, cAB, cXc, cAX, cBc, kAB, kBc, cardA, cardB, card_singleton]
  have hapos : (0 : ℝ) < a := by linarith
  have hbpos : (0 : ℝ) < b := by linarith
  have e1 : (a * (2 * h2) + b * (2 * h2 - δ)) / ((a + b) * ((1 : ℕ) : ℝ)) = 2 * h2 - b * δ / (a + b) := by
    field_simp; ring
  have e2 : a * b * (2 * h1) / ((a : ℝ) * b) = 2 * h1 := by field_simp
  have e3 : a * (b * (2 * h1) + 2 * h2) / ((a : ℝ) * (b + 1)) = 2 * h1 + 2 / (b + 1) := by
    simp only [h1, h2]; field_simp; ring
  have e4 : b * (2 * h2 - δ) / ((b : ℝ) * ((1 : ℕ) : ℝ)) = 2 * h2 - δ := by
    rw [Nat.cast_one, mul_one]; field_simp
  rw [e1, e2, e3, e4]
  have key : 2 / ((b : ℝ) + 1) < a * δ / (a + b) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith
  have : b * δ / ((a : ℝ) + b) = δ - a * δ / (a + b) := by field_simp; ring
  rw [this]; linarith

/-- **The safety radius of NEME-based tree construction tends to 0.** For every ε > 0 and every
large enough n there are: a rooted binary tree T on the leaves {0, …, n−1} with a normalized
equidistant weighting w whose minimum edge length is μ > 0 (the edges below branching vertices;
the edge above the top vertex is not counted); a non-negative symmetric dissimilarity D with
|D − D_(T,w)| < ε·μ on all pairs of leaves; and a tree T′ on the same leaves, with a different
topology (different clusters), whose NEME score for D is strictly smaller than that of T. -/
theorem neme_safety_radius_tends_to_zero (ε : ℝ) (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ (T : Tr) (w : Hts T) (μ : ℝ), WF T ∧ lv T = range n ∧ 0 < μ ∧
      (∀ e ∈ edges T w, μ ≤ e) ∧ μ ∈ edges T w ∧
      ∃ D : ℕ → ℕ → ℝ, (∀ x y, D x y = D y x) ∧ (∀ x y, 0 ≤ D x y) ∧
        (∀ x ∈ range n, ∀ y ∈ range n, |D x y - dist T w x y| < ε * μ) ∧
        ∃ T' : Tr, WF T' ∧ lv T' = range n ∧ clusters T' ≠ clusters T ∧
          score D T' < score D T := by
  set m := min ε 1
  have hm0 : 0 < m := lt_min hε one_pos
  have hm1 : m ≤ 1 := min_le_right _ _
  have hmε : m ≤ ε := min_le_left _ _
  set K := ⌈8 / m⌉₊
  have hK : 8 / m ≤ K := Nat.le_ceil _
  refine ⟨2 * K + 4, fun n hn => ?_⟩
  set a := n / 2
  set b := n - 1 - a
  have ha : K + 2 ≤ a := by omega
  have hb : a ≤ b + 1 := by omega
  have hn' : a + b + 1 = n := by omega
  set δ := m / 2
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ < 1 := by simp only [δ]; linarith
  have haR : (K : ℝ) + 2 ≤ a := by exact_mod_cast ha
  have hbR : (a : ℝ) ≤ b + 1 := by exact_mod_cast hb
  have hδa : 4 < δ * a := by
    have : 8 ≤ m * K := by rw [div_le_iff₀ hm0] at hK; linarith
    simp only [δ]; nlinarith
  have hδ : 2 * ((a : ℝ) + b) < δ * a * (b + 1) := by
    have hb0 : (0 : ℝ) ≤ b := by positivity
    nlinarith
  obtain ⟨T, w, hWF, hlv, he, h1, D, hs, h0, hD, T', hWF', hlv', hcl, hsc⟩ :=
    construction a b (by omega) (by omega) δ hδ0 hδ1 hδ
  rw [hn'] at hlv hlv' hD
  refine ⟨T, w, 1, hWF, hlv, one_pos, he, h1, D, hs, h0, fun x hx y hy => ?_, T', hWF', hlv',
    hcl, hsc⟩
  have := hD x hx y hy
  have : δ < ε := by simp only [δ]; linarith
  rw [mul_one]; linarith

/-! ## Rooted trees whose vertices may have more than two children

The paper's minimum is over all rooted phylogenetic trees on X. A vertex may have k ≥ 2
children. Below such trees get the same treatment: heights of the branching vertices,
edge weights as height differences, the edge above the top vertex weighted minus its height,
least squares, and the score as the length at the least-squares weighting. -/

inductive MT | leaf (x : ℕ) | node (cs : List MT)

mutual
def mlv : MT → Finset ℕ
  | .leaf x => {x}
  | .node cs => mlvs cs
def mlvs : List MT → Finset ℕ
  | [] => ∅
  | t :: ts => mlv t ∪ mlvs ts
end

mutual
/-- Every vertex has at least two children, and distinct children have disjoint leaf sets. -/
def WFm : MT → Prop
  | .leaf _ => True
  | .node cs => 2 ≤ cs.length ∧ WFs cs
def WFs : List MT → Prop
  | [] => True
  | t :: ts => WFm t ∧ Disjoint (mlv t) (mlvs ts) ∧ WFs ts
end

mutual
def MH : MT → Type
  | .leaf _ => Unit
  | .node cs => ℝ × MHs cs
def MHs : List MT → Type
  | [] => Unit
  | t :: ts => MH t × MHs ts
end

def mtop : (T : MT) → MH T → ℝ
  | .leaf _, _ => 0
  | .node _, w => w.1

mutual
def medges : (T : MT) → MH T → List ℝ
  | .leaf _, _ => []
  | .node cs, w => mlist cs w.1 w.2
def mlist : (cs : List MT) → ℝ → MHs cs → List ℝ
  | [], _, _ => []
  | t :: ts, h, w => (h - mtop t w.1) :: (medges t w.1 ++ mlist ts h w.2)
end

/-- Length: edges below branching vertices, plus the edge above the top vertex (minus its height). -/
def mlength (T : MT) (w : MH T) : ℝ := (medges T w).sum - mtop T w

mutual
def msumH : (T : MT) → MH T → ℝ
  | .leaf _, _ => 0
  | .node cs, w => ((cs.length : ℝ) - 1) * w.1 + msumHs cs w.2
def msumHs : (cs : List MT) → MHs cs → ℝ
  | [], _ => 0
  | t :: ts, w => msumH t w.1 + msumHs ts w.2
end

mutual
/-- Formula (1) for general trees: a vertex with k children counts k − 1 times. -/
theorem mformula1 : ∀ (T : MT) (w : MH T), mlength T w = msumH T w
  | .leaf _, _ => by simp [mlength, medges, mtop, msumH]
  | .node cs, w => by
    have := mformula1s cs w.1 w.2
    have ht : mtop (.node cs) w = w.1 := rfl
    simp only [mlength, medges, msumH, ht, this]; ring
theorem mformula1s : ∀ (cs : List MT) (h : ℝ) (w : MHs cs),
    (mlist cs h w).sum = (cs.length : ℝ) * h + msumHs cs w
  | [], _, _ => by simp [mlist, msumHs]
  | t :: ts, h, w => by
    have h1 := mformula1 t w.1
    have h2 := mformula1s ts h w.2
    simp only [mlength] at h1
    simp only [mlist, List.sum_cons, List.sum_append, h2, msumHs, List.length_cons]
    push_cast; linarith
end

mutual
/-- Induced distance: twice the height of the last common ancestor. -/
def mdist : (T : MT) → MH T → ℕ → ℕ → ℝ
  | .leaf _, _, _, _ => 0
  | .node cs, w, x, y => mdistL cs w.1 w.2 x y
def mdistL : (cs : List MT) → ℝ → MHs cs → ℕ → ℕ → ℝ
  | [], _, _, _, _ => 0
  | t :: ts, h, w, x, y =>
    if x ∈ mlv t ∧ y ∈ mlv t then mdist t w.1 x y
    else if x ∈ mlv t ∨ y ∈ mlv t then 2 * h else mdistL ts h w.2 x y
end

/-- The pairs of leaves (one orientation) whose last common ancestor is the vertex. -/
def CP : List MT → Finset (ℕ × ℕ)
  | [] => ∅
  | t :: ts => (mlv t ×ˢ mlvs ts) ∪ CP ts

theorem CP_sub : ∀ cs : List MT, ∀ p ∈ CP cs, p.1 ∈ mlvs cs ∧ p.2 ∈ mlvs cs
  | [], p, h => by simp [CP] at h
  | t :: ts, p, h => by
    simp only [CP, mem_union, mem_product] at h
    rcases h with ⟨h1, h2⟩ | h
    · exact ⟨by simp [mlvs, h1], by simp [mlvs, h2]⟩
    · have := CP_sub ts p h; exact ⟨by simp [mlvs, this.1], by simp [mlvs, this.2]⟩

theorem CP_disj (t : MT) (ts : List MT) (hd : Disjoint (mlv t) (mlvs ts)) :
    Disjoint (mlv t ×ˢ mlvs ts) (CP ts) := by
  rw [disjoint_left]; intro p hp hq
  exact disjoint_left.1 hd (mem_product.1 hp).1 (CP_sub ts p hq).1

theorem sum_CP_cons (f : ℕ × ℕ → ℝ) (t : MT) (ts : List MT) (hd : Disjoint (mlv t) (mlvs ts)) :
    ∑ p ∈ CP (t :: ts), f p = (∑ x ∈ mlv t, ∑ y ∈ mlvs ts, f (x, y)) + ∑ p ∈ CP ts, f p := by
  simp only [CP]; rw [sum_union (CP_disj t ts hd), sum_product]

def mavg (D : ℕ → ℕ → ℝ) (cs : List MT) : ℝ :=
  (∑ p ∈ CP cs, D p.1 p.2) / (CP cs).card

mutual
/-- Least-squares weighting: half the average distance over the pairs whose last common
ancestor is the vertex. -/
def mlsw (D : ℕ → ℕ → ℝ) : (T : MT) → MH T
  | .leaf _ => ()
  | .node cs => ((mavg D cs / 2, mlsws D cs) : ℝ × MHs cs)
def mlsws (D : ℕ → ℕ → ℝ) : (cs : List MT) → MHs cs
  | [] => ()
  | t :: ts => ((mlsw D t, mlsws D ts) : MH t × MHs ts)
end

def mQ (D : ℕ → ℕ → ℝ) (T : MT) (w : MH T) : ℝ :=
  offsum (fun x y => (D x y - mdist T w x y) ^ 2) (mlv T)

def QsL (D : ℕ → ℕ → ℝ) : (cs : List MT) → MHs cs → ℝ
  | [], _ => 0
  | t :: ts, w => mQ D t w.1 + QsL D ts w.2

theorem QL_decomp (D : ℕ → ℕ → ℝ) (hs : ∀ x y, D x y = D y x) :
    ∀ (cs : List MT) (h : ℝ) (w : MHs cs), WFs cs →
      offsum (fun x y => (D x y - mdistL cs h w x y) ^ 2) (mlvs cs)
        = QsL D cs w + 2 * ∑ p ∈ CP cs, (D p.1 p.2 - 2 * h) ^ 2
  | [], _, _, _ => by simp [offsum, mlvs, QsL, CP]
  | t :: ts, h, w, ⟨_, hd, hts⟩ => by
    simp only [mlvs]
    rw [offsum_union _ hd, sum_CP_cons _ t ts hd]
    have e1 : offsum (fun x y => (D x y - mdistL (t :: ts) h w x y) ^ 2) (mlv t)
        = mQ D t w.1 := by
      unfold mQ
      refine offsum_congr fun x hx y hy _ => ?_
      simp [mdistL, hx, hy]
    have e2 : offsum (fun x y => (D x y - mdistL (t :: ts) h w x y) ^ 2) (mlvs ts)
        = offsum (fun x y => (D x y - mdistL ts h w.2 x y) ^ 2) (mlvs ts) := by
      refine offsum_congr fun x hx y hy _ => ?_
      have hx' : x ∉ mlv t := disjoint_right.1 hd hx
      have hy' : y ∉ mlv t := disjoint_right.1 hd hy
      simp [mdistL, hx', hy']
    have e3 : ∑ x ∈ mlv t, ∑ y ∈ mlvs ts, (D x y - mdistL (t :: ts) h w x y) ^ 2
        = ∑ x ∈ mlv t, ∑ y ∈ mlvs ts, (D x y - 2 * h) ^ 2 := by
      refine sum_congr rfl fun x hx => sum_congr rfl fun y hy => ?_
      have hy' : y ∉ mlv t := disjoint_right.1 hd hy
      simp [mdistL, hx, hy']
    have e4 : ∑ x ∈ mlvs ts, ∑ y ∈ mlv t, (D x y - mdistL (t :: ts) h w x y) ^ 2
        = ∑ x ∈ mlv t, ∑ y ∈ mlvs ts, (D x y - 2 * h) ^ 2 := by
      rw [sum_comm]
      refine sum_congr rfl fun x hx => sum_congr rfl fun y hy => ?_
      have hy' : y ∉ mlv t := disjoint_right.1 hd hy
      simp [mdistL, hx, hy', hs y x]
    rw [e1, e2, e3, e4, QL_decomp D hs ts h w.2 hts]
    simp only [QsL]; ring

theorem mQ_node (D : ℕ → ℕ → ℝ) (hs : ∀ x y, D x y = D y x) (cs : List MT) (w : MH (.node cs))
    (h : WFs cs) :
    mQ D (.node cs) w = QsL D cs w.2 + 2 * ∑ p ∈ CP cs, (D p.1 p.2 - 2 * w.1) ^ 2 := by
  rw [← QL_decomp D hs cs w.1 w.2 h]; rfl

mutual
/-- The least-squares weighting minimises the least-squares objective. -/
theorem mlsw_min (D : ℕ → ℕ → ℝ) (hs : ∀ x y, D x y = D y x) :
    ∀ (T : MT), WFm T → ∀ w : MH T, mQ D T (mlsw D T) ≤ mQ D T w
  | .leaf _, _, _ => le_refl _
  | .node cs, ⟨_, hcs⟩, w => by
    rw [mQ_node D hs cs _ hcs, mQ_node D hs cs w hcs]
    have h1 := mlsws_min D hs cs hcs w.2
    have h2 : ∑ p ∈ CP cs, (D p.1 p.2 - 2 * (mlsw D (.node cs)).1) ^ 2
        ≤ ∑ p ∈ CP cs, (D p.1 p.2 - 2 * w.1) ^ 2 := by
      have : 2 * (mlsw D (.node cs)).1 = mavg D cs := by
        show 2 * (mavg D cs / 2) = _; ring
      rw [this, mavg]
      exact sq_dev (CP cs) (fun p => D p.1 p.2) (2 * w.1)
    show QsL D cs (mlsws D cs) + _ ≤ _
    linarith
theorem mlsws_min (D : ℕ → ℕ → ℝ) (hs : ∀ x y, D x y = D y x) :
    ∀ (cs : List MT), WFs cs → ∀ w : MHs cs, QsL D cs (mlsws D cs) ≤ QsL D cs w
  | [], _, _ => le_refl _
  | t :: ts, ⟨ht, _, hts⟩, w => by
    have h1 := mlsw_min D hs t ht w.1
    have h2 := mlsws_min D hs ts hts w.2
    show mQ D t (mlsw D t) + QsL D ts (mlsws D ts) ≤ mQ D t w.1 + QsL D ts w.2
    linarith
end

/-- NEME score of a general rooted tree: the length at the least-squares weighting. -/
def mscore (D : ℕ → ℕ → ℝ) (T : MT) : ℝ := mlength T (mlsw D T)
def mscores (D : ℕ → ℕ → ℝ) (cs : List MT) : ℝ := msumHs cs (mlsws D cs)

/-- Formula (3)/(4): a vertex with k children contributes
(k − 1) · (sum of D over its pairs) / (2 · number of its pairs). -/
theorem mscore_node (D : ℕ → ℕ → ℝ) (cs : List MT) :
    mscore D (.node cs) = ((cs.length : ℝ) - 1) * (mavg D cs / 2) + mscores D cs := by
  simp only [mscore, mformula1]; rfl

theorem mscores_nil (D : ℕ → ℕ → ℝ) : mscores D [] = 0 := rfl

theorem mscores_cons (D : ℕ → ℕ → ℝ) (t : MT) (ts : List MT) :
    mscores D (t :: ts) = mscore D t + mscores D ts := by
  simp only [mscores, mscore, mformula1]; rfl

theorem mscore_leaf (D : ℕ → ℕ → ℝ) (x : ℕ) : mscore D (.leaf x) = 0 := by
  simp [mscore, mformula1, msumH]

mutual
theorem mscore_nonneg (D : ℕ → ℕ → ℝ) (h0 : ∀ x y, 0 ≤ D x y) : ∀ T, 0 ≤ mscore D T
  | .leaf x => by rw [mscore_leaf]
  | .node cs => by
    rw [mscore_node]
    have := mscores_nonneg D h0 cs
    rcases cs with _ | ⟨t, ts⟩
    · simp [mavg, CP, mscores_nil]
    · have hk : (1 : ℝ) ≤ ((t :: ts).length : ℝ) := by simp
      have : 0 ≤ mavg D (t :: ts) :=
        div_nonneg (sum_nonneg fun p _ => h0 _ _) (by positivity)
      have : 0 ≤ ((t :: ts).length - 1 : ℝ) * (mavg D (t :: ts) / 2) :=
        mul_nonneg (by linarith) (by linarith)
      linarith
theorem mscores_nonneg (D : ℕ → ℕ → ℝ) (h0 : ∀ x y, 0 ≤ D x y) : ∀ cs, 0 ≤ mscores D cs
  | [] => le_refl _
  | t :: ts => by
    rw [mscores_cons]
    have := mscore_nonneg D h0 t
    have := mscores_nonneg D h0 ts
    linarith
end

mutual
def minner (D : ℕ → ℕ → ℝ) : MT → ℝ
  | .leaf _ => 0
  | .node cs => (∑ p ∈ CP cs, D p.1 p.2) + minners D cs
def minners (D : ℕ → ℕ → ℝ) : List MT → ℝ
  | [] => 0
  | t :: ts => minner D t + minners D ts
end

mutual
theorem minner_eq (D : ℕ → ℕ → ℝ) (hs : ∀ x y, D x y = D y x) :
    ∀ T, WFm T → 2 * minner D T = offsum D (mlv T)
  | .leaf x, _ => by simp [minner, offsum, mlv]
  | .node cs, ⟨_, hcs⟩ => by
    rw [minner, mlv, minners_eq D hs cs hcs]; ring
theorem minners_eq (D : ℕ → ℕ → ℝ) (hs : ∀ x y, D x y = D y x) :
    ∀ cs, WFs cs → offsum D (mlvs cs) = 2 * minners D cs + 2 * ∑ p ∈ CP cs, D p.1 p.2
  | [], _ => by simp [offsum, mlvs, minners, CP]
  | t :: ts, ⟨ht, hd, hts⟩ => by
    rw [mlvs, offsum_union D hd, ← minner_eq D hs t ht, minners_eq D hs ts hts,
      sum_CP_cons _ t ts hd]
    have : ∑ x ∈ mlvs ts, ∑ y ∈ mlv t, D x y = ∑ x ∈ mlv t, ∑ y ∈ mlvs ts, D x y := by
      rw [sum_comm]; exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => hs y x
    rw [this, minners]; ring
end

def sqs : List MT → ℕ
  | [] => 0
  | t :: ts => (mlv t).card ^ 2 + sqs ts

theorem card_CP : ∀ cs : List MT, WFs cs →
    2 * (CP cs).card + sqs cs = (mlvs cs).card ^ 2
  | [], _ => by simp [CP, sqs, mlvs]
  | t :: ts, ⟨_, hd, hts⟩ => by
    have ih := card_CP ts hts
    simp only [CP, sqs, mlvs]
    rw [card_union_of_disjoint (CP_disj t ts hd), card_union_of_disjoint hd, card_product]
    nlinarith [ih]

mutual
theorem mlv_nonempty : ∀ T, WFm T → (mlv T).Nonempty
  | .leaf x, _ => by simp [mlv]
  | .node cs, ⟨h2, hcs⟩ => by
    rw [mlv]; exact mlvs_nonempty cs hcs (by rintro rfl; simp at h2)
theorem mlvs_nonempty : ∀ cs, WFs cs → cs ≠ [] → (mlvs cs).Nonempty
  | [], _, h => absurd rfl h
  | t :: _, ⟨ht, _, _⟩, _ => by rw [mlvs]; exact (mlv_nonempty t ht).mono subset_union_left
end

/-- Lemma 1(ii) for general trees: a vertex with k children whose leaf set has s elements
has at most (k − 1)s²/4 pairs, so every coefficient is at least 2/s². -/
theorem four_card_CP (cs : List MT) (h2 : 2 ≤ cs.length) (h : WFs cs) :
    4 * ((CP cs).card : ℝ) ≤ ((cs.length : ℝ) - 1) * ((mlvs cs).card : ℝ) ^ 2 := by
  have hc := card_CP cs h
  have hc' : 2 * ((CP cs).card : ℝ) + (sqs cs : ℝ) = ((mlvs cs).card : ℝ) ^ 2 := by
    exact_mod_cast hc
  match cs, h2, h with
  | [a, b], _, ⟨_, hd, _, _, _⟩ =>
    have hd' : Disjoint (mlv a) (mlv b) := by simpa [mlvs] using hd
    have e1 : (CP [a, b]).card = (mlv a).card * (mlv b).card := by
      simp [CP, mlvs, card_product]
    have e2 : (mlvs [a, b]).card = (mlv a).card + (mlv b).card := by
      simp only [mlvs, union_empty]; exact card_union_of_disjoint hd'
    rw [e1, e2]
    simp only [List.length_cons, List.length_nil]
    push_cast
    nlinarith [sq_nonneg (((mlv a).card : ℝ) - (mlv b).card)]
  | a :: b :: c :: rest, _, _ =>
    have : (3 : ℝ) ≤ ((a :: b :: c :: rest).length : ℝ) := by simp; linarith
    have : (0 : ℝ) ≤ sqs (a :: b :: c :: rest) := by positivity
    nlinarith [sq_nonneg ((mlvs (a :: b :: c :: rest)).card : ℝ)]

mutual
theorem minner_le (D : ℕ → ℕ → ℝ) (h0 : ∀ x y, 0 ≤ D x y) :
    ∀ T, WFm T → 2 * minner D T ≤ ((mlv T).card : ℝ) ^ 2 * mscore D T
  | .leaf x, _ => by simp [minner, mscore_leaf]
  | .node cs, ⟨h2, hcs⟩ => by
    rw [mscore_node, minner, mlv]
    have ih := minners_le D h0 cs hcs
    have h4 := four_card_CP cs h2 hcs
    set S := ∑ p ∈ CP cs, D p.1 p.2
    have hS : 0 ≤ S := sum_nonneg fun p _ => h0 _ _
    have hP : (0 : ℝ) < (CP cs).card := by
      match cs, h2, hcs with
      | a :: b :: rest, _, ⟨ha, _, hb⟩ =>
        have na := mlv_nonempty a ha
        have nb := mlvs_nonempty (b :: rest) hb (by simp)
        have : (CP (a :: b :: rest)).Nonempty := by
          obtain ⟨x, hx⟩ := na; obtain ⟨y, hy⟩ := nb
          exact ⟨(x, y), by simp [CP, hx, hy]⟩
        exact_mod_cast this.card_pos
    set s : ℝ := ((mlvs cs).card : ℝ)
    set k : ℝ := (cs.length : ℝ)
    have e : (k - 1) * (mavg D cs / 2) * s ^ 2 = S * ((k - 1) * s ^ 2) / (2 * (CP cs).card) := by
      simp only [mavg]; field_simp; ring
    have h3 : 2 * S ≤ (k - 1) * (mavg D cs / 2) * s ^ 2 := by
      rw [e, le_div_iff₀ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left h4 hS]
    nlinarith
theorem minners_le (D : ℕ → ℕ → ℝ) (h0 : ∀ x y, 0 ≤ D x y) :
    ∀ cs, WFs cs → 2 * minners D cs ≤ ((mlvs cs).card : ℝ) ^ 2 * mscores D cs
  | [], _ => by simp [minners, mscores_nil]
  | t :: ts, ⟨ht, hd, hts⟩ => by
    rw [minners, mscores_cons, mlvs]
    have i1 := minner_le D h0 t ht
    have i2 := minners_le D h0 ts hts
    have s1 := mscore_nonneg D h0 t
    have s2 := mscores_nonneg D h0 ts
    rw [card_union_of_disjoint hd]
    push_cast
    have a : (0 : ℝ) ≤ (mlv t).card := by positivity
    have b : (0 : ℝ) ≤ (mlvs ts).card := by positivity
    have l1 : ((mlv t).card : ℝ) ^ 2 * mscore D t ≤
        (((mlv t).card : ℝ) + (mlvs ts).card) ^ 2 * mscore D t :=
      mul_le_mul_of_nonneg_right (by nlinarith) s1
    have l2 : ((mlvs ts).card : ℝ) ^ 2 * mscores D ts ≤
        (((mlv t).card : ℝ) + (mlvs ts).card) ^ 2 * mscores D ts :=
      mul_le_mul_of_nonneg_right (by nlinarith) s2
    nlinarith
end

/-! Binary trees are the case k = 2. -/

def toM : Tr → MT
  | .leaf x => .leaf x
  | .node l r => .node [toM l, toM r]

theorem mlv_toM : ∀ T : Tr, mlv (toM T) = lv T
  | .leaf x => by simp [toM, mlv, lv]
  | .node l r => by simp [toM, mlv, mlvs, lv, mlv_toM l, mlv_toM r]

theorem WFm_toM : ∀ T : Tr, WF T → WFm (toM T)
  | .leaf _, _ => trivial
  | .node l r, ⟨hl, hr, hd⟩ => by
    refine ⟨by simp, WFm_toM l hl, ?_, WFm_toM r hr, ?_, trivial⟩
    · simp [mlvs, mlv_toM, hd]
    · simp [mlvs]

/-- The score of a binary tree, seen as a general tree, is its binary score. -/
theorem mscore_toM (D : ℕ → ℕ → ℝ) : ∀ T : Tr, mscore D (toM T) = score D T
  | .leaf x => by simp [toM, mscore_leaf, score_leaf]
  | .node l r => by
    rw [toM, mscore_node, score_node, mscores_cons, mscores_cons, mscores_nil,
      mscore_toM D l, mscore_toM D r]
    have : mavg D [toM l, toM r] = avg D (lv l) (lv r) := by
      simp only [mavg, avg, cross, CP, mlvs, mlv_toM, union_empty, product_empty]
      rw [sum_product, card_product]; push_cast; ring
    rw [this]; simp; ring

/-- **UPGMA is within a factor n/2 of the minimum NEME score, over all rooted trees.**
For every non-negative symmetric dissimilarity on n ≥ 2 leaves, every tree that UPGMA can
output (any tie-breaking) scores at most n/2 times the score of any rooted tree on the same
leaves, vertices with any number k ≥ 2 of children allowed. -/
theorem upgma_factor_all_trees (n : ℕ) (hn : 2 ≤ n) (D : ℕ → ℕ → ℝ) (h0 : ∀ x y, 0 ≤ D x y)
    (hs : ∀ x y, D x y = D y x) (U : Tr) (hU : Run D (leaves n) U)
    (T : MT) (hT : WFm T) (hTl : mlv T = range n) :
    mscore D (toM U) ≤ (n / 2 : ℝ) * mscore D T := by
  rw [mscore_toM]
  have hsum : ((leaves n).map sz).sum = n := by
    have h1 : ∀ i, sz (Tr.leaf i) = 1 := by simp [sz, lv]
    simp [leaves, Multiset.map_map, h1]
  have K := key D hs n _ _ hU (good_leaves n) hsum 0 le_rfl (fun _ _ _ _ =>
    div_nonneg (cross_nonneg D h0 _ _) (by positivity))
  obtain ⟨hUw, hUl⟩ := run_lv D _ _ hU (good_leaves n)
  have hUl' : lv U = range n := by
    rw [hUl, leaves, Multiset.map_map, ← Finset.sup_def]; ext i; simp [Finset.mem_sup, lv]
  have hsc : ((leaves n).map (score D)).sum = 0 := by
    simp [leaves, Multiset.map_map, score_leaf]
  have hin : ((leaves n).map (inner D)).sum = 0 := by
    simp [leaves, Multiset.map_map, Function.comp_def, inner]
  rw [hsc, hin] at K
  simp only [zero_mul, add_zero, sub_zero] at K
  have e : 2 * inner D U = 2 * minner D T := by
    rw [inner_eq_offsum D hs U hUw, minner_eq D hs T hT, hUl', hTl]
  have L := minner_le D h0 T hT
  rw [hTl, card_range] at L
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  rw [div_mul_eq_mul_div, le_div_iff₀ (by norm_num)]
  nlinarith

end Neme
end
