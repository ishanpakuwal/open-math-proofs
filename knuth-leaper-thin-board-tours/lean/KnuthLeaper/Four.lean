import KnuthLeaper.Lower

namespace KL

open Finset

variable {k n : ℕ}

/-- Cycle-neighbours of `a` outside `H`. -/
def exits {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {v : V} (p : G.Walk v v)
    (H : Finset V) (a : V) : Finset V :=
  (univ.filter (fun b => s(a, b) ∈ p.edges)).filter (· ∉ H)

lemma comp_exit_sum (hk : 1 ≤ k) {v : Fin n × Fin (2*k+1)} (p : (leaperGraph k n).Walk v v)
    (hp : p.IsHamiltonianCycle) (c : ℕ) :
    (∑ a ∈ comp k n c 1, (exits p (comp k n c 1) a).card) +
      2 * ((comp k n c 1).filter (fun a => ¬ (a.2 : ℕ) % 2 = 0)).card
      = 2 * ((comp k n c 1).filter (fun a => (a.2 : ℕ) % 2 = 0)).card := by
  classical
  set H := comp k n c 1
  have hadj : ∀ a b, s(a, b) ∈ p.edges → (leaperGraph k n).Adj a b :=
    fun a b h => p.adj_of_mem_edges h
  exact count_out (fun a b => s(a, b) ∈ p.edges)
    (fun a b h => by rw [Sym2.eq_swap]; exact h) (ham_deg_two p hp) H
    (fun a => (a.2 : ℕ) % 2 = 0)
    (by
      intro a ha b hb hab
      simp only [H, comp, mem_filter, mem_univ, true_and] at ha hb
      rcases adj_cases hk (hadj a b hab) with ⟨h1, _⟩ | ⟨_, _, h3⟩
      · exact absurd (ha.1.trans hb.1.symm) h1
      · exact h3)
    (by
      intro a ha b hb hab
      simp only [H, comp, mem_filter, mem_univ, true_and] at ha hb
      rcases adj_cases hk (hadj a b hab) with ⟨_, h2⟩ | ⟨h1, h2, _⟩
      · rcases h2 with h2 | h2 <;> rw [h2] <;> omega
      · exact absurd ⟨h1 ▸ ha.1, h2.trans ha.2⟩ hb)

/-- If the exits of `H` total 2 and two distinct cells have the exits `y₁`, `y₂`, these are all. -/
lemma exits_only {V : Type*} [DecidableEq V] (H : Finset V) (e : V → Finset V)
    (hsum : ∑ a ∈ H, (e a).card = 2) {x₁ x₂ y₁ y₂ : V} (hx₁ : x₁ ∈ H) (hx₂ : x₂ ∈ H)
    (hne : x₁ ≠ x₂) (hy₁ : y₁ ∈ e x₁) (hy₂ : y₂ ∈ e x₂) {a b : V} (ha : a ∈ H) (hb : b ∈ e a) :
    (a = x₁ ∧ b = y₁) ∨ (a = x₂ ∧ b = y₂) := by
  have pos : ∀ x y, y ∈ e x → 1 ≤ (e x).card := fun x y h => card_pos.mpr ⟨y, h⟩
  have two : ∀ x, x ∈ H → x ≠ x₁ → x ≠ x₂ → (e x).card = 0 := by
    intro x hx h1 h2
    have hsub : ({x, x₁, x₂} : Finset V) ⊆ H := by
      intro z hz; simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl <;> assumption
    have := sum_le_sum_of_subset (f := fun z => (e z).card) hsub
    rw [sum_insert (by simp [h1, h2]), sum_insert (by simp [hne]), sum_singleton] at this
    have := pos x₁ y₁ hy₁; have := pos x₂ y₂ hy₂; omega
  have hpair : (e x₁).card + (e x₂).card ≤ 2 := by
    have hsub : ({x₁, x₂} : Finset V) ⊆ H := by
      intro z hz; simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    have := sum_le_sum_of_subset (f := fun z => (e z).card) hsub
    rw [sum_insert (by simp [hne]), sum_singleton] at this; omega
  have one : ∀ x y y', y ∈ e x → y' ∈ e x → (e x).card ≤ 1 → y' = y := by
    intro x y y' h h' hc
    exact card_le_one.mp hc _ h' _ h
  by_cases h1 : a = x₁
  · subst h1; left; refine ⟨rfl, one a y₁ b hy₁ hb ?_⟩
    have := pos x₂ y₂ hy₂; omega
  by_cases h2 : a = x₂
  · subst h2; right; refine ⟨rfl, one a y₂ b hy₂ hb ?_⟩
    have := pos x₁ y₁ hy₁; omega
  have := two a ha h1 h2
  rw [card_eq_zero] at this; rw [this] at hb; simp at hb

lemma divmod {q t c : ℕ} (hc : c < q) : (q * t + c) % q = c ∧ (q * t + c) / q = t := by
  have hq : 0 < q := by omega
  constructor
  · rw [Nat.mul_comm, Nat.add_comm, Nat.add_mul_mod_self_right]; exact Nat.mod_eq_of_lt hc
  · rw [Nat.mul_comm, Nat.add_comm, Nat.add_mul_div_right _ _ hq, Nat.div_eq_of_lt hc]; simp

/-- No tour on the 4k × (2k+1) board. -/
theorem no_tour_four (hk : 2 ≤ k) : ¬ HasTour k (4*k) := by
  classical
  rintro ⟨v, p, hp⟩
  set H1 := comp k (4*k) (2*k-1) 1
  set H2 := comp k (4*k) (2*k-2) 1
  have hT : ∀ c, c < 2*k → ∀ t, 2*k * t + c < 4*k ↔ t < 2 := by
    intro c hc t; constructor
    · intro h; by_contra h'
      have : 2*k*2 ≤ 2*k*t := Nat.mul_le_mul_left _ (by omega)
      omega
    · intro h; interval_cases t <;> omega
  have hsum : ∀ c, c < 2*k → ∑ a ∈ comp k (4*k) c 1, (exits p (comp k (4*k) c 1) a).card = 2 := by
    intro c hc
    have h := comp_exit_sum (by omega) p hp c
    obtain ⟨hE, hO⟩ := comp_counts (n := 4*k) (by omega) c 2 hc (hT c hc)
    rw [hE, hO] at h
    simp only [Nat.reduceDiv, Nat.reduceAdd, mul_one] at h
    omega
  -- the four corner cells
  let a1 : Fin (4*k) × Fin (2*k+1) := (⟨4*k-1, by omega⟩, ⟨0, by omega⟩)
  let a2 : Fin (4*k) × Fin (2*k+1) := (⟨4*k-1, by omega⟩, ⟨2*k, by omega⟩)
  let b1 : Fin (4*k) × Fin (2*k+1) := (⟨4*k-2, by omega⟩, ⟨2*k, by omega⟩)
  let b2 : Fin (4*k) × Fin (2*k+1) := (⟨4*k-2, by omega⟩, ⟨0, by omega⟩)
  have e1 : 4*k-1 = 2*k*1 + (2*k-1) := by omega
  have e2 : 4*k-2 = 2*k*1 + (2*k-2) := by omega
  have dm1 := divmod (q := 2*k) (t := 1) (c := 2*k-1) (by omega)
  have dm2 := divmod (q := 2*k) (t := 1) (c := 2*k-2) (by omega)
  have ha1 : a1 ∈ H1 := by simp only [H1, comp, mem_filter, mem_univ, true_and, a1]; rw [e1]; omega
  have ha2 : a2 ∈ H1 := by simp only [H1, comp, mem_filter, mem_univ, true_and, a2]; rw [e1]; omega
  have hb1 : b1 ∈ H2 := by simp only [H2, comp, mem_filter, mem_univ, true_and, b1]; rw [e2]; omega
  have hb2 : b2 ∈ H2 := by simp only [H2, comp, mem_filter, mem_univ, true_and, b2]; rw [e2]; omega
  have hnot12 : ∀ x, x ∈ H1 → x ∉ H2 := by
    intro x h1 h2; simp only [H1, H2, comp, mem_filter, mem_univ, true_and] at h1 h2; omega
  -- forced edges at the corners a1, a2
  have forced : ∀ (a b c : Fin (4*k) × Fin (2*k+1)), b ≠ c →
      (∀ x, (leaperGraph k (4*k)).Adj a x → x = b ∨ x = c) → s(a, b) ∈ p.edges := by
    intro a b c hbc hnb
    have hd := ham_deg_two p hp a
    have hsub : univ.filter (fun x => s(a, x) ∈ p.edges) ⊆ {b, c} := by
      intro x hx; simp only [mem_filter, mem_univ, true_and] at hx
      rcases hnb x (p.adj_of_mem_edges hx) with rfl | rfl <;> simp
    have heq := eq_of_subset_of_card_le hsub (by rw [hd, card_pair hbc])
    have : b ∈ univ.filter (fun x => s(a, x) ∈ p.edges) := by rw [heq]; simp
    simpa using this
  have adjx : ∀ (a x : Fin (4*k) × Fin (2*k+1)), (leaperGraph k (4*k)).Adj a x →
      (Nat.dist a.1 x.1 = 1 ∧ Nat.dist a.2 x.2 = 2*k) ∨ (Nat.dist a.1 x.1 = 2*k ∧ Nat.dist a.2 x.2 = 1) :=
    fun a x h => h
  have f1 : s(a1, b1) ∈ p.edges := by
    apply forced a1 b1 (⟨2*k-1, by omega⟩, ⟨1, by omega⟩)
    · intro h; simp only [b1, Prod.mk.injEq, Fin.mk.injEq] at h; omega
    · intro x hx
      have hx1 := x.1.isLt; have hx2 := x.2.isLt
      rcases adjx _ _ hx with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp only [a1, Nat.dist] at h1 h2
      · left; ext <;> simp [b1] <;> omega
      · right; ext <;> simp <;> omega
  have f2 : s(a2, b2) ∈ p.edges := by
    apply forced a2 b2 (⟨2*k-1, by omega⟩, ⟨2*k-1, by omega⟩)
    · intro h; simp only [b2, Prod.mk.injEq, Fin.mk.injEq] at h; omega
    · intro x hx
      have hx1 := x.1.isLt; have hx2 := x.2.isLt
      rcases adjx _ _ hx with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp only [a2, Nat.dist] at h1 h2
      · left; refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
        · change (x.1 : ℕ) = 4*k-2; omega
        · change (x.2 : ℕ) = 0; omega
      · right; refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
        · change (x.1 : ℕ) = 2*k-1; omega
        · change (x.2 : ℕ) = 2*k-1; omega
  have hne_a : a1 ≠ a2 := by intro h; simp only [a1, a2, Prod.mk.injEq, Fin.mk.injEq] at h; omega
  have hne_b : b1 ≠ b2 := by intro h; simp only [b1, b2, Prod.mk.injEq, Fin.mk.injEq] at h; omega
  have mem_ex : ∀ H x y, s(x, y) ∈ p.edges → y ∉ H → y ∈ exits p H x := by
    intro H x y h hy; simp [exits, h, hy]
  have sw : ∀ x y : Fin (4*k) × Fin (2*k+1), s(x, y) ∈ p.edges → s(y, x) ∈ p.edges := by
    intro x y h; rw [Sym2.eq_swap]; exact h
  -- exits of H1 go to H2 and vice versa
  have out1 : ∀ a b, a ∈ H1 → b ∈ exits p H1 a → b ∈ H2 := by
    intro a b ha hb
    rcases exits_only H1 (exits p H1) (hsum _ (by omega)) ha1 ha2 hne_a
      (mem_ex H1 a1 b1 f1 (hnot12 b1 |>.mt (not_not.mpr hb1)))
      (mem_ex H1 a2 b2 f2 (hnot12 b2 |>.mt (not_not.mpr hb2))) ha hb with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact hb1
    · exact hb2
  have hnot21 : ∀ x, x ∈ H2 → x ∉ H1 := fun x h2 h1 => hnot12 x h1 h2
  have out2 : ∀ a b, a ∈ H2 → b ∈ exits p H2 a → b ∈ H1 := by
    intro a b ha hb
    rcases exits_only H2 (exits p H2) (hsum _ (by omega)) hb1 hb2 hne_b
      (mem_ex H2 b1 a1 (sw _ _ f1) (hnot21 a1 |>.mt (not_not.mpr ha1)))
      (mem_ex H2 b2 a2 (sw _ _ f2) (hnot21 a2 |>.mt (not_not.mpr ha2))) ha hb with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact ha1
    · exact ha2
  -- the union is closed, contradiction
  have hw : ((⟨0, by omega⟩, ⟨0, by omega⟩) : Fin (4*k) × Fin (2*k+1)) ∉ H1 ∪ H2 := by
    simp only [H1, H2, comp, mem_union, mem_filter, mem_univ, true_and, Nat.zero_mod]; omega
  obtain ⟨a, ha, b, hb, hab⟩ := ham_crosses p hp (H1 ∪ H2) (mem_union_left _ ha1) hw
  rw [mem_union] at ha hb
  push Not at hb
  rcases ha with ha | ha
  · exact hb.2 (out1 a b ha (mem_ex H1 a b hab hb.1))
  · exact hb.1 (out2 a b ha (mem_ex H2 a b hab hb.2))

end KL
