import Mathlib
/-- `BM.Allowed f`: `f` is a possible trace of an involution on the dimension-7/2 space (Theorem 2). -/
def BM.Allowed (f : ℤ) : Prop :=
  ∃ b₁ b₂ b₃ b₄ b₅ : ℕ, b₂ ≤ b₃ ∧ b₃ ≤ b₄ ∧ b₄ ≤ b₅ ∧
    (0:ℤ) ≤ 81 - 16*b₅ - 64*b₃ - 96*b₁ ∧
    f = -166 + 256*b₅ + 4096*b₄ + 33792*b₃ + 196608*b₂ + 919040*b₁

def BM.vals : List ℤ := [-166, 90, 346, 602, 858, 1114, 4186, 4442, 4698, 4954, 5210, 8538, 8794,
  9050, 9306, 12890, 13146, 13402, 17242, 17498, 21594, 37978, 234586]

theorem BM.allowed_mem {f : ℤ} (h : BM.Allowed f) : f ∈ BM.vals := by
  obtain ⟨b₁, b₂, b₃, b₄, b₅, h1, h2, h3, h4, rfl⟩ := h
  have : b₁ = 0 := by omega
  have : b₃ ≤ 1 := by omega
  have : b₅ ≤ 5 := by omega
  subst b₁
  interval_cases b₃ <;> interval_cases b₅ <;> try omega
  all_goals (interval_cases b₄ <;> first | omega | (interval_cases b₂ <;> first | omega | simp [BM.vals]))

/-- No representation of the Baby Monster of dimension 3724378 has allowed traces on 2A and 2B. -/
theorem BM.no_baby_monster (a b c d : ℕ) (hdim : a + 4371*b + 96255*c + 1139374*d = 3724378)
    (hA : BM.Allowed (a - 493*b + 4863*c - 26962*d))
    (hB : BM.Allowed (a + 275*b + 2047*c + 8878*d)) : False := by
  obtain ⟨b₁, b₂, b₃, b₄, b₅, h1, h2, h3, h4, hB⟩ := hB
  obtain ⟨c₁, c₂, c₃, c₄, c₅, g1, g2, g3, g4, hA⟩ := hA
  have : b₁ = 0 := by omega
  have : c₁ = 0 := by omega
  subst b₁ c₁
  have hd : d ≤ 3 := by omega
  have hb3 : b₃ ≤ 1 := by omega
  have hc3 : c₃ ≤ 1 := by omega
  have hb5 : b₅ ≤ 5 := by omega
  have hc5 : c₅ ≤ 5 := by omega
  have eB : 16*(b:ℤ) + 368*c + 4416*d + (b₅ + 16*b₄ + 132*b₃ + 768*b₂) = 14549 := by omega
  have eA : 19*(b:ℤ) + 357*c + 4556*d + (c₅ + 16*c₄ + 132*c₃ + 768*c₂) = 14549 := by omega
  have m : b₅ + 4*b₃ = 5 := by omega
  clear hA hB
  interval_cases b₃ <;> interval_cases c₃ <;> interval_cases d <;>
    (have hb4 : b₄ ≤ 5 := by omega) <;> interval_cases b₄ <;> omega

theorem BM.no_monster (a b : ℕ) (hdim : a + 196883*b = 3724378)
    (hA : BM.Allowed (a + 4371*b)) : False := by
  have hA := BM.allowed_mem hA
  simp only [BM.vals, List.mem_cons, List.not_mem_nil, or_false] at hA
  omega

theorem BM.no_double_cover (m e : ℕ) (hdim : m + 96256*e = 3724378) (_he : 0 < e)
    (hz : BM.Allowed (m - 96256*e)) : False := by
  have hz := BM.allowed_mem hz
  simp only [BM.vals, List.mem_cons, List.not_mem_nil, or_false] at hz
  omega
#print axioms BM.no_baby_monster
#print axioms BM.no_monster
#print axioms BM.no_double_cover
/-- Counts of twisted states of dimensions 1, 3/2, 2, 5/2 for an involution at c = 72 (bosonic). -/
def BM.Counts (d₁ d₃ d₂ d₅ : ℕ) : Prop :=
  d₁ ≤ d₂ ∧ d₃ ≤ d₅ ∧ 24*(d₅ + d₂ + d₁) + 96*d₃ ≤ 121

theorem BM.monster_c72 (a b c d x₁ x₃ x₂ x₅ y₁ y₃ y₂ y₅ : ℕ)
    (hdim : a + 196883*b + 21296876*c + 842609326*d = 2593096794)
    (hx : BM.Counts x₁ x₃ x₂ x₅) (hy : BM.Counts y₁ y₃ y₂ y₅)
    (hA : (a:ℤ) + 4371*b + 91884*c + 1139374*d
      = 33882 + 4096*x₅ + 196608*x₂ + 3686400*x₃ + 42991616*x₁)
    (hB : (a:ℤ) + 275*b - 2324*c + 12974*d
      = 33882 + 4096*y₅ + 196608*y₂ + 3686400*y₃ + 42991616*y₁) :
    (a, b, c, d) = (7, 7, 3, 3) ∧ (x₁, x₃, x₂, x₅) = (0, 1, 0, 1) ∧ (y₁, y₃, y₂, y₅) = (0, 0, 0, 0) := by
  obtain ⟨p1, p2, p3⟩ := hx
  obtain ⟨q1, q2, q3⟩ := hy
  have eA : 47*(b:ℤ) + 5177*c + 205437*d + (x₅ + 48*x₂ + 900*x₃ + 10496*x₁) = 633072 := by omega
  have eB : 48*(b:ℤ) + 5200*c + 205712*d + (y₅ + 48*y₂ + 900*y₃ + 10496*y₁) = 633072 := by omega
  have m1 : y₅ = 0 ∧ y₃ = 0 := by
    have e : (y₅:ℤ) + 4*y₃ = 16*(39567 - 3*b - 325*c - 12857*d - 3*y₂ - 56*y₃ - 656*y₁) := by linarith
    have e' : ∃ k : ℤ, (y₅:ℤ) + 4*y₃ = 16*k := ⟨_, e⟩
    clear * - e' q3
    omega
  obtain ⟨rfl, rfl⟩ := m1
  have g1 : y₁ ≤ 2 := by clear * - q1 q3; omega
  have g2 : x₁ ≤ 2 := by clear * - p1 p3; omega
  have h2 : y₂ ≤ 5 := by clear * - q3; omega
  have h3 : x₂ ≤ 5 := by clear * - p3; omega
  have h5 : x₅ ≤ 5 := by clear * - p3; omega
  have key : (633072 - 48*((x₅:ℤ) + 48*x₂ + 900*x₃ + 10496*x₁)
      + 47*(48*y₂ + 10496*y₁)) % 4096 = 0 := by
    have e : 633072 - 48*((x₅:ℤ) + 48*x₂ + 900*x₃ + 10496*x₁) + 47*(48*y₂ + 10496*y₁)
        = 4096*(c + 47*d) := by push_cast at eB; linarith
    rw [e]; exact Int.mul_emod_right _ _
  have fin : ∀ x₁ ∈ Finset.range 3, ∀ x₃ ∈ Finset.range 2, ∀ x₂ ∈ Finset.range 6, ∀ x₅ ∈ Finset.range 6,
      ∀ y₁ ∈ Finset.range 3, ∀ y₂ ∈ Finset.range 6, x₁ ≤ x₂ → x₃ ≤ x₅ →
      24*(x₅ + x₂ + x₁) + 96*x₃ ≤ 121 → y₁ ≤ y₂ → 24*(y₂ + y₁) ≤ 121 →
      (633072 - 48*((x₅:ℤ) + 48*x₂ + 900*x₃ + 10496*x₁) + 47*(48*y₂ + 10496*y₁)) % 4096 = 0 →
      x₁ = 0 ∧ x₃ = 1 ∧ x₂ = 0 ∧ x₅ = 1 ∧ y₁ = 0 ∧ y₂ = 0 := by decide +kernel
  have g3 : x₃ ≤ 1 := by clear * - p3; omega
  have q3' : 24*(y₂ + y₁) ≤ 121 := by clear * - q3; omega
  have := fin x₁ (Finset.mem_range.2 (Nat.lt_succ_of_le g2)) x₃ (Finset.mem_range.2 (Nat.lt_succ_of_le g3))
    x₂ (Finset.mem_range.2 (Nat.lt_succ_of_le h3)) x₅ (Finset.mem_range.2 (Nat.lt_succ_of_le h5))
    y₁ (Finset.mem_range.2 (Nat.lt_succ_of_le g1)) y₂ (Finset.mem_range.2 (Nat.lt_succ_of_le h2)) p1 p2 p3 q1 q3' key
  clear key fin
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := this
  have hd : d ≤ 3 := by clear * - hdim; omega
  have hc : (c:ℤ) = 144 - 47*d := by push_cast at eA eB; linarith
  have hb : 48*(b:ℤ) = 633072 - 5200*c - 205712*d := by push_cast at eB; linarith
  clear * - hd hc hb hdim
  have hd3 : d = 3 := by interval_cases d <;> omega
  subst hd3
  have hc3 : c = 3 := by omega
  subst hc3
  have hb7 : b = 7 := by omega
  subst hb7
  have ha7 : a = 7 := by omega
  subst ha7
  simp
#print axioms BM.monster_c72
