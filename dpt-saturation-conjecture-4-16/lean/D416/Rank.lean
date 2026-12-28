import Mathlib
/-!
# Planar rigidity rows

Points `p i = (i, i²)` in `ℚ²` (no three on a line). The row of a pair `ab` is the vector in
`(ℚ²)ⁿ` with `p a - p b` in place `a` and `p b - p a` in place `b`.
-/
namespace D416
open Module Submodule

variable {n : ℕ}

abbrev V (n : ℕ) := Fin n → ℚ × ℚ

def px (i : Fin n) : ℚ := ((i : ℕ) : ℚ)
def pt (i : Fin n) : ℚ × ℚ := (px i, px i ^ 2)

def row (a b : Fin n) : V n := fun k =>
  if k = a then pt a - pt b else if k = b then pt b - pt a else 0

lemma px_inj {a b : Fin n} (h : px a = px b) : a = b := by
  unfold px at h; exact Fin.ext (by exact_mod_cast h)

lemma px_sub_ne {a b : Fin n} (h : a ≠ b) : px a - px b ≠ 0 :=
  sub_ne_zero.mpr fun e => h (px_inj e)

/-- the span of the rows of the pairs `ab` inside `Y` with `E a b` -/
def R (E : Fin n → Fin n → Prop) (Y : Finset (Fin n)) : Submodule ℚ (V n) :=
  span ℚ {v | ∃ a ∈ Y, ∃ b ∈ Y, a ≠ b ∧ E a b ∧ v = row a b}

lemma row_mem_R {E : Fin n → Fin n → Prop} {Y : Finset (Fin n)} {a b : Fin n} (ha : a ∈ Y)
    (hb : b ∈ Y) (hab : a ≠ b) (h : E a b) : row a b ∈ R E Y :=
  subset_span ⟨a, ha, b, hb, hab, h, rfl⟩

lemma R_mono {E E' : Fin n → Fin n → Prop} {Y Y' : Finset (Fin n)} (hE : ∀ a b, E a b → E' a b)
    (hY : Y ⊆ Y') : R E Y ≤ R E' Y' :=
  span_mono (by
    rintro v ⟨a, ha, b, hb, hab, h, rfl⟩
    exact ⟨a, hY ha, b, hY hb, hab, hE _ _ h, rfl⟩)

lemma row_apply_out {a b c : Fin n} (ha : c ≠ a) (hb : c ≠ b) : row a b c = 0 := by
  simp [row, ha, hb]

lemma R_vanish {E : Fin n → Fin n → Prop} {Y : Finset (Fin n)} {c : Fin n} (hc : c ∉ Y) :
    ∀ w ∈ R E Y, w c = 0 := by
  intro w hw
  have hle : R E Y ≤ LinearMap.ker (LinearMap.proj c : V n →ₗ[ℚ] ℚ × ℚ) := by
    apply span_le.mpr
    rintro v ⟨a, ha, b, hb, hab, h, rfl⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.proj_apply]
    exact row_apply_out (fun h => hc (h ▸ ha)) (fun h => hc (h ▸ hb))
  simpa using hle hw

lemma indep_pair {a b c : Fin n} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (s t : ℚ)
    (h : s • (pt c - pt a) + t • (pt c - pt b) = 0) : s = 0 ∧ t = 0 := by
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  simp only [pt, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub,
    Prod.snd_sub, smul_eq_mul, Prod.fst_zero, Prod.snd_zero] at h1 h2
  have ht : t * (px c - px b) * (px b - px a) = 0 := by
    linear_combination h2 - (px c + px a) * h1
  have t0 : t = 0 := by
    rcases mul_eq_zero.mp ht with h | h
    · rcases mul_eq_zero.mp h with h | h
      · exact h
      · exact absurd h (px_sub_ne hbc.symm)
    · exact absurd h (px_sub_ne hab.symm)
  subst t0
  have : s * (px c - px a) = 0 := by linear_combination h1
  rcases mul_eq_zero.mp this with h | h
  · exact ⟨h, rfl⟩
  · exact absurd h (px_sub_ne hac.symm)

/-- adding a new vertex `c` joined to two old vertices raises the rank by two -/
lemma grow (W : Submodule ℚ (V n)) {a b c : Fin n} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hW : ∀ w ∈ W, w c = 0) :
    finrank ℚ W + 2 ≤ finrank ℚ ↥(W ⊔ span ℚ (Set.range ![row a c, row b c])) := by
  have hac' : row a c c = pt c - pt a := by simp [row, hac.symm]
  have hbc' : row b c c = pt c - pt b := by simp [row, hbc.symm]
  have hli : LinearIndependent ℚ ![row a c, row b c] := by
    rw [LinearIndependent.pair_iff]
    intro s t hst
    have := congrFun hst c
    simp only [Pi.add_apply, Pi.smul_apply, hac', hbc', Pi.zero_apply] at this
    exact indep_pair hab hac hbc s t this
  have hU : finrank ℚ ↥(span ℚ (Set.range ![row a c, row b c])) = 2 := by
    rw [finrank_span_eq_card hli]; simp
  have hdis : W ⊓ span ℚ (Set.range ![row a c, row b c]) = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    rcases mem_inf.mp hx with ⟨hxW, hxU⟩
    obtain ⟨f, rfl⟩ := (mem_span_range_iff_exists_fun ℚ).mp hxU
    have h0 := hW _ hxW
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.add_apply,
      Pi.smul_apply, hac', hbc'] at h0
    obtain ⟨hs, ht⟩ := indep_pair hab hac hbc _ _ h0
    simp [Fin.sum_univ_two, hs, ht]
  have := finrank_sup_add_finrank_inf_eq W (span ℚ (Set.range ![row a c, row b c]))
  rw [hdis, finrank_bot, hU] at this
  omega

/-- growing a vertex set one vertex at a time -/
theorem grow_R (E : Fin n → Fin n → Prop) (S : Finset (Fin n)) (P : Finset (Fin n) → Prop)
    (hstep : ∀ Y, P Y → Y ⊆ S → Y ≠ S → ∃ a ∈ Y, ∃ b ∈ Y, ∃ c ∈ S, c ∉ Y ∧ a ≠ b ∧
      E a c ∧ E b c ∧ P (insert c Y)) :
    ∀ k Y, P Y → Y ⊆ S → (S \ Y).card = k → finrank ℚ (R E Y) + 2 * k ≤ finrank ℚ (R E S) := by
  intro k
  induction k with
  | zero =>
    intro Y _ hYS hk
    have : S ⊆ Y := by
      intro x hx; by_contra h
      have : x ∈ S \ Y := Finset.mem_sdiff.mpr ⟨hx, h⟩
      rw [Finset.card_eq_zero] at hk; simp [hk] at this
    rw [Finset.Subset.antisymm hYS this]; simp
  | succ k ih =>
    intro Y hP hYS hk
    have hne : Y ≠ S := by rintro rfl; simp at hk
    obtain ⟨a, ha, b, hb, c, hcS, hcY, hab, hEa, hEb, hP'⟩ := hstep Y hP hYS hne
    have hac : a ≠ c := fun h => hcY (h ▸ ha)
    have hbc : b ≠ c := fun h => hcY (h ▸ hb)
    have hY'S : insert c Y ⊆ S := Finset.insert_subset hcS hYS
    have hk' : (S \ insert c Y).card = k := by
      rw [Finset.sdiff_insert, Finset.card_erase_of_mem (Finset.mem_sdiff.mpr ⟨hcS, hcY⟩), hk]
      rfl
    have h1 := ih _ hP' hY'S hk'
    have h2 := grow (R E Y) hab hac hbc (fun w hw => R_vanish hcY w hw)
    have h3 : R E Y ⊔ span ℚ (Set.range ![row a c, row b c]) ≤ R E (insert c Y) := by
      apply sup_le (R_mono (fun _ _ h => h) (Finset.subset_insert _ _))
      apply span_le.mpr
      rintro v ⟨i, rfl⟩
      fin_cases i
      · exact row_mem_R (Finset.mem_insert_of_mem ha) (Finset.mem_insert_self _ _) hac hEa
      · exact row_mem_R (Finset.mem_insert_of_mem hb) (Finset.mem_insert_self _ _) hbc hEb
    have h4 := finrank_mono h3
    omega

end D416
