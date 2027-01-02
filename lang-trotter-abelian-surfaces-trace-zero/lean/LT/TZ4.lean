import LT.TZ3

/-! # Level-one counts for GSp₄ (part 2: counting) -/

open Finset BigOperators Matrix

namespace TZ

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

local notation "q" => Fintype.card F

abbrev V4 (F : Type*) := Fin 4 → F

lemma comp_empty {μ : F} (hμ : μ ≠ 0) {c0 c1 : Fin 4 → F}
    (hli : ¬ LinearIndependent F ![c0, c1]) : Comp μ c0 c1 = ∅ := by
  by_contra hne
  obtain ⟨⟨x, y⟩, hxy⟩ := Finset.nonempty_iff_ne_empty.mpr hne
  simp only [Comp, mem_filter, mem_univ, true_and] at hxy
  obtain ⟨e1, e2, e3, e4, -⟩ := hxy
  apply hli
  rw [LinearIndependent.pair_iff]
  intro s t h
  have hx := congrArg (fun v => om v x) h
  have hy := congrArg (fun v => om v y) h
  simp only [om_add_left, om_smul_left, e1, e2, e3, e4] at hx hy
  simp only [om, Pi.zero_apply, zero_mul, sub_zero, add_zero] at hx hy
  constructor
  · have : s * μ = 0 := by simpa using hx
    exact (mul_eq_zero.mp this).resolve_right hμ
  · have : t * μ = 0 := by simpa using hy
    exact (mul_eq_zero.mp this).resolve_right hμ

/-- column 4-tuples `(c₀, c₁, c₂, c₃)` of GSp₄ elements with multiplier `μ` -/
def GS (μ : F) : Finset ((V4 F × V4 F) × (V4 F × V4 F)) :=
  univ.filter (fun w => om w.1.1 w.1.2 = 0 ∧ w.2 ∈ Comp μ w.1.1 w.1.2)

open scoped Classical in
/-- Lagrangian frames -/
noncomputable def Fr : Finset (V4 F × V4 F) :=
  univ.filter (fun c => LinearIndependent F ![c.1, c.2] ∧ om c.1 c.2 = 0)

open scoped Classical in
lemma sum_over_frames {μ : F} (hμ : μ ≠ 0) (P : V4 F → V4 F → V4 F → V4 F → Prop)
    [∀ a b c d, Decidable (P a b c d)] :
    ((GS μ).filter (fun w => P w.1.1 w.1.2 w.2.1 w.2.2)).card =
      ∑ c ∈ (Fr : Finset (V4 F × V4 F)), ((Comp μ c.1 c.2).filter (fun xy => P c.1 c.2 xy.1 xy.2)).card := by
  rw [GS, filter_filter, card_filter, Fintype.sum_prod_type]
  rw [Fr, sum_filter]
  apply Finset.sum_congr rfl; intro c _
  by_cases hli : LinearIndependent F ![c.1, c.2]
  · by_cases h0 : om c.1 c.2 = 0
    · rw [if_pos ⟨hli, h0⟩, card_filter]
      rw [Comp, sum_filter]
      apply Finset.sum_congr rfl; intro xy _
      simp only [Comp, mem_filter, mem_univ, true_and, h0]
      split_ifs <;> tauto
    · rw [if_neg (fun h => h0 h.2)]
      apply Finset.sum_eq_zero; intro xy _; simp [h0]
  · rw [if_neg (fun h => hli h.1)]
    apply Finset.sum_eq_zero; intro xy _
    rw [comp_empty hμ hli]; simp

/-! ## antisymmetric frames -/

def phi1 (t : F × F × F × F) : V4 F × V4 F := (![t.1, t.2.1, 0, -t.2.2.2], ![t.2.2.1, -t.1, t.2.2.2, 0])
def phi0 (t : F × F × F × F) : V4 F × V4 F := (![t.1, t.2.1, 0, 0], ![t.2.2.1, t.2.2.2, 0, 0])

def D1 : Finset (F × F × F × F) := univ.filter (fun t => t.2.2.2 ≠ 0)
def D0 : Finset (F × F × F × F) := univ.filter (fun t => t.1 * t.2.2.2 - t.2.1 * t.2.2.1 ≠ 0)

lemma li_phi1 (t : F × F × F × F) (h : t.2.2.2 ≠ 0) :
    LinearIndependent F ![(phi1 t).1, (phi1 t).2] := by
  rw [LinearIndependent.pair_iff]
  intro s u hsu
  have h2 := congrFun hsu 2
  have h3 := congrFun hsu 3
  simp [phi1] at h2 h3
  exact ⟨by tauto, by tauto⟩

lemma li_phi0 (t : F × F × F × F) :
    LinearIndependent F ![(phi0 t).1, (phi0 t).2] ↔ t.1 * t.2.2.2 - t.2.1 * t.2.2.1 ≠ 0 := by
  obtain ⟨a, b, e, d⟩ := t
  simp only [phi0]
  constructor
  · intro hli hΔ
    rw [LinearIndependent.pair_iff] at hli
    by_cases hbd : d = 0 ∧ b = 0
    · by_cases hae : e = 0 ∧ a = 0
      · have := hli 1 0 (by ext i; fin_cases i <;> simp [hae.1, hae.2, hbd.1, hbd.2])
        simp at this
      · have := hli e (-a) (by ext i; fin_cases i <;> simp [hbd.1, hbd.2] <;> ring)
        apply hae; constructor
        · exact this.1
        · simpa using this.2
    · have := hli d (-b) (by
        ext i; fin_cases i <;> simp <;> first | ring1 | linear_combination hΔ | linear_combination -hΔ)
      apply hbd; exact ⟨this.1, by simpa using this.2⟩
  · intro hΔ
    rw [LinearIndependent.pair_iff]
    intro s u hsu
    have h0 := congrFun hsu 0
    have h1 := congrFun hsu 1
    simp at h0 h1
    have e1 : s * (a * d - b * e) = 0 := by linear_combination d * h0 - e * h1
    have e2 : u * (a * d - b * e) = 0 := by linear_combination a * h1 - b * h0
    exact ⟨(mul_eq_zero.mp e1).resolve_right hΔ, (mul_eq_zero.mp e2).resolve_right hΔ⟩

open scoped Classical in
lemma As_frames :
    (Fr : Finset (V4 F × V4 F)).filter (fun c => As c.1 c.2) =
      (D1 : Finset (F × F × F × F)).image phi1 ∪ (D0 : Finset (F × F × F × F)).image phi0 := by
  ext ⟨c0, c1⟩
  simp only [Fr, mem_filter, mem_univ, true_and, mem_union, mem_image, D1, D0]
  constructor
  · rintro ⟨⟨hli, h01⟩, hA⟩
    obtain ⟨hA1, hA2, hA3⟩ := hA
    by_cases hc : c1 2 = 0
    · right
      have h3 : c0 3 = 0 := by linear_combination hA2 - hc
      refine ⟨(c0 0, c0 1, c1 0, c1 1), ?_, ?_⟩
      · rw [← li_phi0]
        convert hli using 3 <;> (ext i; fin_cases i <;> simp [phi0, hA1, hA3, hc, h3]) <;>
          first | exact hc | linear_combination 2 * hc | linear_combination -hA2 - hc | linear_combination -hA2 | linear_combination hA2 | linear_combination hc
      · simp only [phi0, Prod.mk.injEq]
        constructor <;> (ext i; fin_cases i <;> simp [hA1, hA3, hc, h3]) <;>
          first | exact hc | linear_combination 2 * hc | linear_combination -hA2 - hc | linear_combination -hA2 | linear_combination hA2 | linear_combination hc
    · left
      refine ⟨(c0 0, c0 1, c1 0, c1 2), hc, ?_⟩
      have h11 : c1 1 = - c0 0 := by
        simp only [om, hA1, hA3] at h01
        have : c1 2 * (c0 0 + c1 1) = 0 := by linear_combination h01 + c1 1 * hA2
        have := (mul_eq_zero.mp this).resolve_left hc
        linear_combination this
      simp only [phi1, Prod.mk.injEq]
      constructor <;> (ext i; fin_cases i <;> simp [hA1, hA3, h11]) <;>
        first | linear_combination hA2 | linear_combination -hA2 | linear_combination (-2:F) * hA2 | linear_combination (2:F) * hA2
  · rintro (⟨t, ht, h⟩ | ⟨t, ht, h⟩)
    · simp only [phi1, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
      have hl := li_phi1 t ht; simp only [phi1] at hl
      refine ⟨⟨li_phi1 t ht, ?_⟩, ?_⟩
      · simp [phi1, om]; ring
      · simp [As, phi1]
    · simp only [phi0, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
      have hl := (li_phi0 t).mpr ht; simp only [phi0] at hl
      refine ⟨⟨hl, ?_⟩, ?_⟩
      · simp [om]
      · simp [As]

end TZ
