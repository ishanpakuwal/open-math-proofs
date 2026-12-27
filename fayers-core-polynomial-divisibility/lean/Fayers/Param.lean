import Fayers.SSet

/-!
# The parametrisation of pairs of s-sets (Fayers' proof of Theorem 4.2)

A *raw solution* for `(u, v)` is a pair `(x, y)` of valid functions with
`y j = x (j + a) - a + s u j = x (j + b) - b + s v j` for all `j`.
When `b - a` is a unit mod `s`, every `(u, v)` with `Σ u = a`, `Σ v = b` has a raw solution
(`hx`, `hy`), unique up to adding a constant. Normalising the sums gives a map from
`U × V` onto the set of normalised raw solutions, with fibres the `s` cyclic shifts.
-/

open Finset

namespace Fayers

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {s : ℕ} [NeZero s] (a b : ℤ)

def Raw (u v x y : ZMod s → ℤ) : Prop :=
  Valid x ∧ Valid y ∧ ∀ j, y j = x (j + a) - a + s * u j ∧ y j = x (j + b) - b + s * v j

def Normal (x y : ZMod s → ℤ) : Prop :=
  ∑ r, x r = ∑ r : ZMod s, (r.val : ℤ) ∧ ∑ r, y r = ∑ r : ZMod s, (r.val : ℤ)

/-- shift of a vector -/
def shU (c : ZMod s) (u : ZMod s → ℤ) : ZMod s → ℤ := fun j => u (j - c)

/-- shift of an s-set -/
def Sh (c : ZMod s) (x : ZMod s → ℤ) : ZMod s → ℤ := fun j => x (j - c) + c.val

/-- the attached vectors -/
def attU (x y : ZMod s → ℤ) : ZMod s → ℤ := fun j => (y j - x (j + a) + a) / s

variable {a b}

lemma att_eq {u v x y : ZMod s → ℤ} (h : Raw a b u v x y) :
    attU a x y = u ∧ attU b x y = v := by
  have hs : (s : ℤ) ≠ 0 := by have := NeZero.ne s; omega
  constructor <;> funext j <;> simp only [attU]
  · rw [show y j - x (j + a) + a = s * u j by linarith [(h.2.2 j).1]]
    exact Int.mul_ediv_cancel_left _ hs
  · rw [show y j - x (j + b) + b = s * v j by linarith [(h.2.2 j).2]]
    exact Int.mul_ediv_cancel_left _ hs

lemma sum_comp_sub (g : ZMod s → ℤ) (c : ZMod s) : ∑ j, g (j - c) = ∑ j, g j :=
  Fintype.sum_equiv (Equiv.subRight c) _ _ (fun _ => rfl)

lemma sum_comp_add (g : ZMod s → ℤ) (c : ZMod s) : ∑ j, g (j + c) = ∑ j, g j :=
  Fintype.sum_equiv (Equiv.addRight c) _ _ (fun _ => rfl)

lemma shU_shU (c d : ZMod s) (u : ZMod s → ℤ) : shU c (shU d u) = shU (c + d) u := by
  funext j; simp only [shU]; congr 1; ring

lemma shU_zero (u : ZMod s → ℤ) : shU 0 u = u := by funext j; simp [shU]

lemma Sh_zero (x : ZMod s → ℤ) : Sh 0 x = x := by funext j; simp [Sh]

lemma sum_Sh (c : ZMod s) (x : ZMod s → ℤ) : ∑ j, Sh c x j = ∑ j, x j + s * c.val := by
  simp only [Sh, sum_add_distrib, sum_comp_sub, sum_const, card_univ, ZMod.card, nsmul_eq_mul]

lemma raw_Sh {u v x y : ZMod s → ℤ} (h : Raw a b u v x y) (c : ZMod s) :
    Raw a b (shU c u) (shU c v) (Sh c x) (Sh c y) := by
  refine ⟨fun j => ?_, fun j => ?_, fun j => ⟨?_, ?_⟩⟩
  · simp only [Sh]; push_cast; rw [h.1, ZMod.natCast_zmod_val]; ring
  · simp only [Sh]; push_cast; rw [h.2.1, ZMod.natCast_zmod_val]; ring
  · simp only [Sh, shU]; rw [(h.2.2 (j - c)).1, show j + a - c = j - c + a by ring]; ring
  · simp only [Sh, shU]; rw [(h.2.2 (j - c)).2, show j + b - c = j - c + b by ring]; ring

/-- Two raw solutions for the same `(u, v)` differ by a constant. -/
lemma raw_unique (hδ : IsUnit ((b - a : ℤ) : ZMod s)) {u v x y x' y' : ZMod s → ℤ}
    (h : Raw a b u v x y) (h' : Raw a b u v x' y') :
    ∃ t : ℤ, (∀ j, x' j = x j + t) ∧ (∀ j, y' j = y j + t) := by
  set δ : ZMod s := ((b - a : ℤ) : ZMod s)
  have hstep : ∀ j, x' (j + δ) - x (j + δ) = x' j - x j := by
    intro j
    have e1 := h.2.2 (j - a); have e2 := h'.2.2 (j - a)
    have hj1 : j - (a : ZMod s) + a = j := by ring
    have hj2 : j - (a : ZMod s) + b = j + δ := by simp only [δ]; push_cast; ring
    rw [hj1, hj2] at e1 e2
    linarith [e1.1, e1.2, e2.1, e2.2]
  have hiter : ∀ n : ℕ, x' ((n : ZMod s) * δ) - x ((n : ZMod s) * δ) = x' 0 - x 0 := by
    intro n; induction n with
    | zero => simp
    | succ n ih => rw [show ((n + 1 : ℕ) : ZMod s) * δ = (n : ZMod s) * δ + δ by push_cast; ring,
        hstep, ih]
  refine ⟨x' 0 - x 0, fun j => ?_, fun j => ?_⟩
  · have := hiter (j * δ⁻¹).val
    rw [ZMod.natCast_zmod_val, mul_assoc, mul_comm δ⁻¹, ZMod.mul_inv_of_unit _ hδ, mul_one] at this
    linarith
  · have hx := hiter ((j + a) * δ⁻¹).val
    rw [ZMod.natCast_zmod_val, mul_assoc, mul_comm δ⁻¹, ZMod.mul_inv_of_unit _ hδ, mul_one] at hx
    rw [(h.2.2 j).1, (h'.2.2 j).1]; linarith

/-- The key uniqueness: normalised raw solutions related by a shift are equal. -/
lemma raw_shift_unique (hδ : IsUnit ((b - a : ℤ) : ZMod s)) {u v x y x' y' : ZMod s → ℤ}
    (k : ZMod s) (h : Raw a b u v x y) (hn : Normal x y)
    (h' : Raw a b (shU k u) (shU k v) x' y') (hn' : Normal x' y') :
    k = 0 ∧ x' = x ∧ y' = y := by
  obtain ⟨t, ht1, ht2⟩ := raw_unique hδ (raw_Sh h k) h'
  have hs : (0 : ℤ) < s := by have := NeZero.ne s; omega
  have hsum : ∑ j, x' j = ∑ j, x j + s * k.val + s * t := by
    rw [sum_congr rfl (fun j _ => ht1 j), sum_add_distrib, sum_Sh]; simp
  rw [hn.1, hn'.1] at hsum
  have hkt : (k.val : ℤ) + t = 0 := by
    have : (s : ℤ) * (k.val + t) = 0 := by linarith
    rcases mul_eq_zero.1 this with h0 | h0
    · omega
    · exact h0
  have htd : (s : ℤ) ∣ t := by
    have e := ht1 0
    have c1 := h'.1 0
    have c2 := (raw_Sh h k).1 0
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have : ((x' 0 : ℤ) : ZMod s) = ((Sh k x 0 : ℤ) : ZMod s) + (t : ZMod s) := by
      rw [e]; push_cast; ring
    rw [c1, c2] at this
    linear_combination -this
  have hk0 : k.val = 0 := by
    obtain ⟨q, hq⟩ := htd
    have h1 : (k.val : ℤ) < s := val_lt' k
    have h2 : (0 : ℤ) ≤ k.val := by positivity
    have : (k.val : ℤ) = -(s * q) := by linarith
    have : q = 0 := by
      rcases lt_trichotomy q 0 with hq0 | hq0 | hq0
      · nlinarith
      · exact hq0
      · nlinarith
    subst this; omega
  have hk : k = 0 := (ZMod.val_eq_zero k).1 hk0
  subst hk
  have ht : t = 0 := by simp at hkt; exact hkt
  subst ht
  refine ⟨rfl, ?_, ?_⟩
  · funext j; rw [ht1 j, Sh_zero]; ring
  · funext j; rw [ht2 j, Sh_zero]; ring


lemma raw_tr {u v x y : ZMod s → ℤ} (h : Raw a b u v x y) (m : ℤ) :
    Raw a b u v (fun j => x j + s * m) (fun j => y j + s * m) := by
  refine ⟨fun j => ?_, fun j => ?_, fun j => ⟨?_, ?_⟩⟩
  · push_cast; rw [h.1]; simp
  · push_cast; rw [h.2.1]; simp
  · simp only; rw [(h.2.2 j).1]; ring
  · simp only; rw [(h.2.2 j).2]; ring

lemma sum_range_cast (g : ZMod s → ℤ) : ∑ r ∈ range s, g (r : ZMod s) = ∑ z, g z := by
  refine Finset.sum_nbij' (fun r : ℕ => (r : ZMod s)) (fun z => z.val) ?_ ?_ ?_ ?_ ?_
  · intro r _; exact mem_univ _
  · intro z _; exact mem_range.2 (ZMod.val_lt z)
  · intro r hr; exact ZMod.val_cast_of_lt (mem_range.1 hr)
  · intro z _; exact ZMod.natCast_zmod_val z
  · intro r _; rfl

lemma sum_reindex (hδ : IsUnit ((b - a : ℤ) : ZMod s)) (g : ZMod s → ℤ) :
    ∑ r ∈ range s, g ((r : ZMod s) * ((b - a : ℤ) : ZMod s) - a) = ∑ z, g z := by
  set δ : ZMod s := ((b - a : ℤ) : ZMod s)
  trans ∑ z : ZMod s, g (z * δ - a)
  · exact sum_range_cast (fun z => g (z * δ - (a : ZMod s)))
  apply Fintype.sum_bijective (fun z => z * δ - a)
  · constructor
    · intro z z' hz
      have : z * δ = z' * δ := by simpa using hz
      have := congrArg (· * δ⁻¹) this
      simpa [mul_assoc, ZMod.mul_inv_of_unit _ hδ] using this
    · intro w; refine ⟨(w + a) * δ⁻¹, ?_⟩
      simp only; rw [mul_assoc, mul_comm δ⁻¹, ZMod.mul_inv_of_unit _ hδ]; ring
  · intro z; rfl

section construct

variable (a b) (u v : ZMod s → ℤ)

/-- position of `j` along the cycle generated by `b - a`. -/
noncomputable def tpos (j : ZMod s) : ℕ := (j * (((b - a : ℤ) : ZMod s))⁻¹).val

/-- the raw solution, built by walking around the cycle. -/
noncomputable def hx (j : ZMod s) : ℤ :=
  (tpos a b j : ℤ) * (b - a) + s * ∑ r ∈ range (tpos a b j),
    (u ((r : ZMod s) * ((b - a : ℤ) : ZMod s) - a) - v ((r : ZMod s) * ((b - a : ℤ) : ZMod s) - a))

noncomputable def hy (i : ZMod s) : ℤ := hx a b u v (i + a) - a + s * u i

end construct

lemma tpos_spec (hδ : IsUnit ((b - a : ℤ) : ZMod s)) (j : ZMod s) :
    ((tpos a b j : ℕ) : ZMod s) * ((b - a : ℤ) : ZMod s) = j := by
  unfold tpos; rw [ZMod.natCast_zmod_val, mul_assoc, mul_comm _ ((b - a : ℤ) : ZMod s),
    ZMod.mul_inv_of_unit _ hδ, mul_one]

lemma tpos_lt (j : ZMod s) : tpos a b j < s := ZMod.val_lt _

lemma tpos_of_spec (hδ : IsUnit ((b - a : ℤ) : ZMod s)) {j : ZMod s} {t : ℕ} (ht : t < s)
    (h : (t : ZMod s) * ((b - a : ℤ) : ZMod s) = j) : tpos a b j = t := by
  unfold tpos; rw [← h, mul_assoc, ZMod.mul_inv_of_unit _ hδ, mul_one, ZMod.val_cast_of_lt ht]

lemma hx_step (hδ : IsUnit ((b - a : ℤ) : ZMod s)) {u v : ZMod s → ℤ}
    (hu : ∑ j, u j = a) (hv : ∑ j, v j = b) (j : ZMod s) :
    hx a b u v (j + ((b - a : ℤ) : ZMod s)) =
      hx a b u v j + (b - a) + s * (u (j - a) - v (j - a)) := by
  have hts := tpos_spec hδ j
  have hts' : ((tpos a b j : ℕ) : ZMod s) * ((b : ZMod s) - a) = j := by
    have := hts; push_cast at this; exact this
  have htl := tpos_lt (a := a) (b := b) j
  by_cases h1 : tpos a b j + 1 < s
  · have h2 : tpos a b (j + ((b - a : ℤ) : ZMod s)) = tpos a b j + 1 :=
      tpos_of_spec hδ h1 (by push_cast [Nat.cast_add]; rw [add_mul, hts', one_mul])
    unfold hx; rw [h2, sum_range_succ, hts]
    push_cast; ring
  · have ht1 : tpos a b j + 1 = s := by omega
    have h0 : j + ((b - a : ℤ) : ZMod s) = 0 := by
      have : ((tpos a b j + 1 : ℕ) : ZMod s) * ((b - a : ℤ) : ZMod s) = 0 := by
        rw [ht1]; simp
      push_cast [Nat.cast_add] at this; rw [add_mul, hts', one_mul] at this
      push_cast; exact this
    have hz : tpos a b (0 : ZMod s) = 0 := by unfold tpos; simp
    have hfull := sum_reindex hδ (fun z => u z - v z)
    rw [show range s = range (tpos a b j + 1) by rw [ht1], sum_range_succ, hts] at hfull
    have hab : ∑ z, (u z - v z) = a - b := by rw [sum_sub_distrib, hu, hv]
    rw [hab] at hfull
    rw [h0]; unfold hx; rw [hz]
    simp only [CharP.cast_eq_zero, zero_mul, range_zero, sum_empty, mul_zero, add_zero]
    have hs : ((tpos a b j : ℤ) + 1) = s := by exact_mod_cast ht1
    linear_combination (-(s : ℤ)) * hfull - (b - a) * hs

lemma raw_h (hδ : IsUnit ((b - a : ℤ) : ZMod s)) {u v : ZMod s → ℤ}
    (hu : ∑ j, u j = a) (hv : ∑ j, v j = b) :
    Raw a b u v (hx a b u v) (hy a b u v) := by
  set δ : ZMod s := ((b - a : ℤ) : ZMod s)
  have hvx : Valid (hx a b u v) := by
    intro j; unfold hx; push_cast
    rw [show ((b : ZMod s) - a) = δ by simp [δ], tpos_spec hδ]; simp
  refine ⟨hvx, fun i => ?_, fun i => ⟨rfl, ?_⟩⟩
  · simp only [hy]; push_cast; rw [hvx]; simp
  · have := hx_step hδ hu hv (i + a)
    rw [show i + (a : ZMod s) + δ = i + b by simp only [δ]; push_cast; ring,
      show i + (a : ZMod s) - a = i by ring] at this
    simp only [hy]; rw [this]; ring

section normal

variable (a b) (u v : ZMod s → ℤ)

noncomputable def nOf : ZMod s :=
  (((∑ r : ZMod s, (r.val : ℤ) - ∑ j, hx a b u v j) / s : ℤ) : ZMod s)

noncomputable def mOf : ℤ :=
  (∑ r : ZMod s, (r.val : ℤ) - ∑ j, hx a b u v j - s * (nOf a b u v).val) / (s * s)

noncomputable def ωx : ZMod s → ℤ := fun j => Sh (nOf a b u v) (hx a b u v) j + s * mOf a b u v
noncomputable def ωy : ZMod s → ℤ := fun j => Sh (nOf a b u v) (hy a b u v) j + s * mOf a b u v

end normal

lemma sum_valid {x : ZMod s → ℤ} (hx : Valid x) : (s : ℤ) ∣ ∑ r : ZMod s, (r.val : ℤ) - ∑ j, x j := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast
  simp only [show ∀ r, ((x r : ℤ) : ZMod s) = r from hx, ZMod.natCast_zmod_val, sub_self]

lemma raw_ω (hδ : IsUnit ((b - a : ℤ) : ZMod s)) {u v : ZMod s → ℤ}
    (hu : ∑ j, u j = a) (hv : ∑ j, v j = b) :
    Raw a b (shU (nOf a b u v) u) (shU (nOf a b u v) v) (ωx a b u v) (ωy a b u v) :=
  raw_tr (raw_Sh (raw_h hδ hu hv) _) _

lemma normal_ω (hδ : IsUnit ((b - a : ℤ) : ZMod s)) {u v : ZMod s → ℤ}
    (hu : ∑ j, u j = a) (hv : ∑ j, v j = b) : Normal (ωx a b u v) (ωy a b u v) := by
  have hr := raw_h hδ hu hv
  have hs : (s : ℤ) ≠ 0 := by have := NeZero.ne s; omega
  obtain ⟨D, hD⟩ := sum_valid hr.1
  have hn : nOf a b u v = (D : ZMod s) := by
    unfold nOf; rw [hD, Int.mul_ediv_cancel_left _ hs]
  have hdv : (s : ℤ) ∣ D - (nOf a b u v).val := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast
    rw [ZMod.natCast_zmod_val, hn]; simp
  obtain ⟨q, hq⟩ := hdv
  have hm : mOf a b u v = q := by
    unfold mOf
    rw [show ∑ r : ZMod s, (r.val : ℤ) - ∑ j, hx a b u v j - s * (nOf a b u v).val
      = (s * s) * q by rw [hD]; linear_combination (s : ℤ) * hq]
    exact Int.mul_ediv_cancel_left _ (mul_ne_zero hs hs)
  have hyx : ∑ j, hy a b u v j = ∑ j, hx a b u v j := by
    simp only [hy, sum_add_distrib, sum_sub_distrib, sum_comp_add (hx a b u v), ← mul_sum, hu,
      sum_const, card_univ, ZMod.card, nsmul_eq_mul]; ring
  have key : ∀ z : ZMod s → ℤ, ∑ j, z j = ∑ j, hx a b u v j →
      ∑ j, (Sh (nOf a b u v) z j + s * mOf a b u v) = ∑ r : ZMod s, (r.val : ℤ) := by
    intro z hz
    rw [sum_add_distrib, sum_Sh, hz, sum_const, card_univ, ZMod.card, nsmul_eq_mul, hm]
    linear_combination -hD - (s : ℤ) * hq
  exact ⟨key _ rfl, key _ hyx⟩

section bij

variable (U V : Finset (ZMod s → ℤ))

noncomputable def Pfin (a b : ℤ) : Finset ((ZMod s → ℤ) × (ZMod s → ℤ)) :=
  (U ×ˢ V).image (fun p => (ωx a b p.1 p.2, ωy a b p.1 p.2))

variable {U V}
variable (hδ : IsUnit ((b - a : ℤ) : ZMod s)) (hU : ∀ u ∈ U, ∑ j, u j = a)
  (hV : ∀ v ∈ V, ∑ j, v j = b) (hUs : ∀ u ∈ U, ∀ c, shU c u ∈ U) (hVs : ∀ v ∈ V, ∀ c, shU c v ∈ V)
include hδ hU hV hUs hVs

lemma mem_Pfin (p : (ZMod s → ℤ) × (ZMod s → ℤ)) :
    p ∈ Pfin U V a b ↔ Normal p.1 p.2 ∧ ∃ u ∈ U, ∃ v ∈ V, Raw a b u v p.1 p.2 := by
  constructor
  · intro h
    obtain ⟨⟨u, v⟩, huv, rfl⟩ := mem_image.1 h
    rw [mem_product] at huv
    exact ⟨normal_ω hδ (hU u huv.1) (hV v huv.2), _, hUs u huv.1 _, _, hVs v huv.2 _,
      raw_ω hδ (hU u huv.1) (hV v huv.2)⟩
  · rintro ⟨hn, u, hu, v, hv, hr⟩
    obtain ⟨_, e1, e2⟩ := raw_shift_unique hδ _ hr hn (raw_ω hδ (hU u hu) (hV v hv))
      (normal_ω hδ (hU u hu) (hV v hv))
    exact mem_image.2 ⟨(u, v), mem_product.2 ⟨hu, hv⟩, by rw [e1, e2]⟩

lemma sum_UV_eq {β : Type*} [AddCommMonoid β] (G : (ZMod s → ℤ) → (ZMod s → ℤ) → β) :
    ∑ q ∈ U ×ˢ V, G q.1 q.2 =
      ∑ p ∈ Pfin U V a b, ∑ c : ZMod s, G (shU c (attU a p.1 p.2)) (shU c (attU b p.1 p.2)) := by
  rw [← Finset.sum_product' (s := Pfin U V a b) (t := univ)
    (f := fun p c => G (shU c (attU a p.1 p.2)) (shU c (attU b p.1 p.2)))]
  refine Finset.sum_bij'
    (fun q _ => ((ωx a b q.1 q.2, ωy a b q.1 q.2), -nOf a b q.1 q.2))
    (fun pc _ => (shU pc.2 (attU a pc.1.1 pc.1.2), shU pc.2 (attU b pc.1.1 pc.1.2)))
    ?_ ?_ ?_ ?_ ?_
  · intro q hq
    exact mem_product.2 ⟨mem_image.2 ⟨q, hq, rfl⟩, mem_univ _⟩
  · intro pc hpc
    obtain ⟨hp, -⟩ := mem_product.1 hpc
    obtain ⟨_, u, hu, v, hv, hr⟩ := (mem_Pfin hδ hU hV hUs hVs pc.1).1 hp
    obtain ⟨e1, e2⟩ := att_eq hr
    rw [e1, e2]; exact mem_product.2 ⟨hUs u hu _, hVs v hv _⟩
  · intro q hq
    obtain ⟨hu, hv⟩ := mem_product.1 hq
    obtain ⟨e1, e2⟩ := att_eq (raw_ω hδ (hU _ hu) (hV _ hv))
    simp only; rw [e1, e2, shU_shU, shU_shU, neg_add_cancel, shU_zero, shU_zero]
  · intro pc hpc
    obtain ⟨hp, -⟩ := mem_product.1 hpc
    obtain ⟨hn, u, hu, v, hv, hr⟩ := (mem_Pfin hδ hU hV hUs hVs pc.1).1 hp
    obtain ⟨e1, e2⟩ := att_eq hr
    simp only; rw [e1, e2]
    have hu' : ∑ j, shU pc.2 u j = a := by simp only [shU, sum_comp_sub]; exact hU u hu
    have hv' : ∑ j, shU pc.2 v j = b := by simp only [shU, sum_comp_sub]; exact hV v hv
    have hr' := raw_ω hδ hu' hv'
    rw [shU_shU, shU_shU] at hr'
    obtain ⟨hk, ex, ey⟩ := raw_shift_unique hδ _ hr hn hr' (normal_ω hδ hu' hv')
    rw [ex, ey]
    have : -nOf a b (shU pc.2 u) (shU pc.2 v) = pc.2 := by linear_combination -hk
    rw [this]
  · intro q hq
    obtain ⟨hu, hv⟩ := mem_product.1 hq
    obtain ⟨e1, e2⟩ := att_eq (raw_ω hδ (hU _ hu) (hV _ hv))
    simp only; rw [e1, e2, shU_shU, shU_shU, neg_add_cancel, shU_zero, shU_zero]

end bij

end Fayers
