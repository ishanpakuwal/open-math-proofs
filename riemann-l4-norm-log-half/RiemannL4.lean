import Mathlib
open Finset

namespace RiemannL4

/-! ### Elementary sums -/

lemma inv_sqrt_step (j : ℕ) : 1 / √((j : ℝ) + 1) ≤ 2 * √((j : ℝ) + 1) - 2 * √(j : ℝ) := by
  have h0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have h1 := Real.sq_sqrt h0
  have h2 := Real.sq_sqrt (show (0 : ℝ) ≤ j + 1 by linarith)
  have h3 : 0 < √((j : ℝ) + 1) := Real.sqrt_pos.2 (by linarith)
  have h4 := Real.sqrt_nonneg (j : ℝ)
  rw [div_le_iff₀ h3]
  nlinarith [sq_nonneg (√((j : ℝ) + 1) - √(j : ℝ))]

lemma sum_inv_sqrt (n : ℕ) : ∑ j ∈ range n, 1 / √((j : ℝ) + 1) ≤ 2 * √(n : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ]; push_cast; linarith [inv_sqrt_step n]

/-- value attached to a residue: `v ↦ v^{-1/2}`, with `0` read as `β` -/
noncomputable def phi (β v : ℕ) : ℝ := if v = 0 then 1 / √(β : ℝ) else 1 / √(v : ℝ)

lemma phi_nonneg (β v : ℕ) : 0 ≤ phi β v := by unfold phi; split_ifs <;> positivity

lemma sum_periodic (F : ℕ → ℝ) (b : ℕ) (h : ∀ x, F (x + b) = F x) (g : ℕ) :
    ∑ x ∈ range (g * b), F x = g * ∑ x ∈ range b, F x := by
  have h' : ∀ k x, F (k * b + x) = F x := by
    intro k x
    induction k with
    | zero => simp
    | succ k ih => rw [show (k + 1) * b + x = (k * b + x) + b by ring, h, ih]
  induction g with
  | zero => simp
  | succ g ih => rw [add_mul, one_mul, sum_range_add, ih, sum_congr rfl fun x _ => h' g x]; push_cast; ring

/-- the residues `γδ mod β` are spread out -/
lemma residues (β δ : ℕ) (hβ : 0 < β) : ∑ γ ∈ range β, phi β (γ * δ % β) ≤ 2 * √(β : ℝ) := by
  obtain ⟨g, b, d, hg, hc, rfl, rfl⟩ : ∃ g b d, 0 < g ∧ Nat.Coprime b d ∧ β = g * b ∧ δ = g * d := by
    obtain ⟨g, b, d, hg, hc, h1, h2⟩ := Nat.exists_coprime' (m := β) (n := δ) (Nat.gcd_pos_of_pos_left _ hβ)
    exact ⟨g, b, d, hg, hc, by rw [h1]; ring, by rw [h2]; ring⟩
  have hb : 0 < b := Nat.pos_of_mul_pos_left hβ
  have h1 : ∀ γ, phi (g * b) (γ * (g * d) % (g * b)) = phi (g * b) (g * (γ * d % b)) := fun γ => by
    rw [show γ * (g * d) = g * (γ * d) by ring, Nat.mul_mod_mul_left]
  simp only [h1]
  rw [sum_periodic (fun γ => phi (g * b) (g * (γ * d % b))) b (fun x => by rw [add_mul, Nat.add_mul_mod_self_left]) g]
  have hinj : Set.InjOn (fun γ => γ * d % b) (range b : Set ℕ) := by
    intro x hx y hy h
    have hx' := mem_range.1 (mem_coe.1 hx); have hy' := mem_range.1 (mem_coe.1 hy)
    have : x ≡ y [MOD b] := Nat.ModEq.cancel_right_of_coprime (by rwa [Nat.coprime_iff_gcd_eq_one] at hc) h
    rwa [Nat.ModEq, Nat.mod_eq_of_lt hx', Nat.mod_eq_of_lt hy'] at this
  have h2 : ∑ γ ∈ range b, phi (g * b) (g * (γ * d % b)) ≤ ∑ v ∈ range b, phi (g * b) (g * v) := by
    rw [← sum_image (f := fun v => phi (g * b) (g * v)) hinj]
    refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => phi_nonneg _ _
    intro v hv
    obtain ⟨x, _, rfl⟩ := mem_image.1 hv
    exact mem_range.2 (Nat.mod_lt _ hb)
  have hg' : (0 : ℝ) < g := by exact_mod_cast hg
  have h3 : ∑ v ∈ range b, phi (g * b) (g * v) = (1 / √(g : ℝ)) * ∑ j ∈ range b, 1 / √((j : ℝ) + 1) := by
    obtain ⟨n, rfl⟩ : ∃ n, b = n + 1 := ⟨b - 1, by omega⟩
    rw [sum_range_succ', sum_range_succ (fun j : ℕ => 1 / √((j : ℝ) + 1)), mul_add (1 / √(g : ℝ)), mul_sum]
    congr 1
    · refine sum_congr rfl fun j _ => ?_
      rw [phi, if_neg (by positivity)]; push_cast
      rw [Real.sqrt_mul hg'.le]; field_simp
    · simp only [mul_zero, phi, if_true]; push_cast
      rw [Real.sqrt_mul hg'.le]; field_simp
  have h4 := sum_inv_sqrt b
  have h5 := Real.sq_sqrt hg'.le
  have h6 := Real.sqrt_pos.2 hg'
  calc (g : ℝ) * ∑ γ ∈ range b, phi (g * b) (g * (γ * d % b)) ≤ g * ((1 / √(g : ℝ)) * (2 * √(b : ℝ))) := by
        refine mul_le_mul_of_nonneg_left (h2.trans ?_) hg'.le
        rw [h3]; exact mul_le_mul_of_nonneg_left h4 (by positivity)
    _ = 2 * √((g * b : ℕ) : ℝ) := by
        push_cast; rw [Real.sqrt_mul hg'.le]; field_simp; rw [h5]

/-- for fixed `n` and `β`: the sum over `α ≥ 1` with `αβ < n` -/
lemma progression (n β A : ℕ) (hβ : 0 < β) :
    ∑ α ∈ (Icc 1 A).filter (fun α => α * β < n), 1 / √((n : ℝ) - α * β)
      ≤ if β < n then phi β (n % β) + 2 * √(n : ℝ) / β else 0 := by
  split_ifs with hn
  swap
  · rw [filter_false_of_mem, sum_empty]
    intro α hα h
    have := (mem_Icc.1 hα).1
    nlinarith
  have hβ' : (0 : ℝ) < β := by exact_mod_cast hβ
  -- write `n = q β + m` with `1 ≤ m ≤ β`
  obtain ⟨q, m, hm1, hm2, hq, hphi⟩ : ∃ q m : ℕ, 1 ≤ m ∧ m ≤ β ∧ n = q * β + m ∧ phi β (n % β) = 1 / √(m : ℝ) := by
    have hd := Nat.div_add_mod n β
    by_cases h : n % β = 0
    · have : 1 ≤ n / β := Nat.div_pos hn.le hβ
      obtain ⟨t, ht⟩ : ∃ t, n / β = t + 1 := ⟨n / β - 1, by omega⟩
      refine ⟨t, β, hβ, le_rfl, ?_, by simp [phi, h]⟩
      rw [h, ht] at hd; rw [← hd]; ring
    · exact ⟨n / β, n % β, Nat.pos_of_ne_zero h, (Nat.mod_lt _ hβ).le, by rw [mul_comm]; exact hd.symm, by simp [phi, h]⟩
  rw [hphi]
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
  have hsub : (Icc 1 A).filter (fun α => α * β < n) ⊆ (range q).image fun j => q - j := by
    intro α hα
    obtain ⟨h1, h2⟩ := mem_filter.1 hα
    have h3 := (mem_Icc.1 h1).1
    have : α ≤ q := by by_contra h; have : (q + 1) * β ≤ α * β := Nat.mul_le_mul_right _ (by omega); nlinarith
    exact mem_image.2 ⟨q - α, mem_range.2 (by omega), by omega⟩
  have hinj : Set.InjOn (fun j => q - j) (range q : Set ℕ) := by
    intro x hx y hy h
    have := mem_range.1 (mem_coe.1 hx); have := mem_range.1 (mem_coe.1 hy); simp only at h; omega
  have hval : ∀ j ∈ range q, (n : ℝ) - ((q - j : ℕ) : ℝ) * β = m + j * β := by
    intro j hj
    rw [Nat.cast_sub (mem_range.1 hj).le, hq]; push_cast; ring
  calc _ ≤ ∑ α ∈ (range q).image fun j => q - j, 1 / √((n : ℝ) - α * β) :=
        sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    _ = ∑ j ∈ range q, 1 / √((m : ℝ) + j * β) := by
        rw [sum_image hinj]; exact sum_congr rfl fun j hj => by rw [hval j hj]
    _ ≤ 1 / √(m : ℝ) + (1 / √(β : ℝ)) * (2 * √(q : ℝ)) := by
        cases q with
        | zero => simp
        | succ q =>
          rw [sum_range_succ']
          have h1 : ∑ k ∈ range q, 1 / √((m : ℝ) + ((k + 1 : ℕ) : ℝ) * β) ≤ (1 / √(β : ℝ)) * ∑ k ∈ range q, 1 / √((k : ℝ) + 1) := by
            rw [mul_sum]
            refine sum_le_sum fun k _ => ?_
            rw [div_mul_div_comm, one_mul, ← Real.sqrt_mul hβ'.le]
            refine one_div_le_one_div_of_le (Real.sqrt_pos.2 (by positivity)) (Real.sqrt_le_sqrt ?_)
            push_cast; nlinarith
          have h2 := sum_inv_sqrt q
          have h3 : √(q : ℝ) ≤ √((q + 1 : ℕ) : ℝ) := Real.sqrt_le_sqrt (by push_cast; linarith)
          have h4 : (1 / √(β : ℝ)) * ∑ k ∈ range q, 1 / √((k : ℝ) + 1) ≤ (1 / √(β : ℝ)) * (2 * √((q + 1 : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          simp only [Nat.cast_zero, zero_mul, add_zero]
          linarith
    _ ≤ _ := by
        have h1 : √(q : ℝ) * √(β : ℝ) ≤ √(n : ℝ) := by
          rw [← Real.sqrt_mul (Nat.cast_nonneg q)]
          refine Real.sqrt_le_sqrt ?_
          rw [hq]; push_cast; linarith
        have h2 := Real.sqrt_pos.2 hβ'
        have h3 := Real.sq_sqrt hβ'.le
        have h4 : (1 / √(β : ℝ)) * (2 * √(q : ℝ)) = 2 * (√(q : ℝ) * √(β : ℝ)) / β := by
          field_simp; rw [h3]; ring
        rw [h4]
        have : 2 * (√(q : ℝ) * √(β : ℝ)) / β ≤ 2 * √(n : ℝ) / β := by gcongr
        linarith

/-- **the inner sum is bounded** -/
lemma inner_sum (β δ A : ℕ) (hβ : 0 < β) :
    ∑ γ ∈ Icc 1 β, ∑ α ∈ (Icc 1 A).filter (fun α => α * β < γ * δ), 1 / √(((γ * δ : ℕ) : ℝ) - α * β) / √((γ * δ : ℕ) : ℝ) ≤ 5 := by
  have hβ' : (0 : ℝ) < β := by exact_mod_cast hβ
  have h1 : ∀ γ ∈ Icc 1 β, ∑ α ∈ (Icc 1 A).filter (fun α => α * β < γ * δ), 1 / √(((γ * δ : ℕ) : ℝ) - α * β) / √((γ * δ : ℕ) : ℝ)
      ≤ (1 / √(β : ℝ)) * phi β (γ * δ % β) + 2 / β := by
    intro γ _
    rw [← sum_div]
    have h := progression (γ * δ) β A hβ
    split_ifs at h with hn
    · have hn' : (β : ℝ) < ((γ * δ : ℕ) : ℝ) := by exact_mod_cast hn
      have h0 : 0 < √((γ * δ : ℕ) : ℝ) := Real.sqrt_pos.2 (by linarith)
      rw [div_le_iff₀ h0]
      refine h.trans ?_
      have h2 : 1 ≤ (1 / √(β : ℝ)) * √((γ * δ : ℕ) : ℝ) := by
        rw [one_div, inv_mul_eq_div, one_le_div (Real.sqrt_pos.2 hβ')]
        exact Real.sqrt_le_sqrt hn'.le
      have h3 := mul_le_mul_of_nonneg_left h2 (phi_nonneg β (γ * δ % β))
      calc _ ≤ phi β (γ * δ % β) * ((1 / √(β : ℝ)) * √((γ * δ : ℕ) : ℝ)) + 2 * √((γ * δ : ℕ) : ℝ) / β := by linarith
        _ = _ := by ring
    · have : (∑ α ∈ (Icc 1 A).filter (fun α => α * β < γ * δ), 1 / √(((γ * δ : ℕ) : ℝ) - α * β)) / √((γ * δ : ℕ) : ℝ) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg h (Real.sqrt_nonneg _)
      refine this.trans ?_
      have := phi_nonneg β (γ * δ % β)
      positivity
  refine (sum_le_sum h1).trans ?_
  rw [sum_add_distrib, ← mul_sum, sum_const, Nat.card_Icc]
  have h2 : ∑ γ ∈ Icc 1 β, phi β (γ * δ % β) = ∑ γ ∈ range β, phi β (γ * δ % β) := by
    have e : ∀ m, ∑ γ ∈ Icc 1 m, phi β (γ * δ % β) + phi β (0 * δ % β) = ∑ γ ∈ range m, phi β (γ * δ % β) + phi β (m * δ % β) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih => rw [sum_Icc_succ_top (by omega), sum_range_succ]; linarith
    have := e β
    rw [zero_mul, Nat.zero_mod, Nat.mul_mod_right] at this
    linarith
  rw [h2]
  have h3 := residues β δ hβ
  have h4 : (1 / √(β : ℝ)) * (2 * √(β : ℝ)) = 2 := by
    have := (Real.sqrt_pos.2 hβ').ne'
    field_simp
  have h5 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 1 / √(β : ℝ) by positivity)
  rw [h4] at h5
  have h6 : (β + 1 - 1) • (2 / (β : ℝ)) = 2 := by rw [nsmul_eq_mul]; push_cast [Nat.add_sub_cancel]; field_simp
  rw [h6]; linarith

/-! ### The counting problem -/

/-- the weight `(abcd)^{-1/2}` -/
noncomputable def wt (a b c d : ℕ) : ℝ := 1 / √((a * b * c * d : ℕ) : ℝ)

lemma wt_nonneg (a b c d : ℕ) : 0 ≤ wt a b c d := by unfold wt; positivity

/-- `T(N) = Σ (abcd)^{-1/2}` over `a² + b² = c² + d²` in `[1, N]` -/
noncomputable def T (N : ℕ) : ℝ :=
  ∑ a ∈ Icc 1 N, ∑ b ∈ Icc 1 N, ∑ c ∈ Icc 1 N, ∑ d ∈ Icc 1 N, if a ^ 2 + b ^ 2 = c ^ 2 + d ^ 2 then wt a b c d else 0

/-- normalised nontrivial solutions -/
def Nrm (a b c d : ℕ) : Prop := a ^ 2 + b ^ 2 = c ^ 2 + d ^ 2 ∧ a < c ∧ c ≤ d ∧ d < b

instance (a b c d : ℕ) : Decidable (Nrm a b c d) := by unfold Nrm; infer_instance

noncomputable def G (a b c d : ℕ) : ℝ := if Nrm a b c d then wt a b c d else 0

lemma G_nonneg (a b c d : ℕ) : 0 ≤ G a b c d := by unfold G; split_ifs; exacts [wt_nonneg _ _ _ _, le_rfl]

noncomputable def M (N : ℕ) : ℝ := ∑ a ∈ Icc 1 N, ∑ b ∈ Icc 1 N, ∑ c ∈ Icc 1 N, ∑ d ∈ Icc 1 N, G a b c d

/-- parameters of a normalised solution: `c - a = αβ`, `b - d = αγ`, `b + d = βδ`, `c + a = γδ` -/
lemma params {a b c d : ℕ} (ha : 1 ≤ a) (h : Nrm a b c d) : ∃ α β γ δ : ℕ, 1 ≤ α ∧ 1 ≤ β ∧ 1 ≤ γ ∧ 1 ≤ δ ∧
    c = a + α * β ∧ b = d + α * γ ∧ b + d = β * δ ∧ c + a = γ * δ ∧ γ ≤ β ∧ α * β < γ * δ := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  obtain ⟨X, hX⟩ : ∃ X, c = a + X := ⟨c - a, by omega⟩
  obtain ⟨Z, hZ⟩ : ∃ Z, b = d + Z := ⟨b - d, by omega⟩
  have hX0 : 0 < X := by omega
  have hZ0 : 0 < Z := by omega
  obtain ⟨α, β, γ, hα, hc, hβ, hγ⟩ := Nat.exists_coprime' (m := X) (n := Z) (Nat.gcd_pos_of_pos_left _ hX0)
  have e : X * (c + a) = Z * (b + d) := by subst hX hZ; nlinarith
  rw [hβ, hγ] at e
  have e' : β * (c + a) = γ * (b + d) := Nat.eq_of_mul_eq_mul_left hα (by linarith)
  have hβ0 : 0 < β := Nat.pos_of_ne_zero fun h => by subst h; omega
  have hγ0 : 0 < γ := Nat.pos_of_ne_zero fun h => by subst h; omega
  obtain ⟨δ, hδ⟩ : β ∣ b + d := hc.dvd_of_dvd_mul_left ⟨c + a, e'.symm⟩
  have hY : c + a = γ * δ := Nat.eq_of_mul_eq_mul_left hβ0 (by rw [e', hδ]; ring)
  have hδ0 : 0 < δ := Nat.pos_of_ne_zero fun h => by subst h; omega
  refine ⟨α, β, γ, δ, hα, hβ0, hγ0, hδ0, by rw [hX, hβ]; ring, by rw [hZ, hγ]; ring, hδ, hY, ?_, ?_⟩
  · have : γ * δ ≤ β * δ := by rw [← hY, ← hδ]; omega
    exact Nat.le_of_mul_le_mul_right this hδ0
  · rw [← hY, mul_comm, ← hβ]; omega

lemma wt_le {a b c d α β γ δ : ℕ} (ha : 1 ≤ a) (h : Nrm a b c d) (hc : c = a + α * β) (hW : b + d = β * δ)
    (hY : c + a = γ * δ) : wt a b c d ≤ 5 / ((β : ℝ) * δ) * (1 / √(((γ * δ : ℕ) : ℝ) - α * β) / √((γ * δ : ℕ) : ℝ)) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hW' : ((β : ℝ) * δ) = b + d := by exact_mod_cast hW.symm
  have hY' : ((γ * δ : ℕ) : ℝ) = c + a := by exact_mod_cast hY.symm
  have hc' : ((α : ℝ) * β) = c - a := by have : (c : ℝ) = a + α * β := by exact_mod_cast hc
                                         linarith
  have h1' : (a : ℝ) ^ 2 + b ^ 2 = c ^ 2 + d ^ 2 := by exact_mod_cast h1
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have h2' : (a : ℝ) < c := by exact_mod_cast h2
  have h3' : (c : ℝ) ≤ d := by exact_mod_cast h3
  have h4' : (d : ℝ) < b := by exact_mod_cast h4
  rw [hW', hY', hc', show (c : ℝ) + a - (c - a) = 2 * a by ring]
  have hb0 : (0 : ℝ) < b := by linarith
  have hd0 : (0 : ℝ) < d := by linarith
  have hc0 : (0 : ℝ) < c := by linarith
  have key : ((b : ℝ) + d) ^ 2 * (2 * a * (c + a)) ≤ 25 * (a * b * c * d) := by
    have k1 : ((b : ℝ) + d) ^ 2 ≤ 5 * (b * d) := by nlinarith
    calc _ ≤ 5 * ((b : ℝ) * d) * (2 * a * (c + a)) := by gcongr
      _ ≤ 5 * ((b : ℝ) * d) * (2 * a * (2 * c)) := by gcongr; linarith
      _ ≤ _ := by nlinarith [mul_pos (mul_pos (mul_pos (show (0 : ℝ) < a by linarith) hb0) hc0) hd0]
  have hs : ((b : ℝ) + d) * (√(2 * a) * √(c + a)) ≤ 5 * √((a * b * c * d : ℕ) : ℝ) := by
    rw [← Real.sqrt_mul (by linarith)]
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    push_cast; linarith
  have p1 : 0 < √((a * b * c * d : ℕ) : ℝ) := Real.sqrt_pos.2 (by push_cast; positivity)
  have p2 : 0 < √(2 * (a : ℝ)) := Real.sqrt_pos.2 (by linarith)
  have p3 : 0 < √((c : ℝ) + a) := Real.sqrt_pos.2 (by linarith)
  unfold wt
  rw [div_div, div_mul_div_comm, div_le_div_iff₀ p1 (by positivity)]
  linarith

/-- the number of harmonic terms -/
noncomputable def H (N : ℕ) : ℝ := ∑ n ∈ Icc 1 N, 1 / (n : ℝ)

lemma H_nonneg (N : ℕ) : 0 ≤ H N := sum_nonneg fun _ _ => by positivity

/-- the nontrivial solutions contribute `O((log N)²)` -/
lemma M_le (N : ℕ) : M N ≤ 25 * H (2 * N) ^ 2 := by
  classical
  let I := Icc 1 N
  let J := Icc 1 (2 * N)
  let S : Finset (ℕ × ℕ × ℕ × ℕ) := (I ×ˢ I ×ˢ I ×ˢ I).filter fun x => Nrm x.1 x.2.1 x.2.2.1 x.2.2.2
  let K : ℕ × ℕ × ℕ × ℕ → ℝ := fun y => 5 / ((y.1 : ℝ) * y.2.1) *
    (1 / √(((y.2.2.1 * y.2.1 : ℕ) : ℝ) - y.2.2.2 * y.1) / √((y.2.2.1 * y.2.1 : ℕ) : ℝ))
  let R : Finset (ℕ × ℕ × ℕ × ℕ) := (J ×ˢ J ×ˢ J ×ˢ J).filter fun y => y.2.2.1 ≤ y.1 ∧ y.2.2.2 * y.1 < y.2.2.1 * y.2.1
  have h1 : M N = ∑ x ∈ S, wt x.1 x.2.1 x.2.2.1 x.2.2.2 := by
    simp only [S, M, G, sum_filter, sum_product, I]
  have h2 : ∀ x ∈ S, ∃ y ∈ R, wt x.1 x.2.1 x.2.2.1 x.2.2.2 ≤ K y ∧ x.2.2.1 = x.1 + y.2.2.2 * y.1 ∧ x.2.1 = x.2.2.2 + y.2.2.2 * y.2.2.1 ∧
      x.2.1 + x.2.2.2 = y.1 * y.2.1 ∧ x.2.2.1 + x.1 = y.2.2.1 * y.2.1 := by
    rintro ⟨a, b, c, d⟩ hx
    simp only [S, I, mem_filter, mem_product, mem_Icc] at hx
    obtain ⟨⟨ha, hb, hc, hd⟩, hN⟩ := hx
    obtain ⟨α, β, γ, δ, k1, k2, k3, k4, e1, e2, e3, e4, e5, e6⟩ := params ha.1 hN
    refine ⟨(β, δ, γ, α), ?_, wt_le ha.1 hN e1 e3 e4, e1, e2, e3, e4⟩
    simp only [R, J, mem_filter, mem_product, mem_Icc]
    have b1 : β ≤ β * δ := Nat.le_mul_of_pos_right _ k4
    have b2 : δ ≤ β * δ := Nat.le_mul_of_pos_left _ k2
    have b3 : α ≤ α * β := Nat.le_mul_of_pos_right _ k2
    refine ⟨⟨⟨k2, by omega⟩, ⟨k4, by omega⟩, ⟨k3, by omega⟩, ⟨k1, by omega⟩⟩, e5, e6⟩
  choose! f hf using h2
  have hinj : Set.InjOn f S := by
    rintro x hx x' hx' h
    obtain ⟨_, _, p1, p2, p3, p4⟩ := hf x hx
    obtain ⟨_, _, q1, q2, q3, q4⟩ := hf x' hx'
    rw [← h] at q1 q2 q3 q4
    ext <;> omega
  have hK : ∀ y, 0 ≤ K y := fun y => by simp only [K]; positivity
  rw [h1]
  calc _ ≤ ∑ x ∈ S, K (f x) := sum_le_sum fun x hx => (hf x hx).2.1
    _ = ∑ y ∈ S.image f, K y := (sum_image hinj).symm
    _ ≤ ∑ y ∈ R, K y := sum_le_sum_of_subset_of_nonneg
        (fun y hy => by obtain ⟨x, hx, rfl⟩ := mem_image.1 hy; exact (hf x hx).1) fun y _ _ => hK y
    _ = ∑ β ∈ J, ∑ δ ∈ J, ∑ γ ∈ J, ∑ α ∈ J, if γ ≤ β ∧ α * β < γ * δ then K (β, δ, γ, α) else 0 := by
        simp only [R, sum_filter, sum_product]
    _ ≤ ∑ β ∈ J, ∑ δ ∈ J, 25 * ((1 / (β : ℝ)) * (1 / δ)) := by
        refine sum_le_sum fun β hβ => sum_le_sum fun δ hδ => ?_
        have hβ0 := (mem_Icc.1 hβ).1
        have hβ1 := (mem_Icc.1 hβ).2
        have h := inner_sum β δ (2 * N) hβ0
        have e : ∑ γ ∈ J, ∑ α ∈ J, (if γ ≤ β ∧ α * β < γ * δ then K (β, δ, γ, α) else 0)
            = 5 / ((β : ℝ) * δ) * ∑ γ ∈ Icc 1 β, ∑ α ∈ J.filter (fun α => α * β < γ * δ),
              1 / √(((γ * δ : ℕ) : ℝ) - α * β) / √((γ * δ : ℕ) : ℝ) := by
          have : Icc 1 β = J.filter (· ≤ β) := by ext x; simp only [J, mem_filter, mem_Icc]; omega
          rw [this, sum_filter, mul_sum]
          refine sum_congr rfl fun γ _ => ?_
          split_ifs with hγ
          · rw [sum_filter, mul_sum]
            refine sum_congr rfl fun α _ => ?_
            by_cases h' : α * β < γ * δ
            · rw [if_pos ⟨hγ, h'⟩, if_pos h']
            · rw [if_neg fun x => h' x.2, if_neg h', mul_zero]
          · rw [mul_zero]; exact sum_eq_zero fun α _ => if_neg fun x => hγ x.1
        rw [e]
        calc _ ≤ 5 / ((β : ℝ) * δ) * 5 := mul_le_mul_of_nonneg_left h (by positivity)
          _ = _ := by rw [one_div_mul_one_div]; ring
    _ = 25 * H (2 * N) ^ 2 := by
        simp only [← mul_sum]; rw [sq, H, sum_mul]

/-! ### All solutions -/

lemma wt_ba (a b c d : ℕ) : wt b a c d = wt a b c d := by unfold wt; congr 3; ring
lemma wt_dc (a b c d : ℕ) : wt a b d c = wt a b c d := by unfold wt; congr 3; ring
lemma wt_cd (a b c d : ℕ) : wt c d a b = wt a b c d := by unfold wt; congr 3; ring

/-- sum over `[1, N]⁴` -/
noncomputable def Q (N : ℕ) (F : ℕ → ℕ → ℕ → ℕ → ℝ) : ℝ :=
  ∑ a ∈ Icc 1 N, ∑ b ∈ Icc 1 N, ∑ c ∈ Icc 1 N, ∑ d ∈ Icc 1 N, F a b c d

lemma Q_ba (N : ℕ) (F : ℕ → ℕ → ℕ → ℕ → ℝ) : Q N (fun a b c d => F b a c d) = Q N F := sum_comm
lemma Q_dc (N : ℕ) (F : ℕ → ℕ → ℕ → ℕ → ℝ) : Q N (fun a b c d => F a b d c) = Q N F :=
  sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_comm
lemma Q_cd (N : ℕ) (F : ℕ → ℕ → ℕ → ℕ → ℝ) : Q N (fun a b c d => F c d a b) = Q N F := by
  unfold Q
  have h : ∀ F : ℕ → ℕ → ℕ → ℕ → ℝ, ∑ a ∈ Icc 1 N, ∑ b ∈ Icc 1 N, ∑ c ∈ Icc 1 N, ∑ d ∈ Icc 1 N, F a b c d
      = ∑ x ∈ Icc 1 N ×ˢ Icc 1 N, ∑ y ∈ Icc 1 N ×ˢ Icc 1 N, F x.1 x.2 y.1 y.2 := fun F => by simp only [sum_product]
  rw [h, h, sum_comm]
lemma Q_add (N : ℕ) (F F' : ℕ → ℕ → ℕ → ℕ → ℝ) : Q N (fun a b c d => F a b c d + F' a b c d) = Q N F + Q N F' := by
  simp only [Q, sum_add_distrib]
lemma Q_mono (N : ℕ) {F F' : ℕ → ℕ → ℕ → ℕ → ℝ} (h : ∀ a b c d, 1 ≤ a → 1 ≤ b → F a b c d ≤ F' a b c d) : Q N F ≤ Q N F' :=
  sum_le_sum fun _ ha => sum_le_sum fun _ hb => sum_le_sum fun _ _ => sum_le_sum fun _ _ => h _ _ _ _ (mem_Icc.1 ha).1 (mem_Icc.1 hb).1

noncomputable def diag (a b c d : ℕ) : ℝ := if c = a ∧ d = b then wt a b c d else 0

lemma Q_diag (N : ℕ) : Q N diag = H N ^ 2 := by
  unfold Q H
  rw [sq, sum_mul_sum]
  refine sum_congr rfl fun a ha => sum_congr rfl fun b hb => ?_
  rw [sum_eq_single a, sum_eq_single b]
  · rw [diag, if_pos ⟨rfl, rfl⟩, wt, show a * b * a * b = (a * b) ^ 2 by ring]
    push_cast; rw [Real.sqrt_sq (by positivity), one_div_mul_one_div]
  · intro d _ h; rw [diag, if_neg fun x => h x.2]
  · intro h; exact absurd hb h
  · intro c _ h; exact sum_eq_zero fun d _ => by rw [diag, if_neg fun x => h x.1]
  · intro h; exact absurd ha h

lemma T_eq (N : ℕ) : T N = Q N fun a b c d => if a ^ 2 + b ^ 2 = c ^ 2 + d ^ 2 then wt a b c d else 0 := rfl

lemma T_lower (N : ℕ) : H N ^ 2 ≤ T N := by
  rw [← Q_diag, T_eq]
  refine Q_mono N fun a b c d _ _ => ?_
  unfold diag
  split_ifs with h h'
  · exact le_rfl
  · obtain ⟨rfl, rfl⟩ := h; exact absurd rfl h'
  · exact wt_nonneg _ _ _ _
  · exact le_rfl

lemma T_upper (N : ℕ) : T N ≤ 2 * H N ^ 2 + 200 * H (2 * N) ^ 2 := by
  have hM : Q N G = M N := rfl
  have key : T N ≤ Q N (fun a b c d => (diag a b c d + diag b a c d) + ((((G a b c d + G b a c d) + (G a b d c + G b a d c))
      + ((G c d a b + G d c a b) + (G c d b a + G d c b a))))) := by
    rw [T_eq]
    refine Q_mono N fun a b c d _ _ => ?_
    have n1 := G_nonneg a b c d; have n2 := G_nonneg b a c d; have n3 := G_nonneg a b d c; have n4 := G_nonneg b a d c
    have n5 := G_nonneg c d a b; have n6 := G_nonneg d c a b; have n7 := G_nonneg c d b a; have n8 := G_nonneg d c b a
    have m1 : 0 ≤ diag a b c d := by unfold diag; split_ifs; exacts [wt_nonneg _ _ _ _, le_rfl]
    have m2 : 0 ≤ diag b a c d := by unfold diag; split_ifs; exacts [wt_nonneg _ _ _ _, le_rfl]
    split_ifs with h
    swap
    · positivity
    have cmp : ∀ x y x' y' : ℕ, x ^ 2 + y ^ 2 = x' ^ 2 + y' ^ 2 → x ≤ y → x' ≤ y' →
        (x = x' ∧ y = y') ∨ Nrm x y x' y' ∨ Nrm x' y' x y := by
      intro x y x' y' h hxy hxy'
      rcases lt_trichotomy y y' with hy | hy | hy
      · refine .inr (.inr ⟨h.symm, ?_, hxy, hy⟩); by_contra hc; nlinarith
      · refine .inl ⟨?_, hy⟩; subst hy; exact Nat.pow_left_injective (n := 2) (by norm_num) (by simpa using h)
      · refine .inr (.inl ⟨h, ?_, hxy', hy⟩); by_contra hc; nlinarith
    rcases le_total a b with hab | hab <;> rcases le_total c d with hcd | hcd
    · rcases cmp a b c d h hab hcd with ⟨p, q⟩ | p | p
      · have : diag a b c d = wt a b c d := if_pos ⟨p.symm, q.symm⟩
        linarith
      · have : G a b c d = wt a b c d := if_pos p
        linarith
      · have : G c d a b = wt a b c d := (if_pos p).trans (wt_cd a b c d)
        linarith
    · rcases cmp a b d c (by omega) hab hcd with ⟨p, q⟩ | p | p
      · have : diag b a c d = wt a b c d := (if_pos ⟨q.symm, p.symm⟩).trans (wt_ba a b c d)
        linarith
      · have : G a b d c = wt a b c d := (if_pos p).trans (wt_dc a b c d)
        linarith
      · have : G d c a b = wt a b c d := (if_pos p).trans ((wt_cd a b d c).trans (wt_dc a b c d))
        linarith
    · rcases cmp b a c d (by omega) hab hcd with ⟨p, q⟩ | p | p
      · have : diag b a c d = wt a b c d := (if_pos ⟨p.symm, q.symm⟩).trans (wt_ba a b c d)
        linarith
      · have : G b a c d = wt a b c d := (if_pos p).trans (wt_ba a b c d)
        linarith
      · have : G c d b a = wt a b c d := (if_pos p).trans ((wt_cd b a c d).trans (wt_ba a b c d))
        linarith
    · rcases cmp b a d c (by omega) hab hcd with ⟨p, q⟩ | p | p
      · have : diag a b c d = wt a b c d := if_pos ⟨q.symm, p.symm⟩
        linarith
      · have : G b a d c = wt a b c d := (if_pos p).trans ((wt_ba a b d c).trans (wt_dc a b c d))
        linarith
      · have : G d c b a = wt a b c d := (if_pos p).trans ((wt_cd b a d c).trans ((wt_ba a b d c).trans (wt_dc a b c d)))
        linarith
  refine key.trans ?_
  have e2 := Q_ba N G
  have e3 := Q_dc N G
  have e4 : Q N (fun a b c d => G b a d c) = Q N G := (Q_ba N fun a b c d => G a b d c).trans e3
  have e5 := Q_cd N G
  have e6 : Q N (fun a b c d => G d c a b) = Q N G := (Q_dc N fun a b c d => G c d a b).trans e5
  have e7 : Q N (fun a b c d => G c d b a) = Q N G := (Q_ba N fun a b c d => G c d a b).trans e5
  have e8 : Q N (fun a b c d => G d c b a) = Q N G := (Q_ba N fun a b c d => G d c a b).trans e6
  have d2 := Q_ba N diag
  rw [Q_add N (fun a b c d => diag a b c d + diag b a c d), Q_add N (fun a b c d => diag a b c d),
    Q_add N (fun a b c d => (G a b c d + G b a c d) + (G a b d c + G b a d c)),
    Q_add N (fun a b c d => G a b c d + G b a c d), Q_add N (fun a b c d => G c d a b + G d c a b),
    Q_add N (fun a b c d => G a b c d), Q_add N (fun a b c d => G a b d c), Q_add N (fun a b c d => G c d a b),
    Q_add N (fun a b c d => G c d b a), d2, e2, e3, e4, e5, e6, e7, e8]
  change Q N diag + Q N diag + (Q N G + Q N G + (Q N G + Q N G) + (Q N G + Q N G + (Q N G + Q N G))) ≤ _
  rw [Q_diag, hM]
  linarith [M_le N]

/-! ### Parseval -/

open Complex in
/-- `f_N(x) = Σ_{n ≤ N} n^{-1/2} e^{2πi n² x}` -/
noncomputable def f (N : ℕ) (x : ℝ) : ℂ := ∑ n ∈ Icc 1 N, ((1 / √(n : ℝ) : ℝ) : ℂ) * Complex.exp (2 * Real.pi * I * (n : ℂ) ^ 2 * x)

open Complex in
lemma char_integral (m : ℤ) : ∫ x in (0 : ℝ)..1, Complex.exp (2 * Real.pi * I * m * x) = if m = 0 then 1 else 0 := by
  split_ifs with h
  · subst h; simp
  · have hc : (2 * Real.pi * I * m : ℂ) ≠ 0 := by
      have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      have hm : (m : ℂ) ≠ 0 := by exact_mod_cast h
      simp [this, hm]
    rw [integral_exp_mul_complex hc]
    have : Complex.exp (2 * Real.pi * I * m * (1 : ℝ)) = 1 := by
      rw [Complex.exp_eq_one_iff]; exact ⟨m, by push_cast; ring⟩
    rw [this]; simp

open Complex in
theorem parseval (N : ℕ) : ∫ x in (0 : ℝ)..1, ‖f N x‖ ^ 4 = T N := by
  have h1 : ∀ x : ℝ, ((‖f N x‖ ^ 4 : ℝ) : ℂ) = ∑ a ∈ Icc 1 N, ∑ b ∈ Icc 1 N, ∑ c ∈ Icc 1 N, ∑ d ∈ Icc 1 N,
      (wt a b c d : ℂ) * Complex.exp (2 * Real.pi * I * (((a : ℤ) ^ 2 + (b : ℤ) ^ 2 - (c : ℤ) ^ 2 - (d : ℤ) ^ 2 : ℤ) : ℂ) * x) := by
    intro x
    have h2 : ((‖f N x‖ ^ 4 : ℝ) : ℂ) = f N x * f N x * ((starRingEnd ℂ) (f N x) * (starRingEnd ℂ) (f N x)) := by
      have := Complex.mul_conj' (f N x)
      push_cast
      calc _ = ((‖f N x‖ : ℂ) ^ 2) ^ 2 := by ring
        _ = _ := by rw [← this]; ring
    have h3 : (starRingEnd ℂ) (f N x) = ∑ n ∈ Icc 1 N, ((1 / √(n : ℝ) : ℝ) : ℂ) * Complex.exp (-(2 * Real.pi * I * (n : ℂ) ^ 2 * x)) := by
      rw [f, map_sum]
      refine sum_congr rfl fun n _ => ?_
      rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
      congr 2; simp [map_ofNat]
    rw [h2, h3, f, sum_mul_sum, sum_mul_sum, sum_mul]
    refine sum_congr rfl fun a _ => ?_
    rw [sum_mul]
    refine sum_congr rfl fun b _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun c _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun d _ => ?_
    have h4 : (wt a b c d : ℂ) = ((1 / √(a : ℝ) : ℝ) : ℂ) * ((1 / √(b : ℝ) : ℝ) : ℂ) * (((1 / √(c : ℝ) : ℝ) : ℂ) * ((1 / √(d : ℝ) : ℝ) : ℂ)) := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
      congr 1; unfold wt; push_cast
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
      simp only [one_div, mul_inv]; ring
    have h5 : Complex.exp (2 * Real.pi * I * (((a : ℤ) ^ 2 + (b : ℤ) ^ 2 - (c : ℤ) ^ 2 - (d : ℤ) ^ 2 : ℤ) : ℂ) * x)
        = Complex.exp (2 * Real.pi * I * (a : ℂ) ^ 2 * x) * Complex.exp (2 * Real.pi * I * (b : ℂ) ^ 2 * x)
          * (Complex.exp (-(2 * Real.pi * I * (c : ℂ) ^ 2 * x)) * Complex.exp (-(2 * Real.pi * I * (d : ℂ) ^ 2 * x))) := by
      rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
    rw [h4, h5]; ring
  have hi : ∀ a b c d : ℕ, IntervalIntegrable (fun x : ℝ => (wt a b c d : ℂ) * Complex.exp (2 * Real.pi * I *
      (((a : ℤ) ^ 2 + (b : ℤ) ^ 2 - (c : ℤ) ^ 2 - (d : ℤ) ^ 2 : ℤ) : ℂ) * x)) MeasureTheory.volume 0 1 :=
    fun a b c d => Continuous.intervalIntegrable (by fun_prop) _ _
  have h6 : ((∫ x in (0 : ℝ)..1, ‖f N x‖ ^ 4 : ℝ) : ℂ) = (T N : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]
    let F : ℕ × ℕ × ℕ × ℕ → ℝ → ℂ := fun y x => (wt y.1 y.2.1 y.2.2.1 y.2.2.2 : ℂ) * Complex.exp (2 * Real.pi * I *
      (((y.1 : ℤ) ^ 2 + (y.2.1 : ℤ) ^ 2 - (y.2.2.1 : ℤ) ^ 2 - (y.2.2.2 : ℤ) ^ 2 : ℤ) : ℂ) * x)
    have h8 : ∀ x : ℝ, ((‖f N x‖ ^ 4 : ℝ) : ℂ) = ∑ y ∈ Icc 1 N ×ˢ Icc 1 N ×ˢ Icc 1 N ×ˢ Icc 1 N, F y x := fun x => by
      rw [h1 x]; simp only [sum_product, F]
    rw [intervalIntegral.integral_congr fun x _ => h8 x, intervalIntegral.integral_finsetSum fun y _ => hi y.1 y.2.1 y.2.2.1 y.2.2.2]
    unfold T
    push_cast
    simp only [sum_product, F]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun c _ => sum_congr rfl fun d _ => ?_
    have h7 := char_integral ((a : ℤ) ^ 2 + (b : ℤ) ^ 2 - (c : ℤ) ^ 2 - (d : ℤ) ^ 2)
    rw [intervalIntegral.integral_const_mul, h7]
    have : ((a : ℤ) ^ 2 + (b : ℤ) ^ 2 - (c : ℤ) ^ 2 - (d : ℤ) ^ 2 = 0) ↔ a ^ 2 + b ^ 2 = c ^ 2 + d ^ 2 := by
      constructor
      · intro h; have : (a : ℤ) ^ 2 + (b : ℤ) ^ 2 = (c : ℤ) ^ 2 + (d : ℤ) ^ 2 := by linarith
        exact_mod_cast this
      · intro h; have : (a : ℤ) ^ 2 + (b : ℤ) ^ 2 = (c : ℤ) ^ 2 + (d : ℤ) ^ 2 := by exact_mod_cast h
        linarith
    simp only [this]
    split_ifs <;> simp
  exact_mod_cast h6

/-! ### The theorem -/

lemma H_eq (N : ℕ) : H N = (harmonic N : ℝ) := by
  rw [harmonic_eq_sum_Icc, H]; push_cast; simp

/-- the `L⁴(0, 1)` norm of `f_N` -/
noncomputable def norm4 (N : ℕ) : ℝ := (∫ x in (0 : ℝ)..1, ‖f N x‖ ^ 4) ^ (1 / 4 : ℝ)

lemma T_bounds {N : ℕ} (hN : 2 ≤ N) : Real.log N ^ 2 ≤ T N ∧ T N ≤ 4096 * Real.log N ^ 2 := by
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have h2 := Real.log_two_gt_d9
  have h2' := Real.log_two_lt_d9
  have hl : Real.log 2 ≤ Real.log N := Real.log_le_log (by norm_num) hN'
  constructor
  · refine le_trans ?_ (T_lower N)
    rw [H_eq]
    refine pow_le_pow_left₀ (by linarith) ?_ 2
    refine le_trans ?_ (log_add_one_le_harmonic N)
    exact Real.log_le_log (by linarith) (by push_cast; linarith)
  · refine (T_upper N).trans ?_
    have a1 : H N ≤ 1 + Real.log N := by rw [H_eq]; exact harmonic_le_one_add_log N
    have a2 : H (2 * N) ≤ 1 + (Real.log 2 + Real.log N) := by
      rw [H_eq, ← Real.log_mul (by norm_num) (by linarith)]
      have := harmonic_le_one_add_log (2 * N); push_cast at this ⊢; exact this
    have b1 : H N ≤ 4 * Real.log N := by linarith
    have b2 : H (2 * N) ≤ 4 * Real.log N := by linarith
    have c1 := pow_le_pow_left₀ (H_nonneg N) b1 2
    have c2 := pow_le_pow_left₀ (H_nonneg (2 * N)) b2 2
    nlinarith [sq_nonneg (Real.log N)]

/-- **Theorem.** `‖f_N‖₄` is of exact order `(log N)^{1/2}`. -/
theorem order {N : ℕ} (hN : 2 ≤ N) :
    Real.log N ^ (1 / 2 : ℝ) ≤ norm4 N ∧ norm4 N ≤ 8 * Real.log N ^ (1 / 2 : ℝ) := by
  have hl : 0 ≤ Real.log N := Real.log_natCast_nonneg N
  obtain ⟨h1, h2⟩ := T_bounds hN
  have e : (Real.log N ^ 2) ^ (1 / 4 : ℝ) = Real.log N ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hl]; norm_num
  unfold norm4
  rw [parseval, ← e]
  refine ⟨Real.rpow_le_rpow (by positivity) h1 (by norm_num), ?_⟩
  refine (Real.rpow_le_rpow ((sq_nonneg _).trans h1) h2 (by norm_num)).trans (le_of_eq ?_)
  rw [Real.mul_rpow (by norm_num) (by positivity)]
  congr 1
  rw [show (4096 : ℝ) = 8 ^ (4 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num

/-- **Conjecture 4.5 of Eceizabarrena and Vilaça da Rocha is false**: there is no lower bound of
order `(log N)^{3/4}`. -/
theorem conjecture_false : ¬ ∃ k : ℝ, 0 < k ∧ ∀ N : ℕ, 2 ≤ N → k * Real.log N ^ (3 / 4 : ℝ) ≤ norm4 N := by
  rintro ⟨k, hk, h⟩
  have ht : Filter.Tendsto (fun N : ℕ => Real.log N ^ (1 / 4 : ℝ)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  obtain ⟨N, hN, hN2⟩ := ((ht.eventually_gt_atTop (8 / k)).and (Filter.eventually_ge_atTop 2)).exists
  have hl : 0 < Real.log N := Real.log_pos (by exact_mod_cast hN2)
  have h1 := (h N hN2).trans (order hN2).2
  rw [show (3 / 4 : ℝ) = 1 / 4 + 1 / 2 by norm_num, Real.rpow_add hl, ← mul_assoc] at h1
  have h2 := le_of_mul_le_mul_right h1 (Real.rpow_pos_of_pos hl _)
  rw [div_lt_iff₀ hk] at hN
  linarith

end RiemannL4
#print axioms RiemannL4.order
#print axioms RiemannL4.conjecture_false
