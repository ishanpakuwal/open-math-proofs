import MQ.Full
import MQ.Upper
open Finset SimpleGraph

namespace MQ

/-- the rule for the difference set, digit form `D = j*(s-1) + i` -/
def Pr (s n j i : ℕ) : Prop :=
  i ≠ 0 ∧ (if s % 2 = 0 then i % 2 = 1 else if 2 * j < n then i % 2 = 1 else i % 2 = 0)

instance (s n j i : ℕ) : Decidable (Pr s n j i) := by unfold Pr; infer_instance

/-- the concrete difference set -/
def Sc (s n : ℕ) : Finset ℕ :=
  ((range n ×ˢ range (s-1)).filter (fun q => Pr s n q.1 q.2)).image (fun q => q.1 * (s-1) + q.2)

lemma divmod {m j i : ℕ} (hi : i < m) : (j * m + i) / m = j ∧ (j * m + i) % m = i := by
  have hm : 0 < m := by omega
  constructor
  · rw [mul_comm, Nat.mul_add_div hm, Nat.div_eq_of_lt hi, add_zero]
  · rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hi]

lemma mem_Sc {s n D : ℕ} (hs : 2 ≤ s) :
    D ∈ Sc s n ↔ D < (s-1) * n ∧ Pr s n (D / (s-1)) (D % (s-1)) := by
  unfold Sc
  simp only [mem_image, mem_filter, mem_product, mem_range, Prod.exists]
  constructor
  · rintro ⟨j, i, ⟨⟨hj, hi⟩, hP⟩, rfl⟩
    obtain ⟨h1, h2⟩ := divmod (j := j) hi
    rw [h1, h2]
    refine ⟨?_, hP⟩
    have := Nat.mul_le_mul_right (s-1) (show j + 1 ≤ n by omega)
    rw [add_mul, one_mul] at this
    rw [mul_comm (s-1)]; omega
  · rintro ⟨hD, hP⟩
    refine ⟨D / (s-1), D % (s-1), ⟨⟨?_, Nat.mod_lt _ (by omega)⟩, hP⟩, ?_⟩
    · rw [Nat.div_lt_iff_lt_mul (by omega)]; rw [mul_comm] at hD; exact hD
    · rw [mul_comm]; exact Nat.div_add_mod D (s-1)

lemma cnt_odd (m : ℕ) : #((range m).filter (fun i => i ≠ 0 ∧ i % 2 = 1)) = m / 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [range_add_one, filter_insert]
    split_ifs with h
    · rw [card_insert_of_notMem (by simp), ih]; omega
    · rw [ih]; omega

lemma cnt_even (m : ℕ) : #((range m).filter (fun i => i ≠ 0 ∧ i % 2 = 0)) = (m - 1) / 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [range_add_one, filter_insert]
    split_ifs with h
    · rw [card_insert_of_notMem (by simp), ih]; omega
    · rw [ih]; omega

lemma cnt_row (s n j : ℕ) : #((range (s-1)).filter (fun i => Pr s n j i)) =
    if s % 2 = 0 then (s-1)/2 else if 2 * j < n then (s-1)/2 else (s-2)/2 := by
  unfold Pr
  split_ifs with h1 h2
  · exact cnt_odd _
  · exact cnt_odd _
  · rw [cnt_even]; omega

lemma card_Sc (s n : ℕ) (hs : 2 ≤ s) :
    #(Sc s n) = ∑ j ∈ range n, (if s % 2 = 0 then (s-1)/2 else if 2 * j < n then (s-1)/2 else (s-2)/2) := by
  unfold Sc
  rw [card_image_of_injOn]
  · rw [card_filter, sum_product]
    apply sum_congr rfl
    intro j _
    rw [← cnt_row s n j, card_filter]
  · rintro ⟨j, i⟩ hq ⟨j', i'⟩ hq' heq
    simp only [coe_filter, mem_product, mem_range, Set.mem_setOf_eq] at hq hq' heq
    obtain ⟨a1, a2⟩ := divmod (j := j) hq.1.2
    obtain ⟨b1, b2⟩ := divmod (j := j') hq'.1.2
    rw [heq] at a1 a2
    simp only [Prod.mk.injEq]; constructor <;> omega

section Props
variable {s n : ℕ} (hs : 2 ≤ s)

include hs in
lemma Sc_zero : 0 ∉ Sc s n := by
  rw [mem_Sc hs]; simp [Pr]

include hs in
lemma Sc_noncons : ∀ v ∈ Sc s n, v + 1 ∉ Sc s n := by
  intro v hv hv1
  rw [mem_Sc hs] at hv hv1
  have hdm := Nat.div_add_mod v (s-1)
  have hml := Nat.mod_lt v (show 0 < s-1 by omega)
  by_cases hlt : v % (s-1) + 1 < s - 1
  · have hv' : v + 1 = (v / (s-1)) * (s-1) + (v % (s-1) + 1) := by rw [mul_comm]; omega
    obtain ⟨e1, e2⟩ := divmod (j := v / (s-1)) hlt
    rw [hv', e1, e2] at hv1
    obtain ⟨_, hP⟩ := hv
    obtain ⟨_, hP1⟩ := hv1
    unfold Pr at hP hP1
    split_ifs at hP hP1 <;> omega
  · have hv' : v + 1 = (v / (s-1) + 1) * (s-1) + 0 := by rw [add_mul, one_mul, mul_comm]; omega
    obtain ⟨_, e2⟩ := divmod (m := s-1) (j := v / (s-1) + 1) (show 0 < s - 1 by omega)
    rw [hv', e2] at hv1
    exact hv1.2.1 rfl

include hs in
lemma Sc_sub : ∀ v ∈ Sc s n, v < (s-1) * n := fun v hv => ((mem_Sc hs).mp hv).1

include hs in
lemma Sc_ndvd : ∀ v ∈ Sc s n, ¬ (s-1) ∣ v := by
  intro v hv hdv
  rw [mem_Sc hs] at hv
  exact hv.2.1 (Nat.eq_zero_of_dvd_of_lt (Nat.dvd_mod_iff dvd_rfl |>.mpr hdv) (Nat.mod_lt _ (by omega))
    |> fun h => by simpa using Nat.mod_eq_zero_of_dvd hdv)

include hs in
lemma Sc_refl (hpar : s % 2 = 1 → n % 2 = 0) :
    ∀ D, 0 < D → D < (s-1) * n → ¬ (s-1) ∣ D → D ∈ Sc s n ∨ (s-1) * n - D ∈ Sc s n := by
  intro D hD0 hDd hnd
  have hi0 : D % (s-1) ≠ 0 := fun h => hnd (Nat.dvd_of_mod_eq_zero h)
  have hml := Nat.mod_lt D (show 0 < s-1 by omega)
  have hj : D / (s-1) < n := by
    rw [Nat.div_lt_iff_lt_mul (by omega)]; rw [mul_comm] at hDd; exact hDd
  set j := D / (s-1) with hjdef
  set i := D % (s-1) with hidef
  have hdm : j * (s-1) + i = D := by rw [mul_comm]; exact Nat.div_add_mod D (s-1)
  have hrefl : (s-1) * n - D = (n - 1 - j) * (s-1) + (s - 1 - i) := by
    rw [← hdm]
    have : (s-1) * n = (n - 1 - j) * (s-1) + (j * (s-1) + (s-1)) := by
      rw [← add_assoc, show (n - 1 - j) * (s-1) + j * (s-1) + (s-1) = ((n-1-j) + j + 1) * (s-1) by ring,
        show n - 1 - j + j + 1 = n by omega, mul_comm]
    rw [this]; omega
  obtain ⟨e1, e2⟩ := divmod (m := s-1) (j := n - 1 - j) (show s - 1 - i < s - 1 by omega)
  rw [mem_Sc hs, mem_Sc hs, hrefl, e1, e2]
  simp only [← hjdef, ← hidef]
  have hlt2 : (n - 1 - j) * (s-1) + (s - 1 - i) < (s-1) * n := by rw [← hrefl]; omega
  unfold Pr
  by_cases hs2 : s % 2 = 0
  · simp only [hs2, if_true]
    have : i % 2 = 1 ∨ (s - 1 - i) % 2 = 1 := by omega
    rcases this with h | h
    · left; exact ⟨hDd, hi0, h⟩
    · right; exact ⟨hlt2, by omega, h⟩
  · have hn2 := hpar (by omega)
    simp only [hs2, if_false]
    by_cases hjn : 2 * j < n
    · have hj' : ¬ 2 * (n - 1 - j) < n := by omega
      simp only [hjn, hj', if_true, if_false]
      by_cases hi2 : i % 2 = 1
      · left; exact ⟨hDd, hi0, hi2⟩
      · right; exact ⟨hlt2, by omega, by omega⟩
    · have hj' : 2 * (n - 1 - j) < n := by omega
      simp only [hjn, hj', if_true, if_false]
      by_cases hi2 : i % 2 = 0
      · left; exact ⟨hDd, hi0, hi2⟩
      · right; exact ⟨hlt2, by omega, by omega⟩

end Props

lemma card_Sc_eq {s n k : ℕ} (hs : 2 ≤ s) (hk : 2 * k = s * n) :
    #(Sc s n) + k = (s-1) * n := by
  rw [card_Sc s n hs]
  by_cases hs2 : s % 2 = 0
  · simp only [hs2, if_true, sum_const, card_range, smul_eq_mul]
    obtain ⟨b, rfl⟩ : ∃ b, s = 2 * b + 2 := ⟨(s - 2) / 2, by omega⟩
    rw [show (2 * b + 2 - 1) / 2 = b by omega, show 2 * b + 2 - 1 = 2 * b + 1 by omega]
    have : k = b * n + n := by nlinarith
    rw [this]; ring
  · have hn2 : n % 2 = 0 := by
      have h := Nat.mul_mod s n 2
      rw [show s % 2 = 1 by omega, ← hk] at h
      simp at h; omega
    obtain ⟨h, rfl⟩ : ∃ h, n = h + h := ⟨n / 2, by omega⟩
    obtain ⟨b, rfl⟩ : ∃ b, s = 2 * b + 3 := ⟨(s - 3) / 2, by omega⟩
    simp only [hs2, if_false]
    rw [sum_range_add]
    rw [sum_congr rfl (g := fun _ => b + 1) (fun x hx => by
          rw [mem_range] at hx; rw [if_pos (by omega)]; omega)]
    simp only [sum_const, card_range, smul_eq_mul]
    rw [sum_congr rfl (g := fun _ => b) (fun x hx => by
          rw [if_neg (by omega)]; omega)]
    simp only [sum_const, card_range, smul_eq_mul]
    rw [show 2 * b + 3 - 1 = 2 * b + 2 by omega]
    have : k = (2 * b + 3) * h := by nlinarith
    rw [this]; ring

/-- **Mammoliti's Conjecture 7.1, even case.** -/
theorem mammoliti_even (s n : ℕ) (hs : 2 ≤ s) (hn : 1 ≤ n) (heven : Even (s * n)) (h4 : 4 ≤ s * n) :
    ms (completeEquipartiteGraph s n) = s * n / 2 - 1 ∧
    cms (completeEquipartiteGraph s n) = s * n / 2 - 1 := by
  set k := s * n / 2 with hkdef
  have hk : 2 * k = s * n := by obtain ⟨r, hr⟩ := heven; rw [hkdef, hr]; omega
  set d := (s-1) * n with hddef
  have hd2 : 2 ≤ d := by
    rcases Nat.lt_or_ge n 2 with h | h
    · have : n = 1 := by omega
      subst this; simp at h4; omega
    · have : 1 * n ≤ (s-1) * n := Nat.mul_le_mul_right n (by omega)
      omega
  haveI : NeZero d := ⟨by omega⟩
  have hsn : (s-1) * n + n = s * n := by
    obtain ⟨c, rfl⟩ : ∃ c, s = c + 1 := ⟨s - 1, by omega⟩
    simp only [Nat.add_sub_cancel]; ring
  have hcard := card_Sc_eq hs hk
  have hG : Good (d := d) (n := n) (Sc s n) k :=
    { h0 := Sc_zero hs
      hc := Sc_noncons hs
      hsub := Sc_sub hs
      hcard := hcard
      hnk := by omega
      hk2 := by omega }
  have hpar : s % 2 = 1 → n % 2 = 0 := by
    intro h1
    have h := Nat.mul_mod s n 2
    rw [h1, ← hk] at h
    simp at h; omega
  have hord := theList_order hs hn rfl hG (Sc_ndvd hs) (Sc_refl hs hpar) hk
  have hcyc := theList_cyc hs hn rfl hG
  have hlen : (theList hs hn rfl (Sc s n) k).length = d * k := theList_length hs hn rfl _ _
  -- upper bound for any valid order
  have hub : ∀ (m : ℕ) (L : List (Sym2 (Fin s × Fin n))),
      IsOrder (completeEquipartiteGraph s n) L → LinValid m L → m ≤ k - 1 := by
    intro m L hL hV
    by_contra hm
    have hLlen : L.length = d * k := by
      rw [← List.toFinset_card_of_nodup hL.1, hL.2, card_edges hs rfl hk]
    have hkl : k < L.length := by
      rw [hLlen]
      have : 2 * k ≤ d * k := Nat.mul_le_mul_right k hd2
      omega
    exact upper (completeEquipartiteGraph s n) k (by simp [Fintype.card_prod, hk]) L hL hkl
      (lin_mono hV (by omega))
  constructor
  · apply IsGreatest.csSup_eq
    refine ⟨⟨_, hord, cyc_to_lin hcyc⟩, ?_⟩
    rintro m ⟨L, hL, hV⟩
    exact hub m L hL hV
  · apply IsGreatest.csSup_eq
    refine ⟨⟨_, hord, hcyc⟩, ?_⟩
    rintro m ⟨L, hL, hV⟩
    exact hub m L hL (cyc_to_lin hV)

end MQ
