import TM.Gap
import TM.LemmaC

/-! Patterns, µ-forbidden patterns, and Archer–Lalonde Conjecture 1. -/

namespace TM

open MeasureTheory

/-- `x, f x, …, f^{m-1} x` are in the relative order given by `π` -/
def PatOK (f : ℝ → ℝ) (x : ℝ) (m : ℕ) (π : ℕ → ℕ) : Prop :=
  ∀ i j, i < m → j < m → (f^[i] x < f^[j] x ↔ π i < π j)

/-- `π` is a pattern of length `m`: injective on `[0, m)` -/
def IsPat (m : ℕ) (π : ℕ → ℕ) : Prop := ∀ i j, i < m → j < m → π i = π j → i = j

/-- `f` realises `π` at some point of `[0,1]` -/
def Allowed (f : ℝ → ℝ) (m : ℕ) (π : ℕ → ℕ) : Prop := ∃ x, 0 ≤ x ∧ x ≤ 1 ∧ PatOK f x m π

/-- `π` is realised by `T = T_1` but not by `T_µ` -/
def MuForbidden (mu : ℝ) (m : ℕ) (π : ℕ → ℕ) : Prop :=
  IsPat m π ∧ Allowed T m π ∧ ¬ Allowed (Tmu mu) m π

/-- `σ_m = (m-1) m 1 2 ⋯ (m-2)` -/
def sigma (m : ℕ) (i : ℕ) : ℕ := if i = 0 then m - 1 else if i = 1 then m else i - 1

lemma sigma_isPat (m : ℕ) (hm : 3 ≤ m) : IsPat m (sigma m) := by
  intro i j hi hj h
  unfold sigma at h
  split_ifs at h <;> first | omega | simp_all

lemma ok_of_strict {f : ℝ → ℝ} {x : ℝ} {m : ℕ} {π : ℕ → ℕ} (hp : IsPat m π)
    (h : ∀ i j, i < m → j < m → π i < π j → f^[i] x < f^[j] x) : PatOK f x m π := by
  intro i j hi hj
  constructor
  · intro hlt
    rcases lt_trichotomy (π i) (π j) with c | c | c
    · exact c
    · have := hp i j hi hj c; subst this; exact absurd hlt (lt_irrefl _)
    · have := h j i hj hi c; linarith
  · exact h i j hi hj

lemma strict_of_ok {f : ℝ → ℝ} {x : ℝ} {m : ℕ} {π : ℕ → ℕ} (h : PatOK f x m π) :
    ∀ i j, i < m → j < m → π i < π j → f^[i] x < f^[j] x := fun i j hi hj => (h i j hi hj).2

/-- realisation is an open condition -/
lemma ok_open {f : ℝ → ℝ} (hf : Continuous f) {x : ℝ} {m : ℕ} {π : ℕ → ℕ} (h : PatOK f x m π) :
    ∃ δ > 0, ∀ x', |x' - x| < δ →
      ∀ i j, i < m → j < m → π i < π j → f^[i] x' < f^[j] x' := by
  have hev : ∀ p ∈ (Finset.range m ×ˢ Finset.range m), ∀ᶠ x' in nhds x,
      (π p.1 < π p.2 → f^[p.1] x' < f^[p.2] x') := by
    intro p hp
    simp only [Finset.mem_product, Finset.mem_range] at hp
    by_cases hpp : π p.1 < π p.2
    · have hl := (h p.1 p.2 hp.1 hp.2).2 hpp
      have := (hf.iterate p.1).continuousAt.eventually_lt (hf.iterate p.2).continuousAt hl
      filter_upwards [this] with x' hx' _ using hx'
    · exact Filter.Eventually.of_forall (fun _ c => absurd c hpp)
  have := (Filter.eventually_all_finset _).mpr hev
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp this
  refine ⟨δ, hδ, fun x' hx' i j hi hj hij => ?_⟩
  exact hball (by rwa [Real.dist_eq]) (i, j) (by simp [hi, hj]) hij

section
variable {mu : ℝ}

lemma Tmu_fiber (hmu : 0 < mu) (v : ℝ) : (Tmu mu ⁻¹' {v}).Finite := by
  apply Set.Finite.subset (Set.toFinite ({v / (2 * mu), 1 - v / (2 * mu)} : Set ℝ))
  intro x hx
  simp only [Set.mem_preimage, Set.mem_singleton_iff] at hx
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  rcases le_total x (1 / 2) with h | h
  · left; rw [Tmu_left h] at hx; rw [← hx]; field_simp
  · right; rw [Tmu_right h] at hx; rw [← hx]; field_simp; ring

lemma Tmu_pre_finite (hmu : 0 < mu) (v : ℝ) (j : ℕ) : ((Tmu mu)^[j] ⁻¹' {v}).Finite := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ, Set.preimage_comp]
    exact ih.preimage' (fun b _ => Tmu_fiber hmu b)

lemma exists_avoid (hmu : 0 < mu) (v : ℝ) {a b : ℝ} (hab : a < b) :
    ∃ x, a < x ∧ x < b ∧ ∀ j, (Tmu mu)^[j] x ≠ v := by
  set Bad := ⋃ j, (Tmu mu)^[j] ⁻¹' {v}
  have hc : Bad.Countable := Set.countable_iUnion (fun j => (Tmu_pre_finite hmu v j).countable)
  have h0 : volume Bad = 0 := hc.measure_zero volume
  by_contra hno
  push Not at hno
  have hsub : Set.Ioo a b ⊆ Bad := by
    intro x hx
    obtain ⟨j, hj⟩ := hno x hx.1 hx.2
    exact Set.mem_iUnion.mpr ⟨j, hj⟩
  have := measure_mono (μ := volume) hsub
  rw [h0, Real.volume_Ioo] at this
  have : ENNReal.ofReal (b - a) = 0 := le_antisymm this bot_le
  rw [ENNReal.ofReal_eq_zero] at this
  linarith

lemma orbit_pos (hmu0 : 0 < mu) (hmu1 : mu < 1) {x : ℝ} (h0 : 0 < x) (h1 : x < 1) (k : ℕ) :
    0 < (Tmu mu)^[k] x ∧ (Tmu mu)^[k] x < 1 := by
  induction k with
  | zero => exact ⟨h0, h1⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    obtain ⟨a, b⟩ := ih
    rcases le_total ((Tmu mu)^[k] x) (1 / 2) with h | h
    · rw [Tmu_left h]; constructor <;> nlinarith
    · rw [Tmu_right h]; constructor <;> nlinarith

lemma itinM_InfR (hmu : 1 / 2 < mu) (hmu1 : mu < 1) {x : ℝ} (h0 : 0 < x) (h1 : x < 1) :
    InfR (itinM mu x) := by
  intro N
  by_contra hc
  push Not at hc
  have hL : ∀ k, N ≤ k → (Tmu mu)^[k] x ≤ 1 / 2 := fun k hk => by
    have := hc k hk; simp only [itinM, ne_eq, decide_eq_true_eq] at this; push Not at this
    exact this
  have hgrow : ∀ j, (Tmu mu)^[N + j] x = (2 * mu) ^ j * (Tmu mu)^[N] x := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [← add_assoc, Function.iterate_succ_apply', Tmu_left (hL _ (by omega)), ih, pow_succ]
      ring
  have hpos := (orbit_pos (by linarith) hmu1 h0 h1 N).1
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (1 / (Tmu mu)^[N] x) (show (1:ℝ) < 2 * mu by linarith)
  have := hL (N + j) (by omega)
  rw [hgrow, div_lt_iff₀ hpos] at *
  linarith

lemma itinM_inj (hmu : 1 / 2 < mu) (hmu1 : mu ≤ 1) {x x' : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1)
    (h0' : 0 ≤ x') (h1' : x' ≤ 1) (he : itinM mu x = itinM mu x') : x = x' := by
  by_contra hne
  have hd : 0 < |x' - x| := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hne))
  obtain ⟨d, hdd⟩ := pow_unbounded_of_one_lt (1 / |x' - x|) (show (1:ℝ) < 2 * mu by linarith)
  have hdiff := Tmu_diff (mu := mu) (x := x) (x' := x') (d := d) (fun i _ => by rw [he]) d le_rfl
  have a := Tmu_it_mem (by linarith) hmu1 h0 h1 d
  have b := Tmu_it_mem (by linarith) hmu1 h0' h1' d
  have hb : |(Tmu mu)^[d] x' - (Tmu mu)^[d] x| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  rw [hdiff, abs_mul, abs_mul, abs_of_pos (by positivity : (0:ℝ) < (2 * mu) ^ d)] at hb
  have hs : |(if par (itinM mu x) d = true then (-1:ℝ) else 1)| = 1 := by split_ifs <;> simp
  rw [hs, mul_one] at hb
  rw [div_lt_iff₀ hd] at hdd
  linarith

lemma gmap_strict (hmu : 1 / 2 < mu) (hmu1 : mu < 1) {x x' : ℝ} (h0 : 0 < x) (h1' : x' < 1)
    (hlt : x < x') : gmap mu x < gmap mu x' := by
  have hne : itinM mu x ≠ itinM mu x' := fun e =>
    (ne_of_lt hlt) (itinM_inj hmu hmu1.le h0.le (by linarith) (by linarith) h1'.le e)
  rcases TLt_total hne with c | c
  · exact P_lt c (itinM_InfR hmu hmu1 h0 (by linarith))
  · exact absurd c (itinM_order (by linarith) hlt)

lemma Tmu_lt_mu {v : ℝ} (hmu : 0 < mu) (hv : v ≠ 1 / 2) : Tmu mu v < mu := by
  rcases lt_or_gt_of_ne hv with h | h
  · rw [Tmu_left h.le]; nlinarith
  · rw [Tmu_right h.le]; nlinarith

/-- the µ-version of Lemma C: if `T_µ` realises `σ_m`, some `x0 < µ` has `h(x0) > c_m` -/
theorem muLemmaC (hmu : 1 / 2 < mu) (hmu1 : mu < 1) {m : ℕ} (hm : 4 ≤ m)
    (hσ : Allowed (Tmu mu) m (sigma m)) :
    ∃ x0, x0 < mu ∧ (2:ℝ) ^ (m - 1) / ((2:ℝ) ^ (m - 1) + 1) < gmap mu x0 := by
  obtain ⟨x, hx0, hx1, hok⟩ := hσ
  obtain ⟨δ, hδ, hnb⟩ := ok_open Tmu_cont hok
  obtain ⟨x', hlo, hhi, hav⟩ := exists_avoid (mu := mu) (by linarith) (1 / 2)
    (show max (x - δ) 0 < min (x + δ) 1 by
      rw [max_lt_iff, lt_min_iff, lt_min_iff]; refine ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩)
  rw [max_lt_iff] at hlo
  rw [lt_min_iff] at hhi
  have hok' : PatOK (Tmu mu) x' m (sigma m) :=
    ok_of_strict (sigma_isPat m (by omega))
      (hnb x' (by rw [abs_lt]; constructor <;> linarith))
  have horb := orbit_pos (by linarith) hmu1 hlo.2 hhi.2
  -- the T-orbit of gmap x'
  set y := gmap mu x' with hy
  have hyi : ∀ i, T^[i] y = gmap mu ((Tmu mu)^[i] x') := fun i => (gmap_iter x' i).symm
  have gs : ∀ i j, i < m → j < m → sigma m i < sigma m j → T^[i] y < T^[j] y := by
    intro i j hi hj hij
    rw [hyi, hyi]
    exact gmap_strict hmu hmu1 (horb i).1 (horb j).2 ((hok' i j hi hj).2 hij)
  have hS : SigmaReal m y := by
    refine ⟨fun i hi hi1 => gs i 1 hi (by omega) (by unfold sigma; split_ifs <;> first | omega | simp_all),
      fun i hi2 hi3 => gs i (i + 1) (by omega) hi3 (by unfold sigma; split_ifs <;> first | omega | simp_all), ?_⟩
    have := gs (m - 1) 0 (by omega) (by omega) (by unfold sigma; split_ifs <;> first | omega | simp_all)
    simpa using this
  obtain ⟨k, hk1, hk⟩ := lemmaC hm (gmap_mem x').1 (gmap_mem x').2 hS
  set z := (Tmu mu)^[k] x' with hz
  have hzmu : z < mu := by
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    rw [hz, Function.iterate_succ_apply']
    exact Tmu_lt_mu (by linarith) (hav k')
  refine ⟨(z + mu) / 2, by linarith, ?_⟩
  rw [hyi] at hk
  have := gmap_strict hmu hmu1 (horb k).1 (show (z + mu) / 2 < 1 by linarith)
    (show z < (z + mu) / 2 by linarith)
  linarith


lemma T_cont : Continuous T := by rw [← Tmu_one]; exact Tmu_cont

/-- Statement 2 of the theorem: if `T_µ` realises `σ_m`, it realises every `T`-pattern of
length `m`. -/
theorem allowed_of_level (hmu : 1 / 2 < mu) {m : ℕ} (hm : 4 ≤ m) {x0 : ℝ} (hx0 : x0 < mu)
    (hgx0 : (2:ℝ) ^ (m - 1) / ((2:ℝ) ^ (m - 1) + 1) < gmap mu x0)
    {π : ℕ → ℕ} (hp : IsPat m π) (hT : Allowed T m π) :
    Allowed (Tmu mu) m π := by
  obtain ⟨y, hy0, hy1, hok⟩ := hT
  obtain ⟨δ, hδ, hnb⟩ := ok_open T_cont hok
  obtain ⟨y1, hlo, hhi, hav⟩ := exists_avoid (mu := 1) one_pos 0
    (show max (y - δ) 0 < min (y + δ) 1 by
      rw [max_lt_iff, lt_min_iff, lt_min_iff]; refine ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩)
  rw [Tmu_one] at hav
  rw [max_lt_iff] at hlo
  rw [lt_min_iff] at hhi
  have hok1 : PatOK T y1 m π := ok_of_strict hp (hnb y1 (by rw [abs_lt]; constructor <;> linarith))
  have hdist : ∀ i j, i < m → j < m → i ≠ j → T^[i] y1 ≠ T^[j] y1 := by
    intro i j hi hj hij he
    have a := (hok1 i j hi hj); have b := (hok1 j i hj hi)
    rw [he] at a b
    simp only [lt_irrefl, false_iff] at a b
    exact hij (hp i j hi hj (by omega))
  obtain ⟨y', h0', h1', hb', hord⟩ := T_lemmaW hm hlo.2.le hhi.2.le hav hdist
  obtain ⟨z, hz0, hz1, hgz⟩ := gap_range (mu := mu) (by linarith) hx0 h0' h1'
    (fun k hk => lt_of_le_of_lt (hb' k hk) hgx0)
  refine ⟨z, hz0, hz1, ok_of_strict hp ?_⟩
  intro i j hi hj hij
  have h1 := (hord i j hi hj).1 ((hok1 i j hi hj).2 hij)
  rw [← hgz, ← gmap_iter, ← gmap_iter] at h1
  by_contra hc
  push Not at hc
  have := gmap_mono (mu := mu) (by linarith) hc
  linarith

theorem all_allowed_of_sigma (hmu : 1 / 2 < mu) (hmu1 : mu < 1) {m : ℕ} (hm : 4 ≤ m)
    (hσ : Allowed (Tmu mu) m (sigma m)) {π : ℕ → ℕ} (hp : IsPat m π) (hT : Allowed T m π) :
    Allowed (Tmu mu) m π := by
  obtain ⟨x0, hx0, hgx0⟩ := muLemmaC hmu hmu1 hm hσ
  exact allowed_of_level hmu hm hx0 hgx0 hp hT

lemma iter2 (f : ℝ → ℝ) (x : ℝ) : f^[2] x = f (f x) := rfl

/-- `T` does not realise `321` -/
lemma T_no_321 {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1) (ha : T y < y) (hb : T (T y) < T y) : False := by
  rcases le_total y (1 / 2) with h | h
  · rw [T_left h] at ha; linarith
  · rw [T_right h] at ha hb
    rcases le_total (2 - 2 * y) (1 / 2) with h' | h'
    · rw [T_left h'] at hb; linarith
    · rw [T_right h'] at hb; linarith

/-- lengths `≤ 3`: every pattern `T` realises is realised by `T_µ` -/
theorem short_allowed (hmu : 1 / 2 < mu) (hmu1 : mu < 1) {k : ℕ} (hk : k ≤ 3) {π : ℕ → ℕ}
    (hp : IsPat k π) (hT : Allowed T k π) : Allowed (Tmu mu) k π := by
  -- points: x, Tmu x, Tmu (Tmu x) in each of five orders
  set q := 2 * mu / (1 + 2 * mu) with hqdef
  have hq : q * (1 + 2 * mu) = 2 * mu := by rw [hqdef]; field_simp
  have hq1 : (2 * mu - 1) / 6 ≤ q - 1 / 2 := by
    have : (q - 1 / 2) * (2 * (1 + 2 * mu)) = 2 * mu - 1 := by linear_combination 2 * hq
    nlinarith
  have hq2 : (2 * mu - 1) / 4 ≤ mu - q := by
    have : (mu - q) * (1 + 2 * mu) = mu * (2 * mu - 1) := by linear_combination -hq
    nlinarith
  have hqT : 2 * mu * (1 - q) = q := by linear_combination -hq
  set e := (2 * mu - 1) / 32 with he
  have he0 : 0 < e := by rw [he]; linarith
  -- generic: from the three strict facts to PatOK
  have mk : ∀ x : ℝ, 0 ≤ x → x ≤ 1 →
      (∀ i j, i < k → j < k → π i < π j → (Tmu mu)^[i] x < (Tmu mu)^[j] x) → Allowed (Tmu mu) k π :=
    fun x h0 h1 h => ⟨x, h0, h1, ok_of_strict hp h⟩
  obtain ⟨y, hy0, hy1, hok⟩ := hT
  interval_cases k
  · exact mk 0 le_rfl zero_le_one (fun i j hi _ _ => absurd hi (by omega))
  · exact mk 0 le_rfl zero_le_one (fun i j hi hj h => by
      obtain rfl : i = 0 := by omega
      obtain rfl : j = 0 := by omega
      exact absurd h (lt_irrefl _))
  · have v1 : Tmu mu (1 / 4) = mu / 2 := by rw [Tmu_left (by norm_num)]; ring
    have v2 : Tmu mu (7 / 8) = mu / 4 := by rw [Tmu_right (by norm_num)]; ring
    rcases lt_or_gt_of_ne (fun e => absurd (hp 0 1 (by omega) (by omega) e) (by omega) :
      π 0 ≠ π 1) with c | c
    · refine mk (1 / 4) (by norm_num) (by norm_num) (fun i j hi hj h => ?_)
      interval_cases i <;> interval_cases j <;> simp [v1] at h ⊢ <;> first | omega | linarith
    · refine mk (7 / 8) (by norm_num) (by norm_num) (fun i j hi hj h => ?_)
      interval_cases i <;> interval_cases j <;> simp [v2] at h ⊢ <;> first | omega | linarith
  · have n01 : π 0 ≠ π 1 := fun e => absurd (hp 0 1 (by omega) (by omega) e) (by omega)
    have n02 : π 0 ≠ π 2 := fun e => absurd (hp 0 2 (by omega) (by omega) e) (by omega)
    have n12 : π 1 ≠ π 2 := fun e => absurd (hp 1 2 (by omega) (by omega) e) (by omega)
    -- the five points
    have A : ∃ x : ℝ, 0 ≤ x ∧ x ≤ 1 ∧ x < Tmu mu x ∧ Tmu mu x < Tmu mu (Tmu mu x) := by
      refine ⟨1 / 8, by norm_num, by norm_num, ?_⟩
      rw [Tmu_left (by norm_num), Tmu_left (by nlinarith)]; constructor <;> nlinarith
    have B : ∃ x : ℝ, 0 ≤ x ∧ x ≤ 1 ∧ Tmu mu x < Tmu mu (Tmu mu x) ∧ Tmu mu (Tmu mu x) < x := by
      refine ⟨7 / 8, by norm_num, by norm_num, ?_⟩
      rw [Tmu_right (by norm_num), Tmu_left (by nlinarith)]; constructor <;> nlinarith
    have C : ∃ x : ℝ, 0 ≤ x ∧ x ≤ 1 ∧ Tmu mu x < x ∧ x < Tmu mu (Tmu mu x) := by
      refine ⟨q + e, by linarith, by nlinarith, ?_⟩
      have s1 : Tmu mu (q + e) = q - 2 * mu * e := by
        rw [Tmu_right (by linarith)]; linear_combination hqT
      rw [s1, Tmu_right (by nlinarith)]
      have s2 : 2 * mu * (1 - (q - 2 * mu * e)) = q + 4 * mu ^ 2 * e := by linear_combination hqT
      rw [s2]
      constructor
      · nlinarith
      · nlinarith
    have D : ∃ x : ℝ, 0 ≤ x ∧ x ≤ 1 ∧ Tmu mu (Tmu mu x) < x ∧ x < Tmu mu x := by
      refine ⟨q - e, by linarith, by nlinarith, ?_⟩
      have s1 : Tmu mu (q - e) = q + 2 * mu * e := by
        rw [Tmu_right (by nlinarith)]; linear_combination hqT
      rw [s1, Tmu_right (by nlinarith)]
      have s2 : 2 * mu * (1 - (q + 2 * mu * e)) = q - 4 * mu ^ 2 * e := by linear_combination hqT
      rw [s2]
      constructor
      · nlinarith
      · nlinarith
    have E : ∃ x : ℝ, 0 ≤ x ∧ x ≤ 1 ∧ x < Tmu mu (Tmu mu x) ∧ Tmu mu (Tmu mu x) < Tmu mu x := by
      refine ⟨(q + e) / (2 * mu), by positivity, ?_, ?_⟩
      · rw [div_le_one (by linarith)]; nlinarith
      · have s0 : (q + e) / (2 * mu) ≤ 1 / 2 := by
          rw [div_le_iff₀ (by linarith)]; nlinarith
        have s1 : Tmu mu ((q + e) / (2 * mu)) = q + e := by
          rw [Tmu_left s0]; field_simp
        have s2 : Tmu mu (q + e) = q - 2 * mu * e := by
          rw [Tmu_right (by linarith)]; linear_combination hqT
        rw [s1, s2]
        constructor
        · rw [div_lt_iff₀ (by linarith)]
          have h1 : e * (1 + 4 * mu ^ 2) ≤ 5 * e := by nlinarith
          have h2 : (2 * mu - 1) / 2 ≤ q * (2 * mu - 1) := by nlinarith
          nlinarith
        · nlinarith
    rcases lt_or_gt_of_ne n01 with c01 | c01 <;> rcases lt_or_gt_of_ne n02 with c02 | c02 <;>
      rcases lt_or_gt_of_ne n12 with c12 | c12
    · obtain ⟨x, h0, h1, a, b⟩ := A
      refine mk x h0 h1 (fun i j hi hj h => ?_)
      interval_cases i <;> interval_cases j <;> simp [iter2] at h ⊢ <;> first | omega | linarith
    · obtain ⟨x, h0, h1, a, b⟩ := E
      refine mk x h0 h1 (fun i j hi hj h => ?_)
      interval_cases i <;> interval_cases j <;> simp [iter2] at h ⊢ <;> first | omega | linarith
    · omega
    · obtain ⟨x, h0, h1, a, b⟩ := D
      refine mk x h0 h1 (fun i j hi hj h => ?_)
      interval_cases i <;> interval_cases j <;> simp [iter2] at h ⊢ <;> first | omega | linarith
    · obtain ⟨x, h0, h1, a, b⟩ := C
      refine mk x h0 h1 (fun i j hi hj h => ?_)
      interval_cases i <;> interval_cases j <;> simp [iter2] at h ⊢ <;> first | omega | linarith
    · omega
    · obtain ⟨x, h0, h1, a, b⟩ := B
      refine mk x h0 h1 (fun i j hi hj h => ?_)
      interval_cases i <;> interval_cases j <;> simp [iter2] at h ⊢ <;> first | omega | linarith
    · exfalso
      have a := (hok 1 0 (by omega) (by omega)).2 c01
      have b := (hok 2 1 (by omega) (by omega)).2 c12
      simp [iter2] at a b
      exact T_no_321 hy0 hy1 a b

/-- `T` realises `σ_n` for every `n ≥ 3` -/
lemma sigma_T_allowed {n : ℕ} (hn : 3 ≤ n) : Allowed T n (sigma n) := by
  set ε : ℝ := (1 / 2) ^ n with hε
  have hε0 : 0 < ε := by positivity
  have hεn : (2:ℝ) ^ n * ε = 1 := by rw [hε, ← mul_pow]; norm_num
  have hε4 : 8 * ε ≤ 1 := by
    have : (8:ℝ) ≤ 2 ^ n := by
      calc (8:ℝ) = 2 ^ 3 := by norm_num
        _ ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hn
    nlinarith
  set x : ℝ := (1 - ε) / 2 with hx
  have o1 : T x = 1 - ε := by rw [hx, T_left (by linarith)]; ring
  have ok : ∀ k, 2 ≤ k → k ≤ n - 1 → T^[k] x = 2 ^ (k - 1) * ε := by
    intro k hk hkn
    induction k with
    | zero => omega
    | succ k ih =>
      rcases Nat.lt_or_ge k 2 with h | h
      · obtain rfl : k = 1 := by omega
        show T (T x) = _
        rw [o1, T_right (by linarith)]; ring
      · rw [Function.iterate_succ_apply', ih h (by omega)]
        have hsmall : (2:ℝ) ^ (k - 1) * ε ≤ 1 / 4 := by
          have : (2:ℝ) ^ (k - 1) * 4 ≤ 2 ^ n := by
            calc (2:ℝ) ^ (k - 1) * 4 = 2 ^ (k - 1 + 2) := by rw [pow_add]; norm_num
              _ ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) (by omega)
          nlinarith
        rw [T_left (by linarith), show k + 1 - 1 = (k - 1) + 1 by omega, pow_succ]; ring
  have hsm : ∀ k, 2 ≤ k → k ≤ n - 1 → T^[k] x ≤ 1 / 4 := by
    intro k hk hkn
    rw [ok k hk hkn]
    have : (2:ℝ) ^ (k - 1) * 4 ≤ 2 ^ n := by
      calc (2:ℝ) ^ (k - 1) * 4 = 2 ^ (k - 1 + 2) := by rw [pow_add]; norm_num
        _ ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) (by omega)
    nlinarith
  refine ⟨x, by linarith, by linarith, ok_of_strict (sigma_isPat n hn) ?_⟩
  intro i j hi hj hij
  have v0 : T^[0] x = x := rfl
  have v1 : T^[1] x = 1 - ε := o1
  unfold sigma at hij
  rcases Nat.lt_or_ge i 2 with hi2 | hi2 <;> rcases Nat.lt_or_ge j 2 with hj2 | hj2
  · interval_cases i <;> interval_cases j <;> simp at hij <;> first | omega | (rw [v0, v1]; linarith)
  · interval_cases i
    · simp at hij
      split_ifs at hij <;> first | omega | (rw [v0]; have := hsm j hj2 (by omega); linarith)
    · simp at hij; split_ifs at hij <;> omega
  · interval_cases j
    · rw [v0]; have := hsm i hi2 (by omega); linarith
    · rw [v1]; have := hsm i hi2 (by omega); linarith
  · rw [ok i hi2 (by omega), ok j hj2 (by omega)]
    split_ifs at hij <;> try omega
    apply mul_lt_mul_of_pos_right _ hε0
    exact pow_lt_pow_right₀ (by norm_num) (by omega)

/-- **Archer–Lalonde, Conjecture 1** (in the stronger form: for every length `n`, if some
pattern of length `n` is µ-forbidden then `σ_n` is µ-forbidden; in particular for the shortest
µ-forbidden length). -/
theorem archer_lalonde_conjecture_1 (hmu : 1 / 2 < mu) (hmu1 : mu < 1) (n : ℕ)
    (hn : ∃ π, MuForbidden mu n π) : MuForbidden mu n (sigma n) := by
  obtain ⟨π, hp, hT, hnot⟩ := hn
  have hn4 : 4 ≤ n := by
    by_contra h
    exact hnot (short_allowed hmu hmu1 (by omega) hp hT)
  refine ⟨sigma_isPat n (by omega), sigma_T_allowed (by omega), fun hσ => ?_⟩
  exact hnot (all_allowed_of_sigma hmu hmu1 hn4 hσ hp hT)

/-- the shortest-length form, literally as stated in the paper -/
theorem archer_lalonde_conjecture_1_shortest (hmu : 1 / 2 < mu) (hmu1 : mu < 1) (n : ℕ)
    (hn : ∃ π, MuForbidden mu n π) (_hmin : ∀ k < n, ∀ π, ¬ MuForbidden mu k π) :
    MuForbidden mu n (sigma n) :=
  archer_lalonde_conjecture_1 hmu hmu1 n hn


/-! The sharp threshold, with the paper's commuter `h_µ`. -/

/-- `H` solves the paper's functional equation for the commuter on `[0,1]` and is bounded there -/
def IsCommuter (mu : ℝ) (H : ℝ → ℝ) : Prop :=
  (∀ x, 0 ≤ x → x ≤ 1 / 2 → H x = H (2 * mu * x) / 2) ∧
  (∀ x, 1 / 2 < x → x ≤ 1 → H x = 1 - H (2 * mu * (1 - x)) / 2) ∧
  ∃ B, ∀ x, 0 ≤ x → x ≤ 1 → |H x| ≤ B

lemma gmap_isCommuter (hmu : 0 < mu) : IsCommuter mu (gmap mu) := by
  refine ⟨fun x _ hx => ?_, fun x hx _ => ?_, ⟨1, fun x _ _ => ?_⟩⟩
  · have := gmap_comm (mu := mu) x
    rw [Tmu_left hx, T_left (gmap_side_lo hx)] at this
    linarith
  · have := gmap_comm (mu := mu) x
    rw [Tmu_right hx.le, T_right (gmap_side_hi hx)] at this
    linarith
  · rw [abs_le]; constructor <;> linarith [(gmap_mem (mu := mu) x).1, (gmap_mem (mu := mu) x).2]

/-- the commuter is unique on `[0,1]` -/
lemma commuter_unique (hmu : 0 < mu) (hmu1 : mu ≤ 1) {H : ℝ → ℝ} (hH : IsCommuter mu H) :
    ∀ x, 0 ≤ x → x ≤ 1 → H x = gmap mu x := by
  obtain ⟨hl, hr, B, hB⟩ := hH
  have step : ∀ x, 0 ≤ x → x ≤ 1 →
      |H x - gmap mu x| ≤ |H (Tmu mu x) - gmap mu (Tmu mu x)| / 2 := by
    intro x h0 h1
    have g := gmap_comm (mu := mu) x
    rcases le_total x (1 / 2) with h | h
    · rw [Tmu_left h, T_left (gmap_side_lo h)] at g
      rw [hl x h0 h, Tmu_left h, show H (2 * mu * x) / 2 - gmap mu x =
        (H (2 * mu * x) - gmap mu (2 * mu * x)) / 2 by linarith, abs_div]
      norm_num
    · rcases h.lt_or_eq with h | h
      · rw [Tmu_right h.le, T_right (gmap_side_hi h)] at g
        rw [hr x h h1, Tmu_right h.le, show 1 - H (2 * mu * (1 - x)) / 2 - gmap mu x =
          -((H (2 * mu * (1 - x)) - gmap mu (2 * mu * (1 - x))) / 2) by linarith, abs_neg, abs_div]
        norm_num
      · subst h
        rw [Tmu_left le_rfl, T_left (gmap_side_lo le_rfl)] at g
        rw [hl _ (by norm_num) le_rfl, Tmu_left le_rfl, show H (2 * mu * (1 / 2)) / 2 - gmap mu (1 / 2) =
          (H (2 * mu * (1 / 2)) - gmap mu (2 * mu * (1 / 2))) / 2 by linarith, abs_div]
        norm_num
  have bound : ∀ n : ℕ, ∀ x, 0 ≤ x → x ≤ 1 → |H x - gmap mu x| ≤ (B + 1) / 2 ^ n := by
    intro n
    induction n with
    | zero =>
      intro x h0 h1
      have := hB x h0 h1
      have a := gmap_mem (mu := mu) x
      rw [abs_le] at this ⊢
      simp only [pow_zero, div_one]
      constructor <;> linarith [a.1, a.2]
    | succ n ih =>
      intro x h0 h1
      have hm := Tmu_mem hmu.le hmu1 h0 h1
      have := ih _ hm.1 (hm.2.trans hmu1)
      calc |H x - gmap mu x| ≤ |H (Tmu mu x) - gmap mu (Tmu mu x)| / 2 := step x h0 h1
        _ ≤ ((B + 1) / 2 ^ n) / 2 := by linarith
        _ = (B + 1) / 2 ^ (n + 1) := by rw [pow_succ]; ring
  intro x h0 h1
  by_contra hne
  have hd : 0 < |H x - gmap mu x| := abs_pos.mpr (sub_ne_zero.mpr hne)
  have hB0 : 0 < B + 1 := by have := hB x h0 h1; linarith [abs_nonneg (H x)]
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ((B + 1) / |H x - gmap mu x|) (by norm_num : (1:ℝ) < 2)
  have := bound n x h0 h1
  rw [div_lt_iff₀ hd] at hn
  rw [le_div_iff₀ (by positivity)] at this
  linarith

/-- **Sharp threshold.** For `1/2 < µ < 1` and `m ≥ 4`, with `h` the paper's commuter and
`H⁻ = sup_{0 ≤ x < µ} h(x)` (`= lim_{x↑µ} h(x)`, as `h` is increasing):
`T_µ` realises `σ_m` iff `H⁻ > c_m = 2^{m-1}/(2^{m-1}+1)`. -/
theorem sharp_threshold (hmu : 1 / 2 < mu) (hmu1 : mu < 1) {m : ℕ} (hm : 4 ≤ m)
    {H : ℝ → ℝ} (hH : IsCommuter mu H) :
    Allowed (Tmu mu) m (sigma m) ↔
      (2:ℝ) ^ (m - 1) / ((2:ℝ) ^ (m - 1) + 1) < sSup (H '' Set.Ico 0 mu) := by
  have heq := commuter_unique (by linarith) hmu1.le hH
  have himg : H '' Set.Ico 0 mu = gmap mu '' Set.Ico 0 mu := by
    apply Set.image_congr
    intro x hx
    exact heq x hx.1 (by linarith [hx.2])
  rw [himg]
  have hne : (gmap mu '' Set.Ico 0 mu).Nonempty := ⟨gmap mu 0, 0, ⟨le_rfl, by linarith⟩, rfl⟩
  have hbdd : BddAbove (gmap mu '' Set.Ico 0 mu) := ⟨1, by
    rintro _ ⟨x, _, rfl⟩; exact (gmap_mem x).2⟩
  constructor
  · intro hσ
    obtain ⟨x0, hx0, hgx0⟩ := muLemmaC hmu hmu1 hm hσ
    have hx1 : max x0 0 ∈ Set.Ico 0 mu := ⟨le_max_right _ _, max_lt hx0 (by linarith)⟩
    have := gmap_mono (mu := mu) (by linarith) (le_max_left x0 0)
    exact lt_of_lt_of_le (lt_of_lt_of_le hgx0 this) (le_csSup hbdd ⟨_, hx1, rfl⟩)
  · intro hlt
    obtain ⟨_, ⟨x1, hx1, rfl⟩, hv⟩ := exists_lt_of_lt_csSup hne hlt
    exact allowed_of_level hmu hm hx1.2 hv (sigma_isPat m (by omega)) (sigma_T_allowed (by omega))

end

end TM
