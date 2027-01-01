import NB.Real

namespace NB
open Classical MeasureTheory

/-- (IS) Ito–Sadahiro Thm 10, as quoted by Charlier–Steiner p. 3 (the case that
d_{−β}(1) is not purely periodic with odd minimal period), for 1 < β < 2. -/
def HypIS : Prop := ∀ β : ℝ, 1 < β → β < 2 → ¬ OddPer (itin β 1) →
  ∀ w : Sq, (∀ k, ALe (sh k w) (itin β 1) ∧ ALt (cons false (itin β 1)) (sh k w)) →
    ∃ x, 0 < x ∧ x ≤ 1 ∧ itin β x = w

/-- (M) Steiner, Thm 3: α < β ⟹ d_{−α}(1) < d_{−β}(1). -/
def HypM : Prop := ∀ α β : ℝ, 1 < α → α < β → β < 2 → ALt (itin α 1) (itin β 1)

/-- (U) d_{−β}(1) > u for every β > 1 (Steiner, eq. (1.5)). -/
def HypU : Prop := ∀ β : ℝ, 1 < β → β < 2 → ALt u (itin β 1)

def PerSet : Set Sq := {a | ∃ p, 1 ≤ p ∧ ∀ k, a (k+p) = a k}

lemma PerSet_countable : PerSet.Countable := by
  have hsub : PerSet ⊆ ⋃ p : ℕ, Set.range
      (fun f : Fin (p+1) → Bool => fun k => f ⟨k % (p+1), Nat.mod_lt _ (by omega)⟩) := by
    rintro a ⟨p, hp, hper⟩
    obtain ⟨p', rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by omega⟩
    refine Set.mem_iUnion.2 ⟨p', fun i => a i, ?_⟩
    funext k
    have h := per_mod (t := a) (j := 0) hp (by funext i; simp [hper]) k
    simp only [zero_add] at h
    exact h.symm
  exact (Set.countable_iUnion (fun p => Set.countable_range _)).mono hsub

lemma good_beta (hM : HypM) {b : ℝ} (hb : 1 < b) :
    ∃ β, 1 < β ∧ β < b ∧ β * β < β + 1 ∧ β < 2 ∧ itin β 1 ∉ PerSet := by
  set S : Set ℝ := {β | 1 < β ∧ β < 2 ∧ itin β 1 ∈ PerSet}
  have hS : S.Countable := by
    apply Set.MapsTo.countable_of_injOn (f := fun β => itin β 1) (t := PerSet)
    · intro β hβ; exact hβ.2.2
    · intro β hβ β' hβ' he
      simp only at he
      by_contra hne
      rcases lt_or_gt_of_ne hne with h | h
      · have := hM β β' hβ.1 h hβ'.2.1; rw [he] at this; exact alt_irrefl _ this
      · have := hM β' β hβ'.1 h hβ.2.1; rw [he] at this; exact alt_irrefl _ this
    · exact PerSet_countable
  set c := min b (3/2)
  have hc : 1 < c := lt_min hb (by norm_num)
  have h0 : volume S = 0 := hS.measure_zero volume
  by_contra hno
  push Not at hno
  have hsub : Set.Ioo 1 c ⊆ S := by
    intro β hβ
    have h1 : β < b := lt_of_lt_of_le hβ.2 (min_le_left _ _)
    have h2 : β < 3/2 := lt_of_lt_of_le hβ.2 (min_le_right _ _)
    have hb2 : β < 2 := by linarith
    by_contra hns
    have : itin β 1 ∉ PerSet := fun hp => hns (show β ∈ S from ⟨hβ.1, hb2, hp⟩)
    have hb1 : 1 < β := hβ.1
    exact this (hno β hb1 h1 (by nlinarith) hb2)
  have := measure_mono (μ := volume) hsub
  rw [h0, Real.volume_Ioo] at this
  have : ENNReal.ofReal (c - 1) = 0 := le_antisymm this bot_le
  rw [ENNReal.ofReal_eq_zero] at this
  linarith

lemma realise (hIS : HypIS) (hU : HypU) {β : ℝ} (hβ1 : 1 < β) (hβ2 : β < 2)
    (hper : itin β 1 ∉ PerSet) {w : Sq} (hw : InY w) : ∃ x, 0 < x ∧ x ≤ 1 ∧ itin β x = w := by
  apply hIS β hβ1 hβ2
  · rintro ⟨p, hp, hpp, -⟩
    exact hper ⟨p, by obtain ⟨r, hr⟩ := hp; omega, hpp⟩
  · intro k
    obtain ⟨h1, h2⟩ := hw k
    have hu := hU β hβ1 hβ2
    refine ⟨Or.inr (alt_of_ale_alt h2 hu), ?_⟩
    have : ALt (cons false (itin β 1)) (cons false u) := alt_cons.2 hu
    exact alt_of_alt_ale this h1

/-- what the counting argument needs from the dynamics: for β arbitrarily close to 1
(and below the golden ratio), every word of Y is a (−β)-expansion -/
def Oracle : Prop := ∀ b : ℝ, 1 < b → ∃ β, 1 < β ∧ β < b ∧ β * β < β + 1 ∧
  ∀ w, InY w → ∃ x, 0 < x ∧ x ≤ 1 ∧ itin β x = w

lemma oracle_of_hyps (hIS : HypIS) (hM : HypM) (hU : HypU) : Oracle := by
  intro b hb
  obtain ⟨β, hβ1, hβb, hβφ, hβ2, hper⟩ := good_beta hM hb
  exact ⟨β, hβ1, hβb, hβφ, fun w hw => realise hIS hU hβ1 hβ2 hper hw⟩

lemma lt_two_of {β : ℝ} (h1 : 1 < β) (h : β * β < β + 1) : β < 2 := by nlinarith

lemma orbit_iff {β : ℝ} (hβ1 : 1 < β) (hβ2 : β < 2) {w : Sq} (hw : Yp w) {x : ℝ}
    (hx0 : 0 < x) (hx1 : x ≤ 1) (hxw : itin β x = w) (i j : ℕ) :
    (T β)^[i] x < (T β)^[j] x ↔ ALt (sh i w) (sh j w) := by
  have m := orbit_mem hβ1 hβ2 hx0 hx1
  have key : ∀ i j, ALt (sh i w) (sh j w) → (T β)^[i] x < (T β)^[j] x := by
    intro i j ⟨k, hk⟩
    rw [← hxw, ← itin_iter, ← itin_iter] at hk
    exact itin_order hβ1 hβ2 k _ _ (m i).1 (m i).2 (m j).1 (m j).2 hk
  refine ⟨fun h => ?_, key i j⟩
  have hij : i ≠ j := by rintro rfl; exact lt_irrefl _ h
  have hne : sh i w ≠ sh j w := by
    rcases lt_or_gt_of_ne hij with h' | h'
    · exact Yp_sh_ne hw h'
    · exact (Yp_sh_ne hw h').symm
  rcases alt_total hne with h' | h'
  · exact h'
  · exact absurd (key j i h') (not_lt.2 h.le)

lemma exists_pat (hO : Oracle) (n : ℕ) {w : Sq} (hw : Yp w) :
    ∃ π : Equiv.Perm (Fin n), ∀ i j : Fin n, π i < π j ↔ ALt (sh i w) (sh j w) := by
  obtain ⟨β, hβ1, -, hβφ, hR⟩ := hO 2 (by norm_num)
  have hβ2 := lt_two_of hβ1 hβφ
  obtain ⟨x, hx0, hx1, hxw⟩ := hR w hw.1
  have hinj : Function.Injective (fun i : Fin n => (T β)^[i] x) := by
    intro i j h
    simp only at h
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h' | h'
    · exact Yp_sh_ne hw h' (by
        have a := (orbit_iff hβ1 hβ2 hw hx0 hx1 hxw i j)
        have b := (orbit_iff hβ1 hβ2 hw hx0 hx1 hxw j i)
        rw [h] at a b
        rcases alt_total (show sh i w ≠ sh j w from Yp_sh_ne hw h') with c | c
        · exact absurd (a.2 c) (lt_irrefl _)
        · exact absurd (b.2 c) (lt_irrefl _))
    · exact Yp_sh_ne hw h' (by
        have a := (orbit_iff hβ1 hβ2 hw hx0 hx1 hxw i j)
        have b := (orbit_iff hβ1 hβ2 hw hx0 hx1 hxw j i)
        rw [h] at a b
        rcases alt_total (show sh j w ≠ sh i w from Yp_sh_ne hw h') with c | c
        · exact absurd (b.2 c) (lt_irrefl _)
        · exact absurd (a.2 c) (lt_irrefl _))
  obtain ⟨π, hπ⟩ := exists_rank _ hinj
  exact ⟨π, fun i j => (hπ i j).trans (orbit_iff hβ1 hβ2 hw hx0 hx1 hxw i j)⟩

lemma Bminus_one (hO : Oracle) {n : ℕ} {w : Sq} (hw : Yp w)
    {π : Equiv.Perm (Fin n)} (hπ : ∀ i j : Fin n, π i < π j ↔ ALt (sh i w) (sh j w)) :
    Bminus n π = 1 := by
  have hall : ∀ b > (1:ℝ), ∃ β, 1 < β ∧ β < b ∧ Allowed n β π := by
    intro b hb
    obtain ⟨β, hβ1, hβb, hβφ, hR⟩ := hO b hb
    have hβ2 := lt_two_of hβ1 hβφ
    obtain ⟨x, hx0, hx1, hxw⟩ := hR w hw.1
    exact ⟨β, hβ1, hβb, x, hx0, hx1, fun i j =>
      (hπ i j).trans (orbit_iff hβ1 hβ2 hw hx0 hx1 hxw i j).symm⟩
  apply csInf_eq_of_forall_ge_of_forall_gt_exists_lt
  · obtain ⟨β, h1, -, h2⟩ := hall 2 (by norm_num); exact ⟨β, h1, h2⟩
  · intro β hβ; exact hβ.1.le
  · intro b hb; obtain ⟨β, h1, h2, h3⟩ := hall b hb; exact ⟨β, ⟨h1, h3⟩, h2⟩

/-- c_n ≥ P(n−1) − 2 -/
lemma cn_ge (hO : Oracle) (n : ℕ) (hn : 3 ≤ n) :
    P (n-1) ≤ cn n + 2 := by
  set m := n - 1 with hm
  set E := (Pref m).filter (fun v => ∀ i : Fin m, 1 ≤ i.1 → v i = true)
  have hE : E.card ≤ 2 := by
    have : E.card ≤ (Finset.univ : Finset Bool).card := by
      apply Finset.card_le_card_of_injOn (fun v => v ⟨0, by omega⟩)
      · intro v _; simp
      · intro v hv v' hv' he
        simp only [E, Finset.coe_filter, Set.mem_setOf_eq] at hv hv'
        simp only at he
        funext i
        by_cases hi : i.1 = 0
        · have : i = ⟨0, by omega⟩ := Fin.ext hi
          rw [this]; exact he
        · rw [hv.2 i (by omega), hv'.2 i (by omega)]
    simpa using this
  have hsub : E ⊆ Pref m := Finset.filter_subset _ _
  have hcard : (Pref m \ E).card = P m - E.card := by
    rw [Finset.card_sdiff_of_subset hsub]; rfl
  -- the pattern attached to a prefix
  let F : (Fin m → Bool) → Equiv.Perm (Fin n) := fun v =>
    if h : Yp (W v) then Classical.choose (exists_pat hO n h) else 1
  have hF : ∀ v ∈ Pref m, ∀ i j : Fin n, F v i < F v j ↔ ALt (sh i (W v)) (sh j (W v)) := by
    intro v hv
    have h := (W_spec hv).1
    simp only [F, dif_pos h]
    exact Classical.choose_spec (exists_pat hO n h)
  have hle : (Pref m \ E).card ≤ cn n := by
    apply Finset.card_le_card_of_injOn F
    · intro v hv
      simp only [Finset.coe_sdiff, Set.mem_diff, Finset.mem_coe] at hv
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq]
      exact Bminus_one hO (W_spec hv.1).1 (hF v hv.1)
    · intro v hv v' hv' he
      simp only [Finset.coe_sdiff, Set.mem_diff, Finset.mem_coe] at hv hv'
      obtain ⟨β, hβ1, -, hβφ, hR⟩ := hO 2 (by norm_num)
      have hβ2 := lt_two_of hβ1 hβφ
      have hw := (W_spec hv.1).1
      have hw' := (W_spec hv'.1).1
      obtain ⟨x, hx0, hx1, hxw⟩ := hR _ hw.1
      obtain ⟨y, hy0, hy1, hyw⟩ := hR _ hw'.1
      have hpat : ∀ i j, i < n → j < n →
          ((T β)^[i] x < (T β)^[j] x ↔ (T β)^[i] y < (T β)^[j] y) := by
        intro i j hi hj
        rw [orbit_iff hβ1 hβ2 hw hx0 hx1 hxw, orbit_iff hβ1 hβ2 hw' hy0 hy1 hyw,
          ← hF v hv.1 ⟨i, hi⟩ ⟨j, hj⟩, ← hF v' hv'.1 ⟨i, hi⟩ ⟨j, hj⟩]
        have he' : F v = F v' := he
        rw [he']
      have hpat' : ∀ i j, i < n → j < n →
          ((T β)^[i] y < (T β)^[j] y ↔ (T β)^[i] x < (T β)^[j] x) :=
        fun i j hi hj => (hpat i j hi hj).symm
      by_contra hne
      obtain ⟨p, hp⟩ : ∃ p : Fin m, v p ≠ v' p := by
        by_contra hc; push Not at hc; exact hne (funext hc)
      have ex : ∀ k : Fin m, itin β x k = v k := fun k => by rw [hxw]; exact (W_spec hv.1).2 k
      have ey : ∀ k : Fin m, itin β y k = v' k := fun k => by rw [hyw]; exact (W_spec hv'.1).2 k
      have inE : ∀ (z : ℝ) (v'' : Fin m → Bool), v'' ∈ Pref m → (∀ k : Fin m, itin β z k = v'' k) →
          (∀ i, 1 ≤ i → i + 2 ≤ n → itin β z i = true) → v'' ∈ E := by
        intro z v'' hv'' hz hall
        simp only [E, Finset.mem_filter]
        refine ⟨hv'', fun i hi => ?_⟩
        rw [← hz i]; exact hall i.1 hi (by omega)
      cases hvp : v p
      · have hvp' : v' p = true := by cases h : v' p <;> simp_all
        have := lemmaA hβ1 hβφ hy0 hy1 hx0 hx1 hpat' (p := p.1) (by omega)
          (by rw [ey]; exact hvp') (by rw [ex]; exact hvp)
        exact hv'.2 (inE y v' hv'.1 ey this)
      · have hvp' : v' p = false := by cases h : v' p <;> simp_all
        have := lemmaA hβ1 hβφ hx0 hx1 hy0 hy1 hpat (p := p.1) (by omega)
          (by rw [ex]; exact hvp) (by rw [ey]; exact hvp')
        exact hv.2 (inE x v hv.1 ex this)
  have : P m ≤ (Pref m \ E).card + 2 := by rw [hcard]; omega
  omega

theorem cn_superpoly_of_oracle (hO : Oracle) :
    ∀ C d : ℕ, ∃ N, ∀ n ≥ N, C * n^d < cn n := by
  intro C d
  obtain ⟨c, hc, M, hM'⟩ := P_poly (d+1)
  obtain ⟨K, hK⟩ := exists_nat_gt (2^(d+1) * (C+2) / c)
  refine ⟨M + K + 3, fun n hn => ?_⟩
  have h1 := cn_ge hO n (by omega)
  have h2 := hM' (n-1) (by omega)
  have hn1 : ((n-1 : ℕ) : ℝ) = (n:ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
  rw [hn1] at h2
  have hnK : (K:ℝ) + 3 ≤ n := by exact_mod_cast (show K + 3 ≤ n by omega)
  have hhalf : (n:ℝ)/2 ≤ (n:ℝ) - 1 := by linarith
  have hpow : ((n:ℝ)/2)^(d+1) ≤ ((n:ℝ)-1)^(d+1) := pow_le_pow_left₀ (by positivity) hhalf _
  have hnd : (1:ℝ) ≤ (n:ℝ)^d := one_le_pow₀ (by linarith)
  have hK' : 2^(d+1) * ((C:ℝ)+2) < c * n := by
    have := (div_lt_iff₀ hc).1 hK
    nlinarith
  have key : (C:ℝ) * n^d + 2 < c * ((n:ℝ)/2)^(d+1) := by
    rw [div_pow, pow_succ]
    have e : c * ((n:ℝ)^d * n / 2^(d+1)) = (c * n / 2^(d+1)) * n^d := by ring
    rw [e]
    have : (C:ℝ) + 2 < c * n / 2^(d+1) := by rw [lt_div_iff₀ (by positivity)]; linarith
    nlinarith
  have h3 : (P (n-1) : ℝ) ≤ (cn n : ℝ) + 2 := by exact_mod_cast h1
  have : (C:ℝ) * n^d < cn n := by nlinarith
  exact_mod_cast this

/-- **Main theorem** (from the three cited facts): c_n grows faster than every polynomial. -/
theorem cn_superpoly (hIS : HypIS) (hM : HypM) (hU : HypU) :
    ∀ C d : ℕ, ∃ N, ∀ n ≥ N, C * n^d < cn n :=
  cn_superpoly_of_oracle (oracle_of_hyps hIS hM hU)

end NB
