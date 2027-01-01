import BP.Frame

/-!
# Every Parry number is a value `B(π)`

Case (i): the orbit of 1 reaches 0 (finite greedy expansion of 1).
Case (ii): the orbit of 1 never reaches 0 and is eventually periodic.
-/

namespace BP
open Finset

lemma orb_of_zero (β : ℝ) : ∀ t, orb β 0 t = 0 := by
  intro t
  induction t with
  | zero => rfl
  | succ t ih => rw [orb_succ, ih]; simp [gT]

lemma dig_zero (β : ℝ) : dig β 0 = 0 := by simp [dig]

/-- Equal tails of `A` among the first points can only come from the `c` part, with equal
points of the orbit of 1. -/
lemma tails_eq {β : ℝ} (hβ : 1 < β) {i j : ℕ} (hij : i < j)
    (h : ∀ t, A β (i + t) = A β (j + t)) :
    L0 (D β) ≤ i ∧ r β (i - L0 (D β)) = r β (j - L0 (D β)) := by
  set L := L0 (D β)
  by_cases hi : i < L
  · exfalso
    have hc : ∀ t, c β (0 + t) = c β ((j - i) + t) := by
      intro t
      have := h (L - i + t)
      rw [show i + (L - i + t) = L + t by omega, show j + (L - i + t) = L + ((j - i) + t) by omega,
        A_d, A_d] at this
      simpa using this
    have := r_eq_of_c hβ hc
    have h1 := r_lt_one hβ (k := j - i) (by omega)
    have h0' : r β 0 = 1 := by simp [r, orb_zero]
    linarith
  · refine ⟨by omega, r_eq_of_c hβ (fun t => ?_)⟩
    have := h t
    rw [show i + t = L + (i - L + t) by omega, show j + t = L + (j - L + t) by omega,
      A_d, A_d] at this
    exact this

/-! ## Case (i) -/

theorem case_finite {β : ℝ} (hβ : 1 < β) (h0 : ∃ m, r β m = 0) :
    ∃ n, ∃ π : Equiv.Perm (Fin n), Bplus π = β := by
  classical
  set m := Nat.find h0 with hm
  have hm0 : r β m = 0 := Nat.find_spec h0
  have hm1 : 1 ≤ m := by
    by_contra hc
    have : m = 0 := by omega
    rw [this] at hm0; simp [r, orb_zero] at hm0
  have hrz : ∀ t, r β (m + t) = 0 := by
    intro t; unfold r at hm0 ⊢; rw [orb_add, hm0, orb_of_zero]
  have hcz : ∀ t, c β (m + t) = 0 := by intro t; simp [c, hrz, dig_zero]
  set L := L0 (D β) with hL
  have hβ0 : 0 < β := by linarith
  refine ⟨L + m + 1, frame hβ (L + m + 1) (by omega) (fun _ _ => False) (fun _ _ h => h.elim)
    ?_ ?_ ?_⟩
  · -- distinct tails
    intro i j hij hj _
    by_contra hc; push Not at hc
    obtain ⟨hiL, hr⟩ := tails_eq hβ hij hc
    have hs := r_shift hr (m - (j - L))
    rw [show j - L + (m - (j - L)) = m by omega, hm0] at hs
    have := Nat.find_min h0 (m := i - L + (m - (j - L))) (by omega)
    exact this hs
  · -- realisations
    intro β' hbb W
    have hβ' : 0 < β' := by linarith
    set N := L + m with hN
    have hsuf : ∀ j ≤ m, V β' (A β) (L + j) (N - (L + j)) 0 = V β' (c β) j (m - j) 0 := by
      intro j hj
      rw [show N - (L + j) = m - j by omega]
      exact V_congr β' _ _ _ _ _ _ (fun t _ => by rw [show L + j + t = L + (j + t) by omega, A_d])
    have hd_lt : ∀ j ≤ m, V β' (c β) j (m - j) 0 < 1 := by
      intro j hj
      rcases Nat.eq_zero_or_pos j with rfl | hj0
      · obtain ⟨m', hm'⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
        have := V_anti_strict hβ0 hbb (c β) m' 0 le_rfl (by rw [c_zero]; exact D_pos hβ)
        have e := r_V hβ 0 m
        rw [zero_add, hm0] at e
        simp only [Nat.sub_zero]; rw [hm'] at e ⊢
        have : V β (c β) 0 (m' + 1) 0 = 1 := by rw [← e]; rfl
        linarith
      · rcases eq_or_lt_of_le hj with rfl | hjm
        · simp [V_zero]
        · have h1 := V_anti hβ0 hbb.le (c β) (m - j) j le_rfl
          have e := r_V hβ j (m - j)
          rw [show j + (m - j) = m by omega, hm0] at e
          have := r_lt_one hβ hj0
          linarith
    have hlt : ∀ k ≤ N, V β' (A β) k (N - k) 0 < 1 := by
      intro k hk
      by_cases hkL : L ≤ k
      · have := hsuf (k - L) (by omega)
        rw [show L + (k - L) = k by omega] at this
        rw [this]; exact hd_lt _ (by omega)
      · have h := prefix_ok hβ hbb N (by omega) le_rfl (by
          have := hsuf 0 (by omega); simp only [add_zero] at this; rw [this]; exact hd_lt 0 (by omega))
        exact h k (by omega)
    refine ⟨V β' (A β) 0 N 0, V_nonneg hβ' _ _ _ le_rfl, by simpa using hlt 0 (by omega), ?_,
      fun _ _ h => h.elim⟩
    intro k _
    by_cases hk : k < N
    · exact window_dig hβ' (A β) N le_rfl hlt k hk
    · have e := window_orbit hβ' (A β) N le_rfl hlt N le_rfl
      simp only [Nat.sub_self, V_zero] at e
      rw [show k = N + (k - N) by omega, orb_add, e, orb_of_zero, dig_zero,
        show N + (k - N) = L + (m + (k - N)) by omega, A_d, hcz]
  · -- lower bound chain
    intro b hb1 hbβ x hx hx' he _
    have hb0 : 0 < b := by linarith
    have e := V_orbit hb0 hx m L
    have h1 : V b (A β) L m 0 ≤ V b (fun k => dig b (orb b x k)) L m (orb b x (L + m)) :=
      V_mono hb0 _ _ m L (fun k hk hk' => he k (by omega)) (orb_nonneg hx _)
    have h2 : V b (A β) L m 0 = V b (c β) 0 m 0 :=
      V_congr b _ _ _ _ _ _ (fun t _ => by rw [zero_add, A_d])
    have h3 := V_anti hb0 hbβ (c β) m 0 le_rfl
    have h4 := r_V hβ 0 m
    rw [zero_add, hm0] at h4
    have : r β 0 = 1 := by simp [r, orb_zero]
    have := orb_lt_one (β := b) hx' L
    linarith

/-! ## Case (ii) -/

theorem case_periodic {β : ℝ} (hβ : 1 < β) (hfin : (Set.range (orb β 1)).Finite)
    (h0 : ¬ ∃ m, r β m = 0) : ∃ n, ∃ π : Equiv.Perm (Fin n), Bplus π = β := by
  classical
  have hβ0 : 0 < β := by linarith
  have hex : ∃ i, ∃ s, 0 < s ∧ r β (i + s) = r β i := by
    obtain ⟨a, b, hab, he⟩ := hfin.exists_lt_map_eq_of_forall_mem (f := orb β 1)
      (fun k => Set.mem_range_self k)
    exact ⟨a, b - a, by omega, by unfold r; rw [show a + (b - a) = b by omega]; exact he.symm⟩
  set i₀ := Nat.find hex with hi₀
  have hp : ∃ s, 0 < s ∧ r β (i₀ + s) = r β i₀ := Nat.find_spec hex
  set p := Nat.find hp with hpdef
  have hp0 : 0 < p := (Nat.find_spec hp).1
  have hper : r β (i₀ + p) = r β i₀ := (Nat.find_spec hp).2
  have hi1 : 1 ≤ i₀ := by
    by_contra hc
    have hz : i₀ = 0 := by omega
    have := hper; rw [hz, zero_add] at this
    have h1 := r_lt_one hβ (k := p) hp0
    rw [this] at h1; simp [r, orb_zero] at h1
  -- minimality
  have hmin : ∀ a b, a < b → b ≤ i₀ + p → r β a = r β b → a = i₀ ∧ b = i₀ + p := by
    intro a b hab hb he
    have ha : i₀ ≤ a := by
      by_contra hc; push Not at hc
      exact Nat.find_min hex hc ⟨b - a, by omega, by rw [show a + (b - a) = b by omega]; exact he.symm⟩
    have hs := r_shift he (i₀ + p - b)
    rw [show b + (i₀ + p - b) = i₀ + p by omega, hper] at hs
    by_cases hq : 0 < p - (b - a)
    · exfalso
      exact Nat.find_min hp (m := p - (b - a)) (by omega)
        ⟨hq, by rw [show i₀ + (p - (b - a)) = a + (i₀ + p - b) by omega]; exact hs⟩
    · omega
  have rper : ∀ t, r β (i₀ + p + t) = r β (i₀ + t) := fun t => r_shift hper t
  have cper : ∀ t, c β (i₀ + p + t) = c β (i₀ + t) := fun t => by simp [c, rper]
  have rperm : ∀ q, r β (i₀ + q * p) = r β i₀ := by
    intro q
    induction q with
    | zero => simp
    | succ q ih => rw [show i₀ + (q + 1) * p = i₀ + p + q * p by ring, rper, ih]
  have Vper : ∀ (β' : ℝ) (v : ℝ), V β' (c β) i₀ p v = v → ∀ q, V β' (c β) i₀ (q * p) v = v := by
    intro β' v hv q
    induction q with
    | zero => simp [V_zero]
    | succ q ih =>
      rw [show (q + 1) * p = p + q * p by ring, V_split]
      have : V β' (c β) (i₀ + p) (q * p) v = V β' (c β) i₀ (q * p) v :=
        V_congr β' _ _ _ _ _ _ (fun t _ => cper t)
      rw [this, ih, hv]
  -- the value of p^∞
  let Vp : ℝ → ℝ := fun b => V b (c β) i₀ p 0 / (1 - 1 / b ^ p)
  have den_pos : ∀ b : ℝ, 1 < b → 0 < 1 - 1 / b ^ p := by
    intro b hb
    have : 1 < b ^ p := one_lt_pow₀ hb hp0.ne'
    rw [sub_pos, div_lt_one (by linarith)]; exact this
  have Vp_sub : ∀ b : ℝ, 1 < b → ∀ v, V b (c β) i₀ p v - v = (Vp b - v) * (1 - 1 / b ^ p) := by
    intro b hb v
    have hb0 : 0 < b := by linarith
    have hd := den_pos b hb
    rw [V_affine hb0]
    simp only [Vp]
    rw [sub_mul, div_mul_cancel₀ _ hd.ne']
    ring
  have Vp_fix : ∀ b : ℝ, 1 < b → V b (c β) i₀ p (Vp b) = Vp b := by
    intro b hb; have := Vp_sub b hb (Vp b); simp at this; linarith
  have Vp_nonneg : ∀ b : ℝ, 1 < b → 0 ≤ Vp b := by
    intro b hb
    exact div_nonneg (V_nonneg (by linarith) _ _ _ le_rfl) (den_pos b hb).le
  have Vp_anti : ∀ b b' : ℝ, 1 < b → b ≤ b' → Vp b' ≤ Vp b := by
    intro b b' hb hbb
    have hb' : 1 < b' := by linarith
    simp only [Vp]
    apply div_le_div₀ (V_nonneg (by linarith) _ _ _ le_rfl)
      (V_anti (by linarith) hbb _ _ _ le_rfl) (den_pos b hb)
    have : 1 / b' ^ p ≤ 1 / b ^ p :=
      one_div_le_one_div_of_le (pow_pos (by linarith) _) (pow_le_pow_left₀ (by linarith) hbb _)
    linarith
  have hri : r β i₀ = Vp β := by
    have e := r_V hβ i₀ p
    rw [hper] at e
    have := Vp_sub β hβ (r β i₀)
    rw [← e, sub_self] at this
    have hd := den_pos β hβ
    rcases mul_eq_zero.1 this.symm with h | h
    · linarith
    · linarith
  set L := L0 (D β) with hL
  set n := L + i₀ + p + 1 with hn
  refine ⟨n, frame hβ n (by omega) (fun i j => i = L + i₀ ∧ j = L + i₀ + p)
    (fun i j h => by omega) ?_ ?_ ?_⟩
  · -- distinct tails
    intro i j hij hj hns
    by_contra hc; push Not at hc
    obtain ⟨hiL, hr⟩ := tails_eq hβ hij hc
    have := hmin (i - L) (j - L) (by omega) (by omega) hr
    exact hns ⟨by omega, by omega⟩
  · -- realisations
    intro β' hbb W
    have hβ' : 0 < β' := by linarith
    have hβ'1 : 1 < β' := by linarith
    -- the largest point of the orbit of 1 after time 0
    have hfin' : (Set.range (fun j => r β (j + 1))).Finite :=
      hfin.subset (by rintro _ ⟨j, rfl⟩; exact ⟨j + 1, rfl⟩)
    obtain ⟨ρ, hρ1, hρ⟩ : ∃ ρ : ℝ, ρ < 1 ∧ ∀ j, 1 ≤ j → r β j ≤ ρ := by
      have hne : hfin'.toFinset.Nonempty := ⟨r β 1, by simp⟩
      refine ⟨hfin'.toFinset.max' hne, ?_, fun j hj => ?_⟩
      · obtain ⟨k, hk⟩ := (Set.Finite.mem_toFinset hfin').1 (hfin'.toFinset.max'_mem hne)
        rw [← hk]; exact r_lt_one hβ (by omega)
      · apply hfin'.toFinset.le_max'
        rw [Set.Finite.mem_toFinset]; exact ⟨j - 1, by simp only; congr 1; omega⟩
    set δ := (1 - ρ) / 2 with hδ
    have hδ0 : 0 < δ := by rw [hδ]; linarith
    set z := r β i₀ + δ with hz
    have hz0 : 0 ≤ z := by have := r_nonneg hβ i₀; linarith
    have hz1 : z < 1 := by have := hρ i₀ hi1; rw [hz, hδ]; linarith
    have hzV : Vp β' < z := by
      have := Vp_anti β β' hβ hbb.le; rw [hz, hri]; linarith
    set F := V β' (c β) 0 i₀ (Vp β') with hF
    have hF1 : F < 1 := by
      obtain ⟨i', hi'⟩ : ∃ i', i₀ = i' + 1 := ⟨i₀ - 1, by omega⟩
      have a1 : F ≤ V β' (c β) 0 i₀ (r β i₀) :=
        V_mono hβ' _ _ _ _ (fun _ _ _ => le_rfl) (by rw [hri]; exact Vp_anti β β' hβ hbb.le)
      have a2 : V β' (c β) 0 i₀ (r β i₀) < V β (c β) 0 i₀ (r β i₀) := by
        rw [hi']; exact V_anti_strict hβ0 hbb _ _ _ (r_nonneg hβ _) (by rw [c_zero]; exact D_pos hβ)
      have a3 := r_V hβ 0 i₀
      rw [zero_add] at a3
      have : r β 0 = 1 := by simp [r, orb_zero]
      linarith
    obtain ⟨t, ht⟩ := pow_unbounded_of_one_lt (1 / (1 - F)) hβ'1
    set q := t + W + 2 with hq
    set K := i₀ + q * p with hK
    have hKq : q ≤ K := by nlinarith
    have hKp : i₀ + p ≤ K := by
      have : p ≤ q * p := Nat.le_mul_of_pos_left p (by omega)
      omega
    have hpowK : 1 / (1 - F) < β' ^ K :=
      lt_of_lt_of_le ht (pow_le_pow_right₀ hβ'1.le (by omega))
    set N := L + K with hN
    have hsuf : ∀ j ≤ K, V β' (A β) (L + j) (N - (L + j)) z = V β' (c β) j (K - j) z := by
      intro j hj
      rw [show N - (L + j) = K - j by omega]
      exact V_congr β' _ _ _ _ _ _ (fun t _ => by rw [show L + j + t = L + (j + t) by omega, A_d])
    have hd_lt : ∀ j ≤ K, V β' (c β) j (K - j) z < 1 := by
      intro j hj
      rcases Nat.eq_zero_or_pos j with rfl | hj0
      · simp only [Nat.sub_zero]
        have e1 : V β' (c β) 0 K (Vp β') = F := by
          rw [hK, V_split, zero_add, Vper β' (Vp β') (Vp_fix β' hβ'1) q]
        have e2 := V_affine hβ' (c β) K 0 z
        have e3 := V_affine hβ' (c β) K 0 (Vp β')
        have hpk : 0 < β' ^ K := pow_pos hβ' K
        have : (z - Vp β') / β' ^ K < 1 - F := by
          have h1F : 0 < 1 - F := by linarith
          rw [div_lt_iff₀ hpk]
          rw [div_lt_iff₀ h1F] at hpowK
          nlinarith [Vp_nonneg β' hβ'1]
        have : V β' (c β) 0 K z = F + (z - Vp β') / β' ^ K := by
          rw [e2, ← e1, e3]; ring
        linarith
      · have h1 := V_anti hβ0 hbb.le (c β) (K - j) j hz0
        have e := r_V hβ j (K - j)
        rw [show j + (K - j) = K by omega, hK, rperm] at e
        have e2 := V_affine hβ0 (c β) (K - j) j z
        have e3 := V_affine hβ0 (c β) (K - j) j (r β i₀)
        have hpk : 1 ≤ β ^ (K - j) := one_le_pow₀ hβ.le
        have : δ / β ^ (K - j) ≤ δ := div_le_self hδ0.le hpk
        have : V β (c β) j (K - j) z = r β j + δ / β ^ (K - j) := by
          rw [e2, e, e3, hz]; ring
        have := hρ j hj0
        rw [hδ] at *
        linarith
    have hlt : ∀ k ≤ N, V β' (A β) k (N - k) z < 1 := by
      intro k hk
      by_cases hkL : L ≤ k
      · have := hsuf (k - L) (by omega)
        rw [show L + (k - L) = k by omega] at this
        rw [this]; exact hd_lt _ (by omega)
      · have h := prefix_ok hβ hbb N (by omega) hz0 (by
          have := hsuf 0 (by omega); simp only [add_zero] at this; rw [this]; exact hd_lt 0 (by omega))
        exact h k (by omega)
    refine ⟨V β' (A β) 0 N z, V_nonneg hβ' _ _ _ hz0, by simpa using hlt 0 (by omega), ?_, ?_⟩
    · intro k hk
      exact window_dig hβ' (A β) N hz0 hlt k (by omega)
    · rintro i j ⟨rfl, rfl⟩
      rw [window_orbit hβ' (A β) N hz0 hlt _ (by omega),
        window_orbit hβ' (A β) N hz0 hlt _ (by omega)]
      rw [show L + i₀ + p = L + (i₀ + p) by omega, hsuf (i₀ + p) (by omega),
        show L + i₀ = L + i₀ by rfl, hsuf i₀ (by omega)]
      have eK : K - i₀ = p + (q - 1) * p := by
        rw [hK]; have : 1 ≤ q := by omega
        obtain ⟨q', hq'⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
        rw [hq']; simp; ring
      have eK2 : K - (i₀ + p) = (q - 1) * p := by omega
      rw [eK, V_split, eK2]
      set Y := V β' (c β) (i₀ + p) ((q - 1) * p) z with hY
      have hY2 : Vp β' < Y := by
        have : Y = V β' (c β) i₀ ((q - 1) * p) z := V_congr β' _ _ _ _ _ _ (fun t _ => cper t)
        rw [this]
        calc Vp β' = V β' (c β) i₀ ((q - 1) * p) (Vp β') :=
              (Vper β' (Vp β') (Vp_fix β' hβ'1) (q - 1)).symm
          _ < V β' (c β) i₀ ((q - 1) * p) z := V_strictMono_tail hβ' _ _ _ hzV
      have := Vp_sub β' hβ'1 Y
      have hd := den_pos β' hβ'1
      have : (Vp β' - Y) * (1 - 1 / β' ^ p) < 0 := mul_neg_of_neg_of_pos (by linarith) hd
      linarith
  · -- lower bound chain
    intro b hb1 hbβ x hx hx' he hs
    have hb0 : 0 < b := by linarith
    have hsp := hs (L + i₀) (L + i₀ + p) ⟨rfl, rfl⟩
    set e := fun k => dig b (orb b x k) with he'
    set Y := orb b x (L + i₀ + p)
    have ek := V_orbit hb0 hx p (L + i₀)
    have a1 : V b (c β) i₀ p Y ≤ orb b x (L + i₀) := by
      rw [ek]
      have : V b (c β) i₀ p Y = V b (A β) (L + i₀) p Y :=
        V_congr b _ _ _ _ _ _ (fun t _ => by rw [show L + i₀ + t = L + (i₀ + t) by omega, A_d])
      rw [this]
      exact V_mono hb0 _ _ p (L + i₀) (fun k hk hk' => he k (by omega)) le_rfl
    have hY : Vp b < Y := by
      have := Vp_sub b hb1 Y
      have hd := den_pos b hb1
      by_contra hc; push Not at hc
      have : 0 ≤ (Vp b - Y) * (1 - 1 / b ^ p) := mul_nonneg (by linarith) hd.le
      linarith
    have a2 : Vp b ≤ orb b x (L + i₀) := by
      have : V b (c β) i₀ p (Vp b) ≤ V b (c β) i₀ p Y :=
        V_mono hb0 _ _ _ _ (fun _ _ _ => le_rfl) hY.le
      rw [Vp_fix b hb1] at this; linarith
    have el := V_orbit hb0 hx i₀ L
    have a3 : V b (c β) 0 i₀ (Vp b) ≤ orb b x L := by
      rw [el]
      have : V b (c β) 0 i₀ (Vp b) = V b (A β) L i₀ (Vp b) :=
        V_congr b _ _ _ _ _ _ (fun t _ => by rw [zero_add, A_d])
      rw [this]
      exact V_mono hb0 _ _ i₀ L (fun k hk hk' => he k (by omega)) a2
    have a4 : V b (c β) 0 i₀ (Vp β) ≤ V b (c β) 0 i₀ (Vp b) :=
      V_mono hb0 _ _ _ _ (fun _ _ _ => le_rfl) (Vp_anti b β hb1 hbβ)
    have a5 := V_anti hb0 hbβ (c β) i₀ 0 (Vp_nonneg β hβ)
    have a6 := r_V hβ 0 i₀
    rw [zero_add, hri] at a6
    have : r β 0 = 1 := by simp [r, orb_zero]
    have := orb_lt_one (β := b) hx' L
    linarith

/-- **Part 2 of the theorem.** Every Parry number is a value of Elizalde's `B(π)`. -/
theorem parry_is_B {β : ℝ} (h : IsParry β) : ∃ n, ∃ π : Equiv.Perm (Fin n), Bplus π = β := by
  by_cases h0 : ∃ m, r β m = 0
  · exact case_finite h.1 h0
  · exact case_periodic h.1 h.2 h0

end BP
