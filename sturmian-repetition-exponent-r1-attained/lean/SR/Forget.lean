import SR.Basic

/-! The quantities η_k, t_k, Φ_k and the forgetting-the-past estimate. -/
namespace SR

noncomputable section

def eta (a : ℕ → ℕ) (k : ℕ) : ℝ := (q a (k-1) : ℝ) / q a k
/-- |W_k| for our word: W_k = F_{k-2}. -/
def wl (a : ℕ → ℕ) (k : ℕ) : ℝ := ((F a (k-2)).length : ℝ)
def uu (a : ℕ → ℕ) (k : ℕ) : ℝ := wl a k / q a (k-1)

/-- min(A, B) as a function of η and t. -/
def phi (η t : ℝ) : ℝ := min (1 + (1 + η) / (t + 1 + η)) (1 + (t + η) / (1 + η))

/-- Φ_k for a word in case [2]_k with |W_k| = w. -/
def Phi (a : ℕ → ℕ) (w : ℝ) (k : ℕ) : ℝ := phi (eta a k) (w / q a k)

lemma phi_lip {η η' t t' : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1) (h0' : 0 ≤ η') (h1' : η' ≤ 1)
    (t0 : 0 ≤ t) (t1 : t ≤ 1) (t0' : 0 ≤ t') :
    |phi η t - phi η' t'| ≤ 3 * (|η - η'| + |t - t'|) := by
  unfold phi
  refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le ?_ ?_)
  · have hd : 1 ≤ (t + 1 + η) * (t' + 1 + η') := by nlinarith
    have e : 1 + (1 + η) / (t + 1 + η) - (1 + (1 + η') / (t' + 1 + η')) =
        ((1 + η) * (t' - t) + t * (η - η')) / ((t + 1 + η) * (t' + 1 + η')) := by
      field_simp; ring
    rw [e, abs_div, abs_of_pos (by linarith : (0:ℝ) < (t + 1 + η) * (t' + 1 + η'))]
    rw [div_le_iff₀ (by linarith)]
    have : |(1 + η) * (t' - t) + t * (η - η')| ≤ 2 * |t - t'| + |η - η'| := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg (by linarith : (0:ℝ) ≤ 1 + η), abs_of_nonneg t0,
        abs_sub_comm t' t]
      nlinarith [abs_nonneg (t - t'), abs_nonneg (η - η')]
    nlinarith [abs_nonneg (t - t'), abs_nonneg (η - η')]
  · have e : 1 + (t + η) / (1 + η) - (1 + (t' + η') / (1 + η')) =
        ((t - t') + (η - η') + t * (η' - η) + η * (t - t')) / ((1 + η) * (1 + η')) := by
      field_simp; ring
    rw [e, abs_div, abs_of_pos (by positivity : (0:ℝ) < (1 + η) * (1 + η'))]
    rw [div_le_iff₀ (by positivity)]
    have hd : 1 ≤ (1 + η) * (1 + η') := by nlinarith
    have : |(t - t') + (η - η') + t * (η' - η) + η * (t - t')| ≤ 2 * (|η - η'| + |t - t'|) := by
      have h3 : |t * (η' - η)| ≤ |η - η'| := by
        rw [abs_mul, abs_of_nonneg t0, abs_sub_comm]; nlinarith [abs_nonneg (η - η')]
      have h4 : |η * (t - t')| ≤ |t - t'| := by
        rw [abs_mul, abs_of_nonneg h0]; nlinarith [abs_nonneg (t - t')]
      calc _ ≤ |(t - t') + (η - η') + t * (η' - η)| + |η * (t - t')| := abs_add_le _ _
        _ ≤ |(t - t') + (η - η')| + |t * (η' - η)| + |η * (t - t')| := by
            gcongr; exact abs_add_le _ _
        _ ≤ |t - t'| + |η - η'| + |t * (η' - η)| + |η * (t - t')| := by
            gcongr; exact abs_add_le _ _
        _ ≤ _ := by linarith
    nlinarith [abs_nonneg (t - t'), abs_nonneg (η - η')]

section
variable {a : ℕ → ℕ} (ha : ∀ k, 1 ≤ k → 1 ≤ a k)
include ha

lemma qpos' (k : ℕ) : (0:ℝ) < q a k := by exact_mod_cast q_pos k

lemma eta_nonneg (k : ℕ) : 0 ≤ eta a k := div_nonneg (by positivity) (le_of_lt (qpos' ha k))

lemma eta_le_one (k : ℕ) (hk : 1 ≤ k) : eta a k ≤ 1 := by
  unfold eta
  rw [div_le_one (qpos' ha k)]
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k-1, by omega⟩
  simp only [Nat.add_sub_cancel]
  exact_mod_cast q_le_succ ha j

lemma eta_rec (k : ℕ) : eta a (k+2) = 1 / (a (k+2) + eta a (k+1)) := by
  unfold eta
  simp only [show k + 2 - 1 = k + 1 by omega, Nat.add_sub_cancel]
  rw [q_succ_succ]; push_cast
  have h1 := qpos' ha (k+1); have h0 := qpos' ha k
  field_simp

lemma eta_mul_le (k : ℕ) : eta a (k+2) * eta a (k+1) ≤ 1 / 2 := by
  rw [eta_rec ha]
  have h0 := eta_nonneg ha (k+1); have h1 := eta_le_one ha (k+1) (by omega)
  have hA : (1:ℝ) ≤ a (k+2) := by exact_mod_cast ha (k+2) (by omega)
  rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by linarith) (by norm_num)]
  nlinarith

lemma wl_le_q (k : ℕ) (hk : 2 ≤ k) : wl a k ≤ q a k := by
  unfold wl q; exact_mod_cast (W_suffix ha k hk).length_le

lemma wl_succ (k : ℕ) (hk : 2 ≤ k) : wl a (k+1) = wl a k + q a (k-1) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k-2, by omega⟩
  unfold wl q
  simp only [show j + 2 + 1 - 2 = j + 1 by omega, show j + 2 - 2 = j by omega,
    show j + 2 - 1 = j + 1 by omega, F, List.length_append]; push_cast; ring

lemma uu_rec (k : ℕ) (hk : 2 ≤ k) : uu a (k+1) = eta a k * (uu a k + 1) := by
  unfold uu eta
  rw [wl_succ ha k hk, show k + 1 - 1 = k by omega]
  have h1 := qpos' ha k; have h0 := qpos' ha (k-1)
  field_simp

lemma uu_nonneg (k : ℕ) : 0 ≤ uu a k := div_nonneg (by unfold wl; positivity) (le_of_lt (qpos' ha _))

lemma uu_le_two (k : ℕ) (hk : 2 ≤ k) : uu a k ≤ 2 := by
  unfold uu
  rw [div_le_iff₀ (qpos' ha _)]
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k-2, by omega⟩
  rcases j with _ | j
  · unfold wl; simp [F, q]
    have : q a 0 ≤ q a 1 := q_le_succ ha 0
    simp [q] at this; push_cast; exact_mod_cast (by omega : (M a 1).length + (M a 0).length ≤ 2 * (M a 1).length)
  · rw [show j + 1 + 2 = (j + 2) + 1 by omega, wl_succ ha (j+2) (by omega)]
    have h1 := wl_le_q ha (j+2) (by omega)
    have h2 : (q a (j+1) : ℝ) ≤ q a (j+2) := by exact_mod_cast q_le_succ ha (j+1)
    simp only [show j + 2 + 1 - 1 = j + 2 by omega, show j + 2 - 1 = j + 1 by omega]
    linarith

lemma t_eq (k : ℕ) : wl a k / q a k = eta a k * uu a k := by
  unfold eta uu; have := qpos' ha k; have := qpos' ha (k-1); field_simp

lemma t_le_one (k : ℕ) (hk : 2 ≤ k) : wl a k / q a k ≤ 1 := by
  rw [div_le_one (qpos' ha k)]; exact wl_le_q ha k hk

end

/-- Forgetting the past: if the last D partial quotients up to k and k' agree, Φ_k and Φ'_{k'}
differ by at most 200 (D+2) (3/4)^D. -/
theorem forget {a a' : ℕ → ℕ} (ha : ∀ k, 1 ≤ k → 1 ≤ a k) (ha' : ∀ k, 1 ≤ k → 1 ≤ a' k)
    (s s' D : ℕ) (hs : 2 ≤ s) (hs' : 2 ≤ s')
    (hag : ∀ n, 1 ≤ n → n ≤ D → a (s + n) = a' (s' + n)) :
    |Phi a (wl a (s + D)) (s + D) - Phi a' (wl a' (s' + D)) (s' + D)| ≤
      200 * (D + 2) * (3/4 : ℝ) ^ D := by
  set H : ℕ → ℝ := fun n => |eta a (s+n) - eta a' (s'+n)|
  set U : ℕ → ℝ := fun n => |uu a (s+n) - uu a' (s'+n)|
  have Hstep : ∀ n, n + 1 ≤ D → H (n+1) = eta a (s+n+1) * eta a' (s'+n+1) * H n := by
    intro n hn
    simp only [H]
    obtain ⟨m, hm⟩ : ∃ m, s + n = m + 1 := ⟨s+n-1, by omega⟩
    obtain ⟨m', hm'⟩ : ∃ m', s' + n = m' + 1 := ⟨s'+n-1, by omega⟩
    have ea : s + (n+1) = m + 2 := by omega
    have ea' : s' + (n+1) = m' + 2 := by omega
    have hb : (a (m+2) : ℝ) = a' (m'+2) := by
      have := hag (n+1) (by omega) hn; rw [ea, ea'] at this; exact_mod_cast this
    rw [show s + n + 1 = m + 2 by omega, show s' + n + 1 = m' + 2 by omega, ea, ea', hm, hm',
      eta_rec ha, eta_rec ha', hb]
    have p1 : 0 < (a' (m'+2) : ℝ) + eta a (m+1) := by
      have := eta_nonneg ha (m+1); have : (1:ℝ) ≤ a' (m'+2) := by exact_mod_cast ha' _ (by omega)
      linarith
    have p2 : 0 < (a' (m'+2) : ℝ) + eta a' (m'+1) := by
      have := eta_nonneg ha' (m'+1); have : (1:ℝ) ≤ a' (m'+2) := by exact_mod_cast ha' _ (by omega)
      linarith
    rw [div_sub_div _ _ p1.ne' p2.ne', abs_div, abs_of_pos (mul_pos p1 p2)]
    rw [show 1 * (↑(a' (m' + 2)) + eta a' (m' + 1)) - (↑(a' (m' + 2)) + eta a (m + 1)) * 1
      = -(eta a (m+1) - eta a' (m'+1)) by ring, abs_neg]
    field_simp
  have Ustep : ∀ n, n + 1 ≤ D → U (n+1) ≤ eta a (s+n) * U n + 3 * H n := by
    intro n hn
    simp only [U, H]
    rw [show s + (n+1) = (s+n) + 1 by omega, show s' + (n+1) = (s'+n) + 1 by omega,
      uu_rec ha _ (by omega), uu_rec ha' _ (by omega)]
    have e : eta a (s+n) * (uu a (s+n) + 1) - eta a' (s'+n) * (uu a' (s'+n) + 1) =
      eta a (s+n) * (uu a (s+n) - uu a' (s'+n)) + (eta a (s+n) - eta a' (s'+n)) * (uu a' (s'+n) + 1) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (eta_nonneg ha _),
      abs_of_nonneg (by have := uu_nonneg ha' (s'+n); linarith : (0:ℝ) ≤ uu a' (s'+n) + 1)]
    have := uu_le_two ha' (s'+n) (by omega)
    nlinarith [abs_nonneg (eta a (s + n) - eta a' (s' + n))]
  have Hle1 : ∀ n, H n ≤ 1 := by
    intro n; simp only [H]
    have := eta_nonneg ha (s+n); have := eta_le_one ha (s+n) (by omega)
    have := eta_nonneg ha' (s'+n); have := eta_le_one ha' (s'+n) (by omega)
    rw [abs_le]; constructor <;> linarith
  have Ule2 : ∀ n, U n ≤ 2 := by
    intro n; simp only [U]
    have := uu_nonneg ha (s+n); have := uu_le_two ha (s+n) (by omega)
    have := uu_nonneg ha' (s'+n); have := uu_le_two ha' (s'+n) (by omega)
    rw [abs_le]; constructor <;> linarith
  have main : ∀ n, n ≤ D → H n ≤ 2 * (1/2:ℝ)^n ∧ U n ≤ 36 * (n + 2) * (3/4:ℝ)^n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro hn
      rcases n with _ | _ | n
      · simp; constructor <;> linarith [Hle1 0, Ule2 0]
      · constructor
        · have := Hle1 1; norm_num; linarith
        · have := Ule2 1; norm_num; linarith
      · obtain ⟨ih1, ih1'⟩ := ih (n+1) (by omega) (by omega)
        obtain ⟨ih0, ih0'⟩ := ih n (by omega) (by omega)
        have e2 := eta_mul_le ha (s+n)
        have e2' := eta_mul_le ha' (s'+n)
        have h2 : H (n+2) = (eta a (s+n+2) * eta a (s+n+1)) *
            (eta a' (s'+n+2) * eta a' (s'+n+1)) * H n := by
          rw [Hstep (n+1) hn, Hstep n (by omega)]; ring
        have p1 := eta_nonneg ha (s+n+2); have p2 := eta_nonneg ha (s+n+1)
        have p3 := eta_nonneg ha' (s'+n+2); have p4 := eta_nonneg ha' (s'+n+1)
        have Hn0 : 0 ≤ H n := abs_nonneg _
        have Un0 : 0 ≤ U n := abs_nonneg _
        have Hn10 : 0 ≤ H (n+1) := abs_nonneg _
        constructor
        · rw [h2]
          have : (eta a (s+n+2) * eta a (s+n+1)) * (eta a' (s'+n+2) * eta a' (s'+n+1)) ≤ 1/4 := by
            have := mul_le_mul e2 e2' (by positivity) (by norm_num)
            rw [show s + n + 2 = s + n + 2 from rfl] at this
            linarith
          calc _ ≤ (1/4) * H n := by gcongr
            _ ≤ (1/4) * (2 * (1/2:ℝ)^n) := by gcongr
            _ = 2 * (1/2:ℝ)^(n+2) := by ring
        · have u1 := Ustep (n+1) hn
          have u0 := Ustep n (by omega)
          have q1 := eta_le_one ha (s+(n+1)) (by omega)
          have q0 := eta_nonneg ha (s+n)
          have em : eta a (s+(n+1)) * eta a (s+n) ≤ 1/2 := by
            have := eta_mul_le ha (s+n-1)
            rw [show s + n - 1 + 2 = s + (n+1) by omega, show s + n - 1 + 1 = s + n by omega] at this
            exact this
          have hU : U (n+2) ≤ (1/2) * U n + 3 * H n + 3 * H (n+1) := by
            have : U (n+2) ≤ eta a (s+(n+1)) * (eta a (s+n) * U n + 3 * H n) + 3 * H (n+1) := by
              refine u1.trans ?_
              gcongr
            have hq : eta a (s+(n+1)) * (3 * H n) ≤ 3 * H n := by nlinarith
            nlinarith
          have pw : (1/2:ℝ)^n ≤ (3/4:ℝ)^n := pow_le_pow_left₀ (by norm_num) (by norm_num) n
          have pw0 : (0:ℝ) ≤ (3/4)^n := by positivity
          calc U (n+2) ≤ (1/2) * U n + 3 * H n + 3 * H (n+1) := hU
            _ ≤ (1/2) * (36 * (n + 2) * (3/4:ℝ)^n) + 3 * (2 * (1/2:ℝ)^n) + 3 * (2 * (1/2:ℝ)^(n+1)) := by
                gcongr
            _ ≤ 36 * ((n + 2 : ℕ) + 2 : ℝ) * (3/4:ℝ)^(n+2) := by
                push_cast
                have : (1/2:ℝ)^(n+1) = (1/2) * (1/2)^n := by ring
                rw [this, show (3/4:ℝ)^(n+2) = (9/16) * (3/4)^n by ring]
                nlinarith
  obtain ⟨hH, hU⟩ := main D le_rfl
  -- assemble
  unfold Phi
  rw [t_eq ha, t_eq ha']
  have l := phi_lip (t := eta a (s+D) * uu a (s+D)) (t' := eta a' (s'+D) * uu a' (s'+D)) (eta_nonneg ha (s+D)) (eta_le_one ha _ (by omega)) (eta_nonneg ha' (s'+D))
    (eta_le_one ha' _ (by omega)) (mul_nonneg (eta_nonneg ha _) (uu_nonneg ha _))
    (by rw [← t_eq ha]; exact t_le_one ha _ (by omega))
    (mul_nonneg (eta_nonneg ha' _) (uu_nonneg ha' _))
  refine l.trans ?_
  have ht : |eta a (s+D) * uu a (s+D) - eta a' (s'+D) * uu a' (s'+D)| ≤ 2 * H D + U D := by
    simp only [H, U]
    have e : eta a (s+D) * uu a (s+D) - eta a' (s'+D) * uu a' (s'+D) =
      (eta a (s+D) - eta a' (s'+D)) * uu a (s+D) + eta a' (s'+D) * (uu a (s+D) - uu a' (s'+D)) := by ring
    rw [e]; refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (uu_nonneg ha _), abs_of_nonneg (eta_nonneg ha' _)]
    have := uu_le_two ha (s+D) (by omega); have := eta_le_one ha' (s'+D) (by omega)
    nlinarith [abs_nonneg (eta a (s + D) - eta a' (s' + D)), abs_nonneg (uu a (s + D) - uu a' (s' + D))]
  have pw : (1/2:ℝ)^D ≤ (3/4:ℝ)^D := pow_le_pow_left₀ (by norm_num) (by norm_num) D
  have pw0 : (0:ℝ) ≤ (3/4)^D := by positivity
  have : H D = |eta a (s+D) - eta a' (s'+D)| := rfl
  rw [← this]
  nlinarith

end
end SR
