import NB.U

namespace NB
open Classical

/-! ### Subexponential prefix count of Y -/

def ones : ℕ → Sq → Sq
  | 0, s => s
  | b + 1, s => cons true (ones b s)

lemma phi_zeros (b : ℕ) (y : Sq) : phi (zeros b y) = ones b (phi y) := by
  induction b with
  | zero => rfl
  | succ b ih => simp only [zeros, ones]; rw [phi_cons_false, ih]

lemma ones_lt (a : ℕ) (s : Sq) (i : ℕ) (h : i < a) : ones a s i = true := by
  induction a generalizing i with
  | zero => omega
  | succ a ih => cases i with
    | zero => rfl
    | succ i => simp [ones]; exact ih i (by omega)

lemma ones_add (a : ℕ) (s : Sq) (i : ℕ) : ones a s (i + a) = s i := by
  induction a generalizing i with
  | zero => rfl
  | succ a ih => rw [show i + (a+1) = (i + a) + 1 by ring]; simp [ones, ih]

lemma agree_mono {n m : ℕ} {s t : Sq} (h : Agree n s t) (hm : m ≤ n) : Agree m s t :=
  fun i hi => h i (by omega)

lemma agree_zeros {n b : ℕ} {X X' : Sq} (h : Agree n X X') : Agree n (zeros b X) (zeros b X') := by
  intro i hi
  by_cases hb : i < b
  · rw [zeros_lt _ _ _ hb, zeros_lt _ _ _ hb]
  · obtain ⟨k, rfl⟩ : ∃ k, i = k + b := ⟨i - b, by omega⟩
    rw [zeros_add, zeros_add]; exact h k (by omega)

lemma agree_ones {n b : ℕ} {X X' : Sq} (h : Agree n X X') : Agree n (ones b X) (ones b X') := by
  intro i hi
  by_cases hb : i < b
  · rw [ones_lt _ _ _ hb, ones_lt _ _ _ hb]
  · obtain ⟨k, rfl⟩ : ∃ k, i = k + b := ⟨i - b, by omega⟩
    rw [ones_add, ones_add]; exact h k (by omega)

lemma zeros_clip {n b : ℕ} (X : Sq) : Agree n (zeros b X) (zeros (min b n) X) := by
  rcases le_total b n with h | h
  · rw [min_eq_left h]; intro i _; rfl
  · rw [min_eq_right h]; intro i hi
    rw [zeros_lt _ _ _ (by omega), zeros_lt _ _ _ hi]

lemma ones_clip {n b : ℕ} (X : Sq) : Agree n (ones b X) (ones (min b n) X) := by
  rcases le_total b n with h | h
  · rw [min_eq_left h]; intro i _; rfl
  · rw [min_eq_right h]; intro i hi
    rw [ones_lt _ _ _ (by omega), ones_lt _ _ _ hi]

lemma phi_agree' {n : ℕ} {s t : Sq} (h : Agree n s t) : Agree (pos s n + 1) (phi s) (phi t) := by
  have hp : ∀ j ≤ n, pos s j = pos t j := fun j hj => pos_congr (fun i hi => h i (by omega))
  intro m hm
  apply Bool.eq_iff_iff.2
  rw [phi_true_iff, phi_true_iff]
  constructor
  · rintro ⟨j, hj⟩
    have : j ≤ n := by
      by_contra hc; push Not at hc
      have := (pos_strict s) hc; omega
    exact ⟨j, by rw [← hp j this]; exact hj⟩
  · rintro ⟨j, hj⟩
    have : j ≤ n := by
      by_contra hc; push Not at hc
      have := (pos_strict t) hc; rw [← hp n le_rfl] at this; omega
    exact ⟨j, by rw [hp j this]; exact hj⟩

lemma pos_add (t : Sq) (a m : ℕ) : pos t (a + m) = pos t a + pos (sh a t) m := by
  induction a generalizing t with
  | zero => simp [pos]
  | succ a ih =>
    rw [show a + 1 + m = (a + m) + 1 by ring, pos, ih (sh 1 t), pos, sh_sh]; ring

lemma pos_phi_pos (s : Sq) (k : ℕ) : pos (phi s) (pos s k) = pos s k + 2 * k := by
  induction k generalizing s with
  | zero => simp [pos]
  | succ k ih =>
    obtain ⟨c, t, rfl⟩ : ∃ c t, s = cons c t := ⟨s 0, sh 1 s, eta s⟩
    have hL : sh (L c) (phi (cons c t)) = phi t := by
      cases c
      · rw [phi_cons_false]; simp [L]
      · rw [phi_cons_true]; simp only [L, if_true]; funext i; simp
    have h0 : pos (phi (cons c t)) (L c) = L c + 2 := by
      cases c
      · rw [phi_cons_false]; simp [L, pos]
      · rw [phi_cons_true]; simp [L, pos]
    rw [show pos (cons c t) (k+1) = L c + pos t k by simp [pos], pos_add, hL, h0, ih]; ring

lemma phi2_agree {k : ℕ} {t t' : Sq} (h : Agree k t t') :
    Agree (3 * k) (phi (phi t)) (phi (phi t')) := by
  have h1 := agree_mono (phi_agree' h) (Nat.le_succ _)
  have h2 := phi_agree' h1
  rw [pos_phi_pos] at h2
  exact agree_mono h2 (by have := le_pos t k; omega)

noncomputable def PrefY (n : ℕ) : Finset (Fin n → Bool) :=
  Finset.univ.filter (fun v => ∃ w, InY w ∧ ∀ i : Fin n, w i = v i)

noncomputable def Q (n : ℕ) : ℕ := (PrefY n).card

noncomputable def WY {m : ℕ} (v : Fin m → Bool) : Sq :=
  if h : ∃ w, InY w ∧ ∀ i : Fin m, w i = v i then Classical.choose h else z0

lemma WY_spec {m : ℕ} {v : Fin m → Bool} (hv : v ∈ PrefY m) :
    InY (WY v) ∧ ∀ i : Fin m, WY v i = v i := by
  simp only [PrefY, Finset.mem_filter, Finset.mem_univ, true_and] at hv
  simp only [WY, dif_pos hv]; exact Classical.choose_spec hv

lemma Q_le_pow (n : ℕ) : Q n ≤ 2^n := by
  have := Finset.card_le_univ (PrefY n)
  simpa [Q] using this

lemma Q_rec (n : ℕ) : Q n ≤ (n+1) * (n+1) * Q (n/3 + 1) + (n+1) + 1 := by
  set k := n/3 + 1
  let S := ((Finset.univ : Finset (Fin (n+1) × Fin (n+1))) ×ˢ PrefY k)
  let G : (Fin (n+1) × Fin (n+1)) × (Fin k → Bool) → (Fin n → Bool) :=
    fun p => fun i => zeros p.1.1 (ones p.1.2 (phi (phi (WY p.2)))) i
  let H : Fin (n+1) → (Fin n → Bool) := fun b => fun i => zeros b (phi z0) i
  let Z : Fin n → Bool := fun _ => false
  have hsub : PrefY n ⊆ S.image G ∪ Finset.univ.image H ∪ {Z} := by
    intro v hv
    simp only [PrefY, Finset.mem_filter, Finset.mem_univ, true_and] at hv
    obtain ⟨w, hw, hwv⟩ := hv
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_singleton]
    rcases desub hw with rfl | ⟨b, t, ht, rfl⟩
    · right; funext i; rw [← hwv i]; rfl
    · have hbn : min b n < n + 1 := by omega
      rcases desub ht with rfl | ⟨b', t'', ht'', rfl⟩
      · left; right
        refine ⟨⟨min b n, hbn⟩, Finset.mem_univ _, ?_⟩
        funext i; rw [← hwv i]; exact (zeros_clip (phi z0) i i.2).symm
      · left; left
        have hb'n : min b' n < n + 1 := by omega
        have hvk : (fun i : Fin k => t'' i) ∈ PrefY k := by
          simp only [PrefY, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨t'', ht'', fun _ => rfl⟩
        refine ⟨((⟨min b n, hbn⟩, ⟨min b' n, hb'n⟩), fun i : Fin k => t'' i), ?_, ?_⟩
        · simp only [S, Finset.mem_product, Finset.mem_univ, true_and]; exact hvk
        · funext i
          rw [← hwv i]
          simp only [G]
          have hag : Agree k (WY (fun i : Fin k => t'' i)) t'' :=
            fun j hj => by have := (WY_spec hvk).2 ⟨j, hj⟩; simpa using this
          have h3 := agree_mono (phi2_agree hag) (show n ≤ 3 * k by omega)
          rw [phi_zeros]
          have e1 := agree_zeros (b := min b n) (agree_ones (b := min b' n) h3) i i.2
          rw [e1]
          have e2 := zeros_clip (n := n) (b := b) (ones b' (phi (phi t''))) i i.2
          rw [e2]
          exact (agree_zeros (ones_clip (phi (phi t''))) i i.2).symm
  have c1 := Finset.card_le_card hsub
  have c2 : (S.image G ∪ Finset.univ.image H ∪ {Z}).card ≤
      (S.image G).card + (Finset.univ.image H).card + 1 := by
    have a1 := Finset.card_union_le (S.image G ∪ Finset.univ.image H) {Z}
    have a2 := Finset.card_union_le (S.image G) (Finset.univ.image H)
    rw [Finset.card_singleton] at a1; omega
  have c3 : (S.image G).card ≤ S.card := Finset.card_image_le
  have c4 : (Finset.univ.image H).card ≤ n+1 := Finset.card_image_le.trans (by simp)
  have c5 : S.card = (n+1)*(n+1)*Q k := by simp [S, Finset.card_product, Q]
  simp only [Q] at c5 ⊢
  omega

lemma eventually_poly {γ : ℝ} (hγ : 1 < γ) : ∃ M : ℕ, ∀ m ≥ M, 50 * ((m:ℝ) + 1)^2 ≤ γ^m := by
  have ht := tendsto_pow_const_div_const_pow_of_one_lt 2 hγ
  have hev := (ht.eventually (gt_mem_nhds (show (0:ℝ) < 1/200 by norm_num)))
  rw [Filter.eventually_atTop] at hev
  obtain ⟨M, hM⟩ := hev
  refine ⟨M + 1, fun m hm => ?_⟩
  have h := hM m (by omega)
  have hpos : 0 < γ^m := by positivity
  rw [div_lt_iff₀ hpos] at h
  have hm1 : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  nlinarith

lemma Q_exp {γ : ℝ} (hγ : 1 < γ) : ∃ A : ℝ, 1 ≤ A ∧ ∀ n, (Q n : ℝ) ≤ A * γ^n := by
  obtain ⟨M, hM⟩ := eventually_poly hγ
  set N0 := 2 * M + 6
  refine ⟨2^N0, one_le_pow₀ (by norm_num), fun n => ?_⟩
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have hγn : (1:ℝ) ≤ γ^n := one_le_pow₀ hγ.le
    by_cases hn : n < N0
    · have h1 : (Q n : ℝ) ≤ 2^n := by exact_mod_cast Q_le_pow n
      have h2 : (2:ℝ)^n ≤ 2^N0 := pow_le_pow_right₀ (by norm_num) hn.le
      nlinarith [show (0:ℝ) ≤ 2^N0 by positivity]
    · push Not at hn
      set k := n/3 + 1
      set m := n/2
      have hk : k < n := by omega
      have hrec : (Q n : ℝ) ≤ (n+1) * (n+1) * Q k + (n+1) + 1 := by exact_mod_cast Q_rec n
      have hQk := ih k hk
      have hmM := hM m (by omega)
      have hkm : k ≤ n - m := by omega
      have hγk : γ^k ≤ γ^(n-m) := pow_le_pow_right₀ hγ.le hkm
      have hsplit : γ^n = γ^m * γ^(n-m) := by rw [← pow_add]; congr 1; omega
      have hγnm : (1:ℝ) ≤ γ^(n-m) := one_le_pow₀ hγ.le
      have hnm : ((n:ℝ) + 1) ≤ 2 * ((m:ℝ) + 1) := by
        have : n + 1 ≤ 2 * (m + 1) := by omega
        exact_mod_cast this
      have hA : (1:ℝ) ≤ 2^N0 := one_le_pow₀ (by norm_num)
      have key : ((n:ℝ)+1) * ((n:ℝ)+1) * γ^k + ((n:ℝ)+1) + 1 ≤ γ^n := by
        rw [hsplit]
        have e1 : ((n:ℝ)+1) * ((n:ℝ)+1) * γ^k ≤ ((n:ℝ)+1)^2 * γ^(n-m) := by
          rw [sq]; exact mul_le_mul_of_nonneg_left hγk (by positivity)
        have e2 : ((n:ℝ)+1)^2 ≤ 4 * ((m:ℝ)+1)^2 := by nlinarith
        have e3 : ((n:ℝ)+1) + 1 ≤ 4 * ((m:ℝ)+1)^2 * γ^(n-m) := by nlinarith
        nlinarith
      calc (Q n : ℝ) ≤ (n+1) * (n+1) * Q k + (n+1) + 1 := hrec
        _ ≤ (n+1) * (n+1) * (2^N0 * γ^k) + (n+1) + 1 := by
            gcongr
        _ ≤ 2^N0 * (((n:ℝ)+1) * ((n:ℝ)+1) * γ^k + ((n:ℝ)+1) + 1) := by nlinarith
        _ ≤ 2^N0 * γ^n := by gcongr

/-! ### If d(1) ≤ u, every expansion lies in Y -/

section lower
variable {β : ℝ} (hβ1 : 1 < β) (hβ2 : β < 2)
include hβ1 hβ2

lemma itin_mono {x y : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) (hy0 : 0 < y) (hy1 : y ≤ 1)
    (h : x ≤ y) : ALe (itin β x) (itin β y) := by
  apply ale_of_not_alt
  rintro ⟨k, hk⟩
  have := itin_order hβ1 hβ2 k _ _ hy0 hy1 hx0 hx1 hk
  linarith

lemma all_in_Y (hau : ALe (itin β 1) u) {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    InY (itin β x) := by
  have m := orbit_mem hβ1 hβ2 hx0 hx1
  intro k
  rw [← itin_iter]
  set y := (T β)^[k] x
  have hy := m k
  have hup : ALe (itin β y) (itin β 1) := itin_mono hβ1 hβ2 hy.1 hy.2 one_pos le_rfl hy.2
  refine ⟨?_, ale_trans hup hau⟩
  have h1 : ALe (cons false u) (cons false (itin β 1)) := ale_cons.2 hau
  refine ale_trans h1 ?_
  rw [itin_eta β y]
  cases hd : itin β y 0
  · rw [ale_cons]
    have hT := T_mem hβ1 hβ2 hy.1 hy.2
    exact itin_mono hβ1 hβ2 hT.1 hT.2 one_pos le_rfl hT.2
  · exact Or.inr (alt_zero_of rfl rfl)

lemma same_digits : ∀ n (x y : ℝ), 0 < x → x ≤ 1 → 0 < y → y ≤ 1 →
    (∀ i < n, itin β x i = itin β y i) →
    |(T β)^[n] x - (T β)^[n] y| = β^n * |x - y| := by
  intro n
  induction n with
  | zero => intros; simp
  | succ n ih =>
    intro x y hx0 hx1 hy0 hy1 h
    have hb : 0 < β := by linarith
    have mx := orbit_mem hβ1 hβ2 hx0 hx1 n
    have my := orbit_mem hβ1 hβ2 hy0 hy1 n
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have hn := h n (by omega)
    have ix := itin_iff hβ1 hβ2 hx0 hx1 n
    have iy := itin_iff hβ1 hβ2 hy0 hy1 n
    have step : |T β ((T β)^[n] x) - T β ((T β)^[n] y)| = β * |(T β)^[n] x - (T β)^[n] y| := by
      by_cases hd : itin β x n = true
      · have a := ix.1 hd; have b := iy.1 (hn ▸ hd)
        rw [T_hi hβ1 hβ2 a mx.2, T_hi hβ1 hβ2 b my.2]
        rw [show 2 - β * (T β)^[n] x - (2 - β * (T β)^[n] y)
          = -(β * ((T β)^[n] x - (T β)^[n] y)) by ring, abs_neg, abs_mul, abs_of_pos hb]
      · have a : β * (T β)^[n] x < 1 := by
          by_contra hc; push Not at hc; exact hd (ix.2 hc)
        have b : β * (T β)^[n] y < 1 := by
          by_contra hc; push Not at hc; exact hd (hn ▸ iy.2 hc)
        rw [T_lo hβ1 hβ2 mx.1 a, T_lo hβ1 hβ2 my.1 b]
        rw [show 1 - β * (T β)^[n] x - (1 - β * (T β)^[n] y)
          = -(β * ((T β)^[n] x - (T β)^[n] y)) by ring, abs_neg, abs_mul, abs_of_pos hb]
    rw [step, ih x y hx0 hx1 hy0 hy1 (fun i hi => h i (by omega)), pow_succ]; ring

lemma Q_lower (hau : ALe (itin β 1) u) (n : ℕ) : ⌊β^n / 2⌋₊ ≤ Q n := by
  set M := ⌊β^n / 2⌋₊
  have hb : 0 < β := by linarith
  have hβn : 0 < β^n := by positivity
  rcases Nat.eq_zero_or_pos M with h0 | hMpos
  · rw [h0]; exact Nat.zero_le _
  have hMle : (M:ℝ) ≤ β^n / 2 := Nat.floor_le (by positivity)
  have hM0 : (0:ℝ) < M := by exact_mod_cast hMpos
  let xp : Fin M → ℝ := fun i => ((i:ℝ) + 1) / M
  have hx0 : ∀ i, 0 < xp i := fun i => by positivity
  have hx1 : ∀ i, xp i ≤ 1 := fun i => by
    simp only [xp]; rw [div_le_one hM0]
    have : (i:ℝ) + 1 ≤ M := by exact_mod_cast i.2
    exact this
  have : (Finset.univ : Finset (Fin M)).card ≤ Q n := by
    apply Finset.card_le_card_of_injOn (fun i => fun j : Fin n => itin β (xp i) j)
    · intro i _
      simp only [PrefY, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq]
      exact ⟨_, all_in_Y hβ1 hβ2 hau (hx0 i) (hx1 i), fun _ => rfl⟩
    · intro i _ j _ he
      simp only at he
      by_contra hne
      have hsame : ∀ r < n, itin β (xp i) r = itin β (xp j) r := fun r hr => congrFun he ⟨r, hr⟩
      have hd := same_digits hβ1 hβ2 n _ _ (hx0 i) (hx1 i) (hx0 j) (hx1 j) hsame
      have mi := orbit_mem hβ1 hβ2 (hx0 i) (hx1 i) n
      have mj := orbit_mem hβ1 hβ2 (hx0 j) (hx1 j) n
      have hlt1 : |(T β)^[n] (xp i) - (T β)^[n] (xp j)| < 1 := by
        rw [abs_lt]; constructor <;> linarith
      have hgap : 1 / (M:ℝ) ≤ |xp i - xp j| := by
        simp only [xp]
        rw [← sub_div, abs_div, abs_of_pos hM0]
        apply div_le_div_of_nonneg_right _ hM0.le
        have : (i:ℕ) ≠ (j:ℕ) := fun h => hne (Fin.ext h)
        rcases lt_or_gt_of_ne this with h | h
        · have : (i:ℝ) + 1 ≤ j := by exact_mod_cast h
          rw [abs_sub_comm, abs_of_pos (by linarith)]; linarith
        · have : (j:ℝ) + 1 ≤ i := by exact_mod_cast h
          rw [abs_of_pos (by linarith)]; linarith
      have : β^n * (1 / (M:ℝ)) ≤ β^n * |xp i - xp j| := mul_le_mul_of_nonneg_left hgap hβn.le
      rw [← hd] at this
      have h2 : 2 ≤ β^n * (1 / (M:ℝ)) := by
        rw [mul_one_div, le_div_iff₀ hM0]; linarith
      linarith
  simpa using this

end lower

/-- **(U) holds**: d_{−β}(1) > u in the alternating order, for every 1 < β < 2. -/
theorem hypU_holds : HypU := by
  intro β hβ1 hβ2
  by_contra hne
  have hau : ALe (itin β 1) u := ale_of_not_alt hne
  set γ := Real.sqrt β
  have hγ1 : 1 < γ := by rw [show (1:ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_lt_sqrt (by norm_num) hβ1
  have hγ2 : γ^2 = β := Real.sq_sqrt (by linarith)
  obtain ⟨A, hA1, hA⟩ := Q_exp hγ1
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (2*A + 2) hγ1
  have hlow := Q_lower hβ1 hβ2 hau n
  have hfl : β^n / 2 - 1 < (⌊β^n / 2⌋₊ : ℝ) := Nat.sub_one_lt_floor _
  have hQ : (⌊β^n / 2⌋₊ : ℝ) ≤ Q n := by exact_mod_cast hlow
  have hup := hA n
  have hbn : β^n = (γ^n)^2 := by rw [← pow_mul, mul_comm, pow_mul, hγ2]
  have hg1 : (1:ℝ) ≤ γ^n := one_le_pow₀ hγ1.le
  have h := lt_of_lt_of_le hfl (hQ.trans hup)
  rw [hbn] at h
  nlinarith

/-- **Charlier–Steiner's question, answered (no hypotheses).** The number c_n of
permutations π ∈ S_n with B⁻(π) = 1 grows faster than every polynomial. -/
theorem charlier_steiner_complete : ∀ C d : ℕ, ∃ N, ∀ n ≥ N, C * n^d < cn n :=
  charlier_steiner_not_polynomial hypU_holds

end NB
