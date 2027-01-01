import TB.Cox

/-! # The type-D Catalan count for `α = (0, 1, …, 1, 2)` (Fang–Mühle–Novelli, end of §7) -/

namespace TB

open Classical

/-! ## Relabelling values -/

/-- the order-preserving relabelling of `±[m]` into `±[m+1]` that leaves a gap just above `v`
(and just below `-v`) -/
def gv (v x : ℤ) : ℤ :=
  if 0 < v then (if v < x then x + 1 else if x < -v then x - 1 else x)
  else (if -v ≤ x then x + 1 else if x ≤ v then x - 1 else x)

/-- the new value, placed in the gap: `a = (g v)⁺` -/
def av (v : ℤ) : ℤ := if 0 < v then v + 1 else v

theorem succ_eq (z : ℤ) : succ z = if z = -1 then 1 else z + 1 := rfl

/-- the fine split pattern (all regions singletons): `B_n = H_{(0,1,…,1)}(231)` -/
def FPat (n : ℕ) (P : ℤ → ℤ) : Prop :=
  ∃ i j k : ℤ, inR n i ∧ inR n k ∧ i < j ∧ j < k ∧ 0 < j ∧ P i = succ (P k) ∧ P i < P j

/-! ### Integer facts -/

section ints
variable {v x y z : ℤ}

theorem g_lt (hv : v ≠ 0) (h : x < y) : gv v x < gv v y := by
  unfold gv; split_ifs <;> omega

theorem g_lt_iff (hv : v ≠ 0) : gv v x < gv v y ↔ x < y := by
  constructor
  · intro h; by_contra h'
    rcases lt_or_eq_of_le (not_lt.mp h') with h'' | h''
    · have := g_lt hv h''; omega
    · subst h''; omega
  · exact g_lt hv

theorem g_odd (hv : v ≠ 0) (x : ℤ) : gv v (-x) = - gv v x := by
  unfold gv; split_ifs <;> omega

theorem g_ne0 (hv : v ≠ 0) (hx : x ≠ 0) : gv v x ≠ 0 := by
  unfold gv; split_ifs <;> omega

theorem g_ne_a (hv : v ≠ 0) : gv v x ≠ av v ∧ gv v x ≠ -av v := by
  unfold gv av; split_ifs <;> omega

theorem a_succ (hv : v ≠ 0) : av v = succ (gv v v) := by
  unfold gv av succ; split_ifs <;> omega

theorem g_v_lt (hv : v ≠ 0) : gv v v < av v := by
  unfold gv av; split_ifs <;> omega

-- transfer from the small permutation to the large one
theorem cs1 (hv : v ≠ 0) (hx : x ≠ 0) (hz : z ≠ 0) (h1 : x = succ z) (h2 : z ≠ v) (h3 : x ≠ -v)
    (h4 : x < y) : gv v x = succ (gv v z) ∧ gv v x < gv v y := by
  refine ⟨?_, g_lt hv h4⟩
  rw [succ_eq] at h1 ⊢; unfold gv; split_ifs at * <;> omega

theorem cs2 (hv : v ≠ 0) (h1 : x = succ v) (h3 : x ≠ -v) (h4 : x < y) :
    gv v x = succ (av v) ∧ gv v x < gv v y := by
  refine ⟨?_, g_lt hv h4⟩
  rw [succ_eq] at h1 ⊢; unfold gv av; split_ifs at * <;> omega

theorem cs3 (hv : v ≠ 0) (hz : z ≠ 0) (h1 : -v = succ z) (h2 : z ≠ v) (h4 : -v < y) :
    -av v = succ (gv v z) ∧ -av v < gv v y := by
  have := g_lt hv h4; rw [g_odd hv] at this
  rw [succ_eq] at h1 ⊢; unfold gv av at *; split_ifs at * <;> omega

theorem cs4 (hv : v ≠ 0) (h1 : -v = succ v) (h4 : -v < y) :
    -av v = succ (av v) ∧ -av v < gv v y := by
  have := g_lt hv h4; rw [g_odd hv] at this
  rw [succ_eq] at h1 ⊢; unfold gv av at *; split_ifs at * <;> omega

-- transfer from the large permutation to the small one
theorem cpA (hv : v ≠ 0) (hx : x ≠ 0) (hz : z ≠ 0) (h1 : gv v x = succ (gv v z))
    (h2 : gv v x < gv v y) : x = succ z ∧ x < y := by
  refine ⟨?_, (g_lt_iff hv).mp h2⟩
  rw [succ_eq] at h1 ⊢; unfold gv at h1; split_ifs at * <;> omega

theorem cpB (hv : v ≠ 0) (hz : z ≠ 0) (hy : y ≠ -v) (h1 : -av v = succ (gv v z))
    (h2 : -av v < gv v y) : -v = succ z ∧ -v < y := by
  rw [succ_eq] at h1 ⊢; unfold gv av at *; split_ifs at * <;> omega

theorem cpC (hv : v ≠ 0) (hx : x ≠ 0) (h1 : gv v x = succ (av v)) (h2 : gv v x < gv v y) :
    x = succ v ∧ x < y := by
  refine ⟨?_, (g_lt_iff hv).mp h2⟩
  rw [succ_eq] at h1 ⊢; unfold gv av at h1; split_ifs at * <;> omega

theorem cpD (hv : v ≠ 0) (hy : y ≠ -v) (h1 : -av v = succ (av v)) (h2 : -av v < gv v y) :
    -v = succ v ∧ -v < y := by
  rw [succ_eq] at h1 ⊢; unfold gv av at *; split_ifs at * <;> omega

end ints

/-! ### Pattern transfer -/

theorem transfer {m : ℕ} (hm : 1 ≤ m) {P Q' : ℤ → ℤ} (hP : SPf m P) {v : ℤ} (hv : P m = v)
    (h1 : ∀ p : ℤ, p ≠ 0 → -(m:ℤ) + 1 ≤ p → p ≤ m - 1 → Q' p = gv v (P p))
    (hm1 : Q' m = av v) (hm2 : Q' (-m) = -av v)
    (hM1 : Q' (m + 1) = gv v v) (hM2 : Q' (-(m + 1)) = -gv v v) :
    FPat (m + 1) Q' ↔ FPat m P := by
  have hmR : inR m m := by unfold inR; omega
  have hnmR : inR m (-m) := by unfold inR; omega
  have hv0 : v ≠ 0 := by rw [← hv]; exact (hP.maps _ hmR).1
  have hPn : P (-m) = -v := by rw [hP.odd, hv]
  have iR : ∀ x : ℤ, x ≠ 0 → -(m:ℤ) ≤ x → x ≤ m → inR m x := fun x a b c => ⟨a, b, c⟩
  have nz : ∀ p, inR m p → P p ≠ 0 := fun p hp => (hP.maps p hp).1
  -- P p = v only at m, P p = -v only at -m
  have atv : ∀ p, inR m p → P p = v → p = m := fun p hp e => hP.inj _ _ hp hmR (e.trans hv.symm)
  have atnv : ∀ p, inR m p → P p = -v → p = -m := fun p hp e => hP.inj _ _ hp hnmR (e.trans hPn.symm)
  constructor
  · rintro ⟨i, j, k, hi, hk, hij, hjk, hj0, he, hlt⟩
    unfold inR at hi hk
    -- values at positions other than ±m
    have val : ∀ p : ℤ, p ≠ 0 → -((m:ℤ)+1) ≤ p → p ≤ m + 1 → p ≠ m → p ≠ -m →
        Q' p = gv v (P (if p = m + 1 then m else if p = -(m+1) then -m else p)) := by
      intro p a b c d e
      split_ifs with f g
      · rw [f, hM1, hv]
      · rw [g, hM2, hPn, g_odd hv0]
      · exact h1 p a (by omega) (by omega)
    have hjm : j ≠ m := by
      intro e; subst e
      have : k = m + 1 := by omega
      subst this; rw [hM1, ← a_succ hv0] at he; rw [he, hm1] at hlt; omega
    have hjR : inR m j := iR j (by omega) (by omega) (by omega)
    rw [val j (by omega) (by omega) (by omega) hjm (by omega), if_neg (by omega),
      if_neg (by omega)] at hlt
    by_cases hi' : i = -m <;> by_cases hk' : k = m
    · subst hi' hk'; rw [hm2] at he hlt; rw [hm1] at he
      obtain ⟨e1, e2⟩ := cpD hv0 (fun e => by have := atnv j hjR e; omega) he hlt
      exact ⟨-m, j, m, hnmR, hmR, by omega, by omega, hj0, by rw [hPn, hv]; exact e1, by rw [hPn]; exact e2⟩
    · subst hi'; rw [hm2] at he hlt
      rw [val k (by omega) (by omega) (by omega) hk' (by omega)] at he
      set k' := (if k = m + 1 then (m:ℤ) else if k = -(m+1) then -m else k) with hk''
      have hk'R : inR m k' := by rw [hk'']; split_ifs <;> exact iR _ (by omega) (by omega) (by omega)
      obtain ⟨e1, e2⟩ := cpB hv0 (nz _ hk'R) (fun e => by have := atnv j hjR e; omega) he hlt
      exact ⟨-m, j, k', hnmR, hk'R, by omega, by rw [hk'']; split_ifs <;> omega, hj0,
        by rw [hPn]; exact e1, by rw [hPn]; exact e2⟩
    · subst hk'; rw [hm1] at he
      rw [val i (by omega) (by omega) (by omega) (by omega) hi'] at he hlt
      set i' := (if i = m + 1 then (m:ℤ) else if i = -(m+1) then -m else i) with hi''
      have hi'R : inR m i' := by rw [hi'']; split_ifs <;> exact iR _ (by omega) (by omega) (by omega)
      obtain ⟨e1, e2⟩ := cpC hv0 (nz _ hi'R) he hlt
      exact ⟨i', j, m, hi'R, hmR, by rw [hi'']; split_ifs <;> omega, by omega, hj0,
        by rw [hv]; exact e1, e2⟩
    · rw [val i (by omega) (by omega) (by omega) (by omega) hi'] at he hlt
      rw [val k (by omega) (by omega) (by omega) hk' (by omega)] at he
      set i' := (if i = m + 1 then (m:ℤ) else if i = -(m+1) then -m else i) with hi''
      set k' := (if k = m + 1 then (m:ℤ) else if k = -(m+1) then -m else k) with hk''
      have hi'R : inR m i' := by rw [hi'']; split_ifs <;> exact iR _ (by omega) (by omega) (by omega)
      have hk'R : inR m k' := by rw [hk'']; split_ifs <;> exact iR _ (by omega) (by omega) (by omega)
      obtain ⟨e1, e2⟩ := cpA hv0 (nz _ hi'R) (nz _ hk'R) he hlt
      exact ⟨i', j, k', hi'R, hk'R, by rw [hi'']; split_ifs <;> omega,
        by rw [hk'']; split_ifs <;> omega, hj0, e1, e2⟩
  · rintro ⟨i, j, k, hi, hk, hij, hjk, hj0, he, hlt⟩
    have hi0 := hi; have hk0 := hk
    unfold inR at hi hk
    have hjR : inR m j := iR j (by omega) (by omega) (by omega)
    have hjv : Q' j = gv v (P j) := h1 j (by omega) (by omega) (by omega)
    by_cases hi' : i = -m <;> by_cases hk' : k = m
    · subst hi' hk'; rw [hPn, hv] at he; rw [hPn] at hlt
      obtain ⟨e1, e2⟩ := cs4 hv0 he hlt
      refine ⟨-m, j, m, by unfold inR; omega, by unfold inR; omega, by omega, by omega, hj0, ?_, ?_⟩
      · rw [hm2, hm1]; exact e1
      · rw [hm2, hjv]; exact e2
    · subst hi'; rw [hPn] at he hlt
      have hkv : P k ≠ v := fun e => hk' (atv k hk0 e)
      obtain ⟨e1, e2⟩ := cs3 hv0 (nz k hk0) he hkv hlt
      refine ⟨-m, j, k, by unfold inR; omega, by unfold inR; omega, by omega, by omega, hj0, ?_, ?_⟩
      · rw [hm2, h1 k (by omega) (by omega) (by omega)]; exact e1
      · rw [hm2, hjv]; exact e2
    · subst hk'; rw [hv] at he
      have hiv : P i ≠ -v := fun e => hi' (atnv i hi0 e)
      obtain ⟨e1, e2⟩ := cs2 hv0 he hiv hlt
      refine ⟨i, j, m, by unfold inR; omega, by unfold inR; omega, by omega, by omega, hj0, ?_, ?_⟩
      · rw [hm1, h1 i (by omega) (by omega) (by omega)]; exact e1
      · rw [hjv, h1 i (by omega) (by omega) (by omega)]; exact e2
    · have hkv : P k ≠ v := fun e => hk' (atv k hk0 e)
      have hiv : P i ≠ -v := fun e => hi' (atnv i hi0 e)
      obtain ⟨e1, e2⟩ := cs1 hv0 (nz i hi0) (nz k hk0) he hkv hiv hlt
      refine ⟨i, j, k, by unfold inR; omega, by unfold inR; omega, hij, hjk, hj0, ?_, ?_⟩
      · rw [h1 i (by omega) (by omega) (by omega), h1 k (by omega) (by omega) (by omega)]; exact e1
      · rw [hjv, h1 i (by omega) (by omega) (by omega)]; exact e2

/-! ### Insertion as a composition of signed permutations -/

theorem SPf_of_inv {n : ℕ} {F G : ℤ → ℤ} (hF : SPf n F) (hGF : ∀ x, G (F x) = x)
    (hFG : ∀ x, F (G x) = x) : SPf n G where
  maps x hx := by
    obtain ⟨y, hy, rfl⟩ := hF.surj hx; rw [hGF]; exact hy
  inj x y hx hy h := by rw [← hFG x, ← hFG y, h]
  odd x := by
    have := hF.odd (G x); rw [hFG] at this
    rw [← this, hGF]
  out x hx := by rw [← hF.out x hx, hGF, hF.out x hx]

theorem SPf.up {m : ℕ} {P : ℤ → ℤ} (hP : SPf m P) : SPf (m + 1) P where
  maps i hi := by
    by_cases h : inR m i
    · have := hP.maps i h; unfold inR at this ⊢; omega
    · rw [hP.out i h]; exact hi
  inj i j hi hj h := by
    by_cases a : inR m i <;> by_cases b : inR m j
    · exact hP.inj i j a b h
    · rw [hP.out j b] at h; have := hP.maps i a; rw [h] at this; exact absurd this b
    · rw [hP.out i a] at h; have := hP.maps j b; rw [← h] at this; exact absurd this a
    · rwa [hP.out i a, hP.out j b] at h
  odd := hP.odd
  out i hi := hP.out i (by unfold inR at hi ⊢; omega)

theorem SPf.down {m : ℕ} {P : ℤ → ℤ} (hP : SPf (m + 1) P) (h : P ((m:ℤ) + 1) = m + 1) :
    SPf m P where
  maps i hi := by
    have h1 := hP.maps i (by unfold inR at hi ⊢; omega)
    have hne : P i ≠ m + 1 := fun e =>
      (by have := hP.inj i (m+1) (by unfold inR at hi ⊢; omega) (by unfold inR; omega) (e.trans h.symm);
          unfold inR at hi; omega)
    have hne' : P i ≠ -(m + 1) := fun e =>
      (by have := hP.inj i (-(m+1)) (by unfold inR at hi ⊢; omega) (by unfold inR; omega)
            (by rw [e, hP.odd, h]); unfold inR at hi; omega)
    unfold inR at h1 ⊢; omega
  inj i j hi hj h := hP.inj i j (by unfold inR at hi ⊢; omega) (by unfold inR at hj ⊢; omega) h
  odd := hP.odd
  out i hi := by
    by_cases h' : inR (m + 1) i
    · unfold inR at hi h'
      have : i = m + 1 ∨ i = -(m + 1) := by omega
      rcases this with rfl | rfl
      · exact h
      · rw [hP.odd, h]
    · exact hP.out i h'

/-- the value map `±[m] → ±[m+1]`, sending `±(m+1)` to the new values `±a` -/
def phi (m : ℕ) (v : ℤ) (x : ℤ) : ℤ :=
  if x = m + 1 then av v else if x = -(m + 1) then -av v
  else if x ≠ 0 ∧ -(m:ℤ) ≤ x ∧ x ≤ m then gv v x else x

def ginv (v x : ℤ) : ℤ :=
  if 0 < v then (if v + 1 < x then x - 1 else if x < -v - 1 then x + 1 else x)
  else (if -v + 1 ≤ x then x - 1 else if x ≤ v - 1 then x + 1 else x)

def psi (m : ℕ) (v : ℤ) (x : ℤ) : ℤ :=
  if x = av v then m + 1 else if x = -av v then -(m + 1)
  else if x ≠ 0 ∧ -((m:ℤ) + 1) ≤ x ∧ x ≤ m + 1 then ginv v x else x

theorem ginv_gv {v : ℤ} (hv : v ≠ 0) (x : ℤ) : ginv v (gv v x) = x := by
  unfold ginv gv; split_ifs <;> omega

theorem gv_ginv {v y : ℤ} (hv : v ≠ 0) (h1 : y ≠ av v) (h2 : y ≠ -av v) : gv v (ginv v y) = y := by
  unfold av at h1 h2; unfold ginv gv; split_ifs at * <;> omega

theorem av_ne0 {v : ℤ} (hv : v ≠ 0) : av v ≠ 0 := by unfold av; split_ifs <;> omega

theorem psi_phi {m : ℕ} {v : ℤ} (hv : inR m v) (x : ℤ) : psi m v (phi m v x) = x := by
  have hv0 := hv.1
  have ha : -((m:ℤ) + 1) ≤ av v ∧ av v ≤ m + 1 := by unfold inR at hv; unfold av; split_ifs <;> omega
  have hz := av_ne0 hv0
  unfold phi
  by_cases h1 : x = m + 1
  · rw [if_pos h1]; unfold psi; rw [if_pos rfl, h1]
  rw [if_neg h1]
  by_cases h2 : x = -(m + 1)
  · rw [if_pos h2]; unfold psi; rw [if_neg (by omega), if_pos rfl, h2]
  rw [if_neg h2]
  by_cases h3 : x ≠ 0 ∧ -(m:ℤ) ≤ x ∧ x ≤ m
  · rw [if_pos h3]; unfold psi
    obtain ⟨n1, n2⟩ := g_ne_a (x := x) hv0
    have hg := g_ne0 hv0 h3.1
    have : -((m:ℤ) + 1) ≤ gv v x ∧ gv v x ≤ m + 1 := by unfold inR at hv; unfold gv; split_ifs <;> omega
    rw [if_neg n1, if_neg n2, if_pos ⟨hg, this.1, this.2⟩, ginv_gv hv0]
  · rw [if_neg h3]; unfold psi
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]

theorem phi_psi {m : ℕ} {v : ℤ} (hv : inR m v) (x : ℤ) : phi m v (psi m v x) = x := by
  have hv0 := hv.1
  have ha : -((m:ℤ) + 1) ≤ av v ∧ av v ≤ m + 1 := by unfold inR at hv; unfold av; split_ifs <;> omega
  have hz := av_ne0 hv0
  unfold psi
  by_cases h1 : x = av v
  · rw [if_pos h1]; unfold phi; rw [if_pos rfl, h1]
  rw [if_neg h1]
  by_cases h2 : x = -av v
  · rw [if_pos h2]; unfold phi; rw [if_neg (by omega), if_pos rfl, h2]
  rw [if_neg h2]
  by_cases h3 : x ≠ 0 ∧ -((m:ℤ) + 1) ≤ x ∧ x ≤ m + 1
  · rw [if_pos h3]; unfold phi
    have hr : ginv v x ≠ 0 ∧ -(m:ℤ) ≤ ginv v x ∧ ginv v x ≤ m := by
      unfold inR at hv; unfold av at h1 h2; unfold ginv; split_ifs at * <;> omega
    rw [if_neg (by omega), if_neg (by omega), if_pos hr, gv_ginv hv0 h1 h2]
  · rw [if_neg h3]; unfold phi
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]

theorem phi_SPf {m : ℕ} {v : ℤ} (hv : inR m v) : SPf (m + 1) (phi m v) where
  maps x hx := by unfold inR at hv hx ⊢; unfold phi gv av; split_ifs <;> omega
  inj x y hx hy h := by rw [← psi_phi hv x, ← psi_phi hv y, h]
  odd x := by unfold inR at hv; unfold phi gv av; split_ifs <;> omega
  out x hx := by unfold inR at hv hx; unfold phi; split_ifs <;> omega

theorem swapv_l (x y : ℤ) : swapv x y x = y := by unfold swapv; simp
theorem swapv_r {x y : ℤ} (h : x ≠ y) : swapv x y y = x := by
  unfold swapv; rw [if_neg (Ne.symm h), if_pos rfl]
theorem swapv_o {x y z : ℤ} (h1 : z ≠ x) (h2 : z ≠ y) (h3 : z ≠ -x) (h4 : z ≠ -y) :
    swapv x y z = z := by
  unfold swapv; rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4]

/-- the larger permutation: `π = φ_v ∘ σ ∘ ((m m+1))`, where `v = σ(m)` -/
def ins (m : ℕ) (P : ℤ → ℤ) : ℤ → ℤ := phi m (P m) ∘ P ∘ swapv m (m + 1)

/-- the value `v` recovered from `b = π(m+1)` -/
def vOf (b : ℤ) : ℤ := if 0 < b then b else b + 1

/-- the smaller permutation -/
def del (m : ℕ) (Q' : ℤ → ℤ) : ℤ → ℤ := psi m (vOf (Q' ((m:ℤ) + 1))) ∘ Q' ∘ swapv m (m + 1)

theorem sw_SPf {m : ℕ} (hm : 1 ≤ m) : SPf (m + 1) (swapv m (m + 1)) :=
  SPf.swap (by unfold inR; omega) (by unfold inR; omega) (by omega)

theorem ins_facts {m : ℕ} (hm : 1 ≤ m) {P : ℤ → ℤ} (hP : SPf m P) :
    SPf (m + 1) (ins m P) ∧
    (∀ p : ℤ, p ≠ 0 → -(m:ℤ) + 1 ≤ p → p ≤ m - 1 → ins m P p = gv (P m) (P p)) ∧
    ins m P m = av (P m) ∧ ins m P (-m) = -av (P m) ∧
    ins m P (m + 1) = gv (P m) (P m) ∧ ins m P (-(m + 1)) = -gv (P m) (P m) := by
  have hmR : inR m m := by unfold inR; omega
  have hv := hP.maps _ hmR
  have hS : SPf (m + 1) (ins m P) := (phi_SPf hv).comp (hP.up.comp (sw_SPf hm))
  have e1 : ins m P m = av (P m) := by
    simp only [ins, Function.comp]
    rw [swapv_l, hP.out ((m:ℤ) + 1) (by unfold inR; omega)]; unfold phi; simp
  have e2 : ins m P (m + 1) = gv (P m) (P m) := by
    simp only [ins, Function.comp]
    rw [swapv_r (by omega)]
    unfold phi; unfold inR at hv
    rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
  refine ⟨hS, ?_, e1, by rw [hS.odd, e1], e2, by rw [hS.odd, e2]⟩
  intro p a b c
  have hpR : inR m p := by unfold inR; omega
  have hPp := hP.maps p hpR
  simp only [ins, Function.comp]
  rw [swapv_o (by omega) (by omega) (by omega) (by omega)]
  unfold phi; unfold inR at hPp
  rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]

/-- Step 2: in `B_{m+1}`, a descent at `m` has `π(m) = π(m+1)⁺` -/
theorem descent_succ {m : ℕ} (hm : 1 ≤ m) {Q' : ℤ → ℤ} (hQ : SPf (m + 1) Q')
    (hnp : ¬ FPat (m + 1) Q') (hd : Q' ((m:ℤ) + 1) < Q' m) : Q' m = succ (Q' ((m:ℤ) + 1)) := by
  have hmR : inR (m + 1) m := by unfold inR; omega
  have hMR : inR (m + 1) ((m:ℤ) + 1) := by unfold inR; push_cast; omega
  have ha := hQ.maps _ hmR
  have hb := hQ.maps _ hMR
  have hcR : inR (m + 1) (succ (Q' ((m:ℤ) + 1))) := by
    unfold inR at ha hb ⊢; rw [succ_eq]; split_ifs <;> omega
  obtain ⟨i, hi, hie⟩ := hQ.surj hcR
  by_contra hne
  have him : i ≠ m := fun e => hne (by subst e; exact hie)
  have hiM : i ≠ m + 1 := fun e => by
    rw [e] at hie; exact succ_ne_self _ hie
  apply hnp
  refine ⟨i, m, m + 1, hi, hMR, by unfold inR at hi; push_cast at hi; omega, by omega, by omega,
    hie, ?_⟩
  rw [hie]
  have hne' : succ (Q' ((m:ℤ) + 1)) ≠ Q' m := fun e => him (hQ.inj _ _ hi hmR (hie.trans e))
  unfold inR at ha hb; rw [succ_eq] at hne' ⊢; split_ifs at * <;> omega

theorem vOf_gv {v : ℤ} (hv : v ≠ 0) : vOf (gv v v) = v := by
  unfold vOf gv; split_ifs <;> omega

theorem del_facts {m : ℕ} (hm : 1 ≤ m) {Q' : ℤ → ℤ} (hQ : SPf (m + 1) Q')
    (hnp : ¬ FPat (m + 1) Q') (hd : Q' ((m:ℤ) + 1) < Q' m) :
    SPf m (del m Q') ∧ del m Q' m = vOf (Q' ((m:ℤ) + 1)) ∧ ins m (del m Q') = Q' := by
  have hmR : inR (m + 1) m := by unfold inR; omega
  have hMR : inR (m + 1) ((m:ℤ) + 1) := by unfold inR; push_cast; omega
  have hnMR : inR (m + 1) (-((m:ℤ) + 1)) := by unfold inR; push_cast; omega
  have ha := hQ.maps _ hmR
  have hb := hQ.maps _ hMR
  have hsucc := descent_succ hm hQ hnp hd
  set b := Q' ((m:ℤ) + 1) with hbdef
  have hb1 : b ≠ -1 := by
    intro e
    have : Q' m = Q' (-((m:ℤ) + 1)) := by rw [hsucc, hQ.odd, ← hbdef, e]; rfl
    have := hQ.inj _ _ hmR hnMR this; omega
  set v := vOf b with hvdef
  have hvR : inR m v := by
    unfold inR at ha hb ⊢; rw [hvdef]; unfold vOf; rw [succ_eq, if_neg hb1] at hsucc
    split_ifs <;> omega
  have hav : av v = Q' m := by
    rw [hsucc, succ_eq, if_neg hb1, hvdef]; unfold vOf av; unfold inR at hb; split_ifs <;> omega
  have hgv : gv v v = b := by
    rw [hvdef]; unfold vOf gv; unfold inR at hb; rw [succ_eq, if_neg hb1] at hsucc
    split_ifs <;> omega
  have hpsi : SPf (m + 1) (psi m v) := SPf_of_inv (phi_SPf hvR) (psi_phi hvR) (phi_psi hvR)
  have hS1 : SPf (m + 1) (del m Q') := hpsi.comp (hQ.comp (sw_SPf hm))
  have hfix : del m Q' ((m:ℤ) + 1) = m + 1 := by
    simp only [del, Function.comp]; rw [swapv_r (by omega), ← hbdef, ← hvdef, ← hav]
    unfold psi; simp
  have hphi_v : phi m v v = gv v v := by
    unfold phi; unfold inR at hvR; rw [if_neg (by omega), if_neg (by omega), if_pos hvR]
  have hdm : del m Q' m = v := by
    simp only [del, Function.comp]; rw [swapv_l, ← hbdef, ← hvdef, ← hgv, ← hphi_v, psi_phi hvR]
  refine ⟨hS1.down hfix, hdm, ?_⟩
  funext x
  show phi m (del m Q' m) (del m Q' (swapv m (m + 1) x)) = Q' x
  rw [hdm]
  show phi m v (psi m v (Q' (swapv m (m + 1) (swapv m (m + 1) x)))) = Q' x
  rw [phi_psi hvR, swapv_invol (by omega) (by omega) (by omega)]

theorem del_ins {m : ℕ} (hm : 1 ≤ m) {P : ℤ → ℤ} (hP : SPf m P) : del m (ins m P) = P := by
  obtain ⟨_, _, _, _, hM1, _⟩ := ins_facts hm hP
  have hv := hP.maps _ (show inR m m by unfold inR; omega)
  funext x
  show psi m (vOf (ins m P ((m:ℤ) + 1))) (ins m P (swapv m (m + 1) x)) = P x
  rw [hM1, vOf_gv hv.1]
  show psi m (P m) (phi m (P m) (P (swapv m (m + 1) (swapv m (m + 1) x)))) = P x
  rw [psi_phi hv, swapv_invol (by omega) (by omega) (by omega)]

theorem ins_in {m : ℕ} (hm : 1 ≤ m) {P : ℤ → ℤ} (hP : SPf m P) (hnp : ¬ FPat m P) :
    SPf (m + 1) (ins m P) ∧ ¬ FPat (m + 1) (ins m P) ∧ ins m P ((m:ℤ) + 1) < ins m P m := by
  obtain ⟨hS, h1, hm1, hm2, hM1, hM2⟩ := ins_facts hm hP
  have hv := hP.maps _ (show inR m m by unfold inR; omega)
  refine ⟨hS, fun h => hnp ((transfer hm hP rfl h1 hm1 hm2 hM1 hM2).mp h), ?_⟩
  rw [hM1, hm1]; exact g_v_lt hv.1

theorem del_in {m : ℕ} (hm : 1 ≤ m) {Q' : ℤ → ℤ} (hQ : SPf (m + 1) Q')
    (hnp : ¬ FPat (m + 1) Q') (hd : Q' ((m:ℤ) + 1) < Q' m) :
    SPf m (del m Q') ∧ ¬ FPat m (del m Q') := by
  obtain ⟨hS, _, he⟩ := del_facts hm hQ hnp hd
  obtain ⟨_, h1, hm1, hm2, hM1, hM2⟩ := ins_facts hm hS
  refine ⟨hS, fun h => hnp ?_⟩
  have := (transfer hm hS rfl h1 hm1 hm2 hM1 hM2).mpr h
  rwa [he] at this

/-! ## Windows -/

def win (n : ℕ) (F : ℤ → ℤ) : List ℤ := (List.range' 1 n).map (fun i : ℕ => F i)

theorem win_spec {n : ℕ} {P : ℤ → ℤ} (hP : SPf n P) : SPw n (win n P) ∧ Fw n (win n P) = P := by
  have hl : (win n P).length = n := by simp [win]
  have hget : ∀ m (hm : m < (win n P).length), (win n P)[m] = P ((m:ℤ) + 1) := by
    intro m hm; simp [win, List.getElem_range']; push_cast; ring_nf
  have hSP : SPw n (win n P) := by
    unfold SPw
    apply List.Subperm.perm_of_length_le _ (by simp [win])
    apply List.subperm_of_subset
    · rw [List.nodup_iff_injective_get]
      intro ⟨a, ha⟩ ⟨b, hb⟩ hab
      simp only [List.get_eq_getElem, List.getElem_map, List.length_map] at hab ha hb
      rw [hget a ha, hget b hb] at hab
      have ia : inR n ((a:ℤ) + 1) := by unfold inR; omega
      have ib : inR n ((b:ℤ) + 1) := by unfold inR; omega
      have iab : inR n (-((b:ℤ) + 1)) := by unfold inR; omega
      have := hP.maps _ ia; have := hP.maps _ ib
      rcases Int.natAbs_eq_natAbs_iff.mp hab with e | e
      · have := hP.inj _ _ ia ib e; ext; simp; omega
      · have := hP.inj _ _ ia iab (by rw [hP.odd]; exact e); omega
    · intro x hx
      rw [List.mem_map] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hy
      rw [hget m hm]
      have := hP.maps _ (show inR n ((m:ℤ) + 1) by unfold inR; omega)
      rw [List.mem_range']; unfold inR at this
      generalize P ((m:ℤ) + 1) = c at this ⊢
      have hc1 : 1 ≤ c.natAbs := Int.natAbs_pos.mpr this.1
      have hc2 : c.natAbs ≤ n := by
        rw [← Int.ofNat_le, Int.natCast_natAbs, abs_le]; omega
      exact ⟨c.natAbs - 1, by omega, by omega⟩
  refine ⟨hSP, ?_⟩
  funext i
  by_cases hi : inR n i
  · simp only [Fw, if_pos hi]
    unfold inR at hi
    rcases lt_or_gt_of_ne hi.1 with h | h
    · rw [Pw_neg' h (by omega), hget _ (by omega), show ((((-i).toNat - 1 : ℕ) : ℤ) + 1) = -i by omega,
        hP.odd, neg_neg]
    · rw [Pw_pos' h (by omega), hget _ (by omega), show (((i.toNat - 1 : ℕ) : ℤ) + 1) = i by omega]
  · simp only [Fw, if_neg hi, hP.out i hi]

theorem win_Fw {n : ℕ} {w : List ℤ} (hw : SPw n w) : win n (Fw n w) = w :=
  Fw_inj (win_spec (Fw_SPf hw)).1 hw (win_spec (Fw_SPf hw)).2

theorem SPw_Lists {n : ℕ} {w : List ℤ} (hw : SPw n w) : w ∈ Lists n n :=
  mem_Lists.mpr ⟨SPw_len hw, fun x hx => (hw.abs hx).2⟩

/-- `B_n`: windows with no fine split pattern -/
noncomputable def Bset (n : ℕ) : Finset (List ℤ) :=
  (Lists n n).filter (fun w => SPw n w ∧ ¬ FPat n (Fw n w))

/-- Step 3: descents at `m` in `B_{m+1}` are in bijection with `B_m` -/
theorem card_descents {m : ℕ} (hm : 1 ≤ m) :
    ((Bset (m + 1)).filter (fun w => Fw (m + 1) w ((m:ℤ) + 1) < Fw (m + 1) w m)).card =
      (Bset m).card := by
  apply Finset.card_nbij' (fun w => win m (del m (Fw (m + 1) w)))
    (fun w => win (m + 1) (ins m (Fw m w)))
  · intro w hw
    simp only [Bset, Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_filter] at hw ⊢
    obtain ⟨⟨_, hS, hnp⟩, hd⟩ := hw
    obtain ⟨h1, h2⟩ := del_in hm (Fw_SPf hS) hnp hd
    obtain ⟨h3, h4⟩ := win_spec h1
    exact ⟨SPw_Lists h3, h3, by rw [h4]; exact h2⟩
  · intro w hw
    simp only [Bset, Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_filter] at hw ⊢
    obtain ⟨_, hS, hnp⟩ := hw
    obtain ⟨h1, h2, h3⟩ := ins_in hm (Fw_SPf hS) hnp
    obtain ⟨h5, h6⟩ := win_spec h1
    exact ⟨⟨SPw_Lists h5, h5, by rw [h6]; exact h2⟩, by rw [h6]; exact h3⟩
  · intro w hw
    simp only [Bset, Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_filter] at hw
    obtain ⟨⟨_, hS, hnp⟩, hd⟩ := hw
    obtain ⟨h1, _, h3⟩ := del_facts hm (Fw_SPf hS) hnp hd
    simp only
    rw [(win_spec h1).2, h3, win_Fw hS]
  · intro w hw
    simp only [Bset, Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_filter] at hw
    obtain ⟨_, hS, hnp⟩ := hw
    obtain ⟨h1, _, _⟩ := ins_in hm (Fw_SPf hS) hnp
    simp only
    rw [(win_spec h1).2, del_ins hm (Fw_SPf hS), win_Fw hS]

/-! ## `|B_n| = C(2n, n)` from the 475 theorem at `t = 0` -/

theorem joinPatF_zero {n : ℕ} {w : List ℤ} : JoinPatF n 0 w ↔ FPat n (Fw n w) := by
  have hreg : ∀ i : ℤ, i ≠ 0 → reg 0 i = i := fun i hi => by
    unfold reg; rw [if_neg (by omega)]
  constructor
  · rintro ⟨i, hi, j, hjm, k, hk, hij, hjk, hi0, hj0, hk0, -, -, -, hj, he, hor⟩
    rw [Finset.mem_Icc] at hi hjm hk
    have iR : inR n i := by unfold inR; omega
    have jR : inR n j := by unfold inR; omega
    have kR : inR n k := by unfold inR; omega
    refine ⟨i, j, k, iR, kR, hij, hjk, hj, ?_, ?_⟩
    · simp only [Fw, if_pos iR, if_pos kR]; exact he
    · simp only [Fw, if_pos iR, if_pos jR]
      rcases hor with h | h
      · exact h.2
      · omega
  · rintro ⟨i, j, k, iR, kR, hij, hjk, hj, he, hl⟩
    have jR : inR n j := by unfold inR at kR ⊢; omega
    simp only [Fw, if_pos iR, if_pos jR, if_pos kR] at he hl
    unfold inR at iR jR kR
    refine ⟨i, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
      k, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hij, hjk, iR.1, jR.1, kR.1, ?_, ?_, ?_, hj, he,
      Or.inl ⟨by omega, hl⟩⟩
    · rw [hreg i iR.1, hreg j jR.1]; omega
    · rw [hreg j jR.1, hreg k kR.1]; omega
    · rw [hreg i iR.1, hreg k kR.1]; omega

theorem Bset_eq (n : ℕ) : Bset n = PaperH n 0 := by
  ext w
  simp only [Bset, PaperH, Finset.mem_filter, joinPatF_zero]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, ?_, h3⟩
    intro i hi j hj hij; simp at hi hj; omega
  · rintro ⟨h1, h2, -, h3⟩; exact ⟨h1, h2, h3⟩

theorem PCov_le (n : ℕ) (w : List ℤ) : PCov n w ≤ n + n * n + n * n := by
  unfold PCov
  have a := Finset.card_filter_le (Finset.Icc 1 n) (fun i : ℕ => Pw w i = -1)
  have b := Finset.card_filter_le ((Finset.Icc 1 n) ×ˢ (Finset.Icc 1 n))
    (fun p : ℕ × ℕ => p.1 < p.2 ∧ Pw w p.1 = Pw w p.2 + 1)
  have c := Finset.card_filter_le ((Finset.Icc 1 n) ×ˢ (Finset.Icc 1 n))
    (fun p : ℕ × ℕ => p.1 < p.2 ∧ Pw w (-(p.2:ℤ)) = Pw w p.1 + 1)
  simp only [Finset.card_product, Nat.card_Icc, Nat.add_sub_cancel] at a b c
  omega

theorem card_Bset {n : ℕ} (hn : 1 ≤ n) : (Bset n).card = (2 * n).choose n := by
  rw [Bset_eq, Finset.card_eq_sum_card_fiberwise (f := PCov n)
    (t := Finset.range (n + n * n + n * n + 1))
    (fun w _ => by simp only [Finset.coe_range, Set.mem_Iio]; have := PCov_le n w; omega)]
  simp_rw [fang_muhle_novelli_conj_7_2 hn (Nat.zero_le n), Nat.sub_zero, Nat.add_zero]
  rw [← Nat.sum_range_choose_sq]
  simp_rw [sq]
  symm
  apply Finset.sum_subset
  · intro k hk; simp only [Finset.mem_range] at hk ⊢
    nlinarith
  · intro k _ hk
    simp only [Finset.mem_range, not_lt] at hk
    rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
  
/-! ## The composition `α = (0, 1, …, 1, 2)` -/

/-- region of position `i` for `α = (0, 1, …, 1, 2)`: singletons `{i}` for `|i| ≤ n - 2`, and the
blocks `{n-1, n}`, `{-n, -(n-1)}` (tagged by `n` and `-n`) -/
def regD (n : ℕ) (i : ℤ) : ℤ :=
  if (n:ℤ) - 1 ≤ i then n else if i ≤ -((n:ℤ) - 1) then -n else i

/-- Definition 5.15 (split pattern) for `α = (0, 1, …, 1, 2)`, positions ranging over `[-n, n]` -/
def SplitPatD (n : ℕ) (w : List ℤ) : Prop :=
  ∃ i ∈ Finset.Icc (-(n:ℤ)) n, ∃ j ∈ Finset.Icc (-(n:ℤ)) n, ∃ k ∈ Finset.Icc (-(n:ℤ)) n,
    i < j ∧ j < k ∧ i ≠ 0 ∧ j ≠ 0 ∧ k ≠ 0 ∧
    regD n i ≠ regD n j ∧ regD n j ≠ regD n k ∧ regD n i ≠ regD n k ∧ 0 < j ∧
    Pw w i = succ (Pw w k) ∧ Pw w i < Pw w j

instance (n : ℕ) : DecidablePred (SplitPatD n) := fun w => by unfold SplitPatD; infer_instance

/-- `J_α = {s₀, s₁, …, s_{n-2}}`: the generators joining two different regions -/
def JsetD (n : ℕ) : Set (ℤ → ℤ) :=
  {s | s = br 1 ∨ ∃ i : ℤ, 1 ≤ i ∧ i + 1 ≤ (n:ℤ) - 1 ∧ s = swapv i (i + 1)}

/-- membership in the parabolic quotient `H_α`: no right descent at a generator of `S \ J_α` -/
def HparD (n : ℕ) (P : ℤ → ℤ) : Prop :=
  ∀ s ∈ Sset n, s ∉ JsetD n → len n P < len n (P ∘ s)

/-- `H_α(231)` for `α = (0, 1, …, 1, 2)`, as windows -/
noncomputable def PaperD (n : ℕ) : Finset (List ℤ) :=
  (Lists n n).filter (fun w => SPw n w ∧ HparD n (Fw n w) ∧ ¬ SplitPatD n w)

theorem HparD_iff {n : ℕ} (hn : 2 ≤ n) {P : ℤ → ℤ} (hP : SPf n P) :
    HparD n P ↔ P ((n:ℤ) - 1) < P n := by
  have hA : Aset n ((n:ℤ) - 1) := Or.inr ⟨by omega, by omega⟩
  have hsu : succ ((n:ℤ) - 1) = n := by unfold succ; rw [if_neg (by omega)]; ring
  have key := right_ascent (by omega) hP hA
  rw [hsu] at key
  constructor
  · intro h
    have := h _ (Sset_iff.mpr ⟨_, hA, rfl⟩) ?_
    · rw [hsu] at this; exact key.mp this
    rw [hsu]
    rintro (e | ⟨i, h1, h2, e⟩)
    · have := congrFun e ((n:ℤ) - 1)
      unfold br swapv at this; split_ifs at this <;> omega
    · have := congrFun e ((n:ℤ) - 1)
      unfold swapv at this; split_ifs at this <;> omega
  · intro h s hs hsJ
    rcases hs with e | ⟨i, h1, h2, rfl⟩
    · exact absurd (Or.inl e) hsJ
    · have hi : i = (n:ℤ) - 1 := by
        by_contra hne; exact hsJ (Or.inr ⟨i, h1, by omega, rfl⟩)
      subst hi
      have : ((n:ℤ) - 1 + 1) = n := by ring
      rw [this]; exact key.mpr h

/-- Step 1: under the ascent at `n - 1`, split patterns are exactly the fine patterns -/
theorem splitPatD_iff {n : ℕ} (hn : 2 ≤ n) {w : List ℤ} (hasc : Fw n w ((n:ℤ) - 1) < Fw n w n) :
    SplitPatD n w ↔ FPat n (Fw n w) := by
  have hFw : ∀ i : ℤ, inR n i → Fw n w i = Pw w i := fun i hi => by simp only [Fw, if_pos hi]
  have nR : inR n n := by unfold inR; omega
  have n1R : inR n ((n:ℤ) - 1) := by unfold inR; omega
  rw [hFw _ nR, hFw _ n1R] at hasc
  constructor
  · rintro ⟨i, hi, j, hjm, k, hk, hij, hjk, hi0, hj0, hk0, -, -, -, hj, he, hl⟩
    rw [Finset.mem_Icc] at hi hjm hk
    have iR : inR n i := by unfold inR; omega
    have jR : inR n j := by unfold inR; omega
    have kR : inR n k := by unfold inR; omega
    exact ⟨i, j, k, iR, kR, hij, hjk, hj, by rw [hFw _ iR, hFw _ kR]; exact he,
      by rw [hFw _ iR, hFw _ jR]; exact hl⟩
  · rintro ⟨i, j, k, iR, kR, hij, hjk, hj, he, hl⟩
    have jR : inR n j := by unfold inR at kR ⊢; omega
    rw [hFw _ iR, hFw _ kR] at he
    rw [hFw _ iR, hFw _ jR] at hl
    unfold inR at iR jR kR
    -- the only same-region case is `j = n - 1`, `k = n`, excluded by the ascent
    have hjk' : ¬ (j = (n:ℤ) - 1 ∧ k = n) := by
      rintro ⟨rfl, rfl⟩
      have : Pw w n < succ (Pw w n) := by unfold succ; split_ifs <;> omega
      omega
    refine ⟨i, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
      k, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hij, hjk, iR.1, jR.1, kR.1, ?_, ?_, ?_, hj, he, hl⟩
    all_goals (unfold regD; split_ifs <;> omega)

theorem PaperD_eq {n : ℕ} (hn : 2 ≤ n) :
    PaperD n = (Bset n).filter (fun w => ¬ Fw n w n < Fw n w ((n:ℤ) - 1)) := by
  ext w
  simp only [PaperD, Bset, Finset.mem_filter]
  constructor
  · rintro ⟨hL, hS, hH, hN⟩
    have hasc := (HparD_iff hn (Fw_SPf hS)).mp hH
    exact ⟨⟨hL, hS, fun h => hN ((splitPatD_iff hn hasc).mpr h)⟩, by omega⟩
  · rintro ⟨⟨hL, hS, hN⟩, hd⟩
    have hne : Fw n w ((n:ℤ) - 1) ≠ Fw n w n := fun e =>
      absurd ((Fw_SPf hS).inj _ _ (by unfold inR; omega) (by unfold inR; omega) e) (by omega)
    have hasc : Fw n w ((n:ℤ) - 1) < Fw n w n := by omega
    exact ⟨hL, hS, (HparD_iff hn (Fw_SPf hS)).mpr hasc, fun h => hN ((splitPatD_iff hn hasc).mp h)⟩

/-- **Fang–Mühle–Novelli, end of Section 7**: `|H_{(0,1,…,1,2)}(231)| = C(2n,n) - C(2n-2,n-1)` -/
theorem card_PaperD {n : ℕ} (hn : 2 ≤ n) :
    (PaperD n).card = (2 * n).choose n - (2 * (n - 1)).choose (n - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm : 1 ≤ m := by omega
  rw [PaperD_eq hn, Finset.filter_not, Finset.card_sdiff_of_subset (Finset.filter_subset _ _)]
  have e : ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) := by push_cast; ring
  have e2 : ((m + 1 : ℕ) : ℤ) = (m : ℤ) + 1 := by push_cast; ring
  rw [e, e2]
  rw [card_descents hm, card_Bset (by omega), card_Bset hm]
  simp

/-- the type-D Catalan form: `n · |H_α(231)| = (3n - 2) · C(2n-2, n-1)` -/
theorem fang_muhle_novelli_type_D_catalan {n : ℕ} (hn : 2 ≤ n) :
    n * (PaperD n).card = (3 * n - 2) * (2 * (n - 1)).choose (n - 1) := by
  rw [card_PaperD hn]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h := Nat.succ_mul_centralBinom_succ m
  simp only [Nat.centralBinom_eq_two_mul_choose] at h
  simp only [Nat.add_sub_cancel]
  have hle : (2 * m).choose m ≤ (2 * (m + 1)).choose (m + 1) := by
    have : (m + 1) * (2 * m).choose m ≤ (m + 1) * (2 * (m + 1)).choose (m + 1) := by
      rw [h]; nlinarith
    exact Nat.le_of_mul_le_mul_left this (by omega)
  rw [Nat.mul_sub, h]
  zify [hle, (by nlinarith : (m + 1) * (2 * m).choose m ≤ 2 * (2 * m + 1) * (2 * m).choose m),
    (by omega : 2 ≤ 3 * (m + 1))]
  ring

end TB
