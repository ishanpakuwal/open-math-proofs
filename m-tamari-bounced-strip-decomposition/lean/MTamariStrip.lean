import Mathlib

open Classical

namespace MT

/-- 0-indexed step sequence of an m-Dyck path with n north steps, padded by 0. -/
structure IsPath (m n : ℕ) (u : ℕ → ℕ) : Prop where
  mono : ∀ a b, a ≤ b → b < n → u a ≤ u b
  bound : ∀ k, k < n → u k ≤ m * k
  pad : ∀ k, n ≤ k → u k = 0

def ok (m : ℕ) (u : ℕ → ℕ) (c k l : ℕ) : Prop :=
  ∀ l', k < l' → l' ≤ l → u l' + m * k + c < u k + m * l'

noncomputable def T (m n : ℕ) (u : ℕ → ℕ) (c k : ℕ) : ℕ :=
  Nat.findGreatest (fun l => ok m u c k l) (n - 1)

variable {m n : ℕ} {u : ℕ → ℕ} {c k l : ℕ}

lemma ok_self : ok m u c k k := fun l' h1 h2 => absurd h2 (by omega)

lemma T_le : T m n u c k ≤ n - 1 := Nat.findGreatest_le _

lemma le_T (hk : k < n) : k ≤ T m n u c k := Nat.le_findGreatest (by omega) ok_self

lemma ok_T (hk : k < n) : ok m u c k (T m n u c k) :=
  Nat.findGreatest_spec (P := fun l => ok m u c k l) (m := k) (by omega) ok_self

lemma T_ge (hl : l < n) (h : ok m u c k l) : l ≤ T m n u c k := Nat.le_findGreatest (by omega) h

lemma T_lt (hk : k < n) : T m n u c k < n := by have := @T_le m n u c k; omega

lemma T_fail (hk : k < n) (h : T m n u c k + 1 < n) :
    u k + m * (T m n u c k + 1) ≤ u (T m n u c k + 1) + m * k + c := by
  by_contra hc
  have hok : ok m u c k (T m n u c k + 1) := by
    intro l' a b
    rcases Nat.lt_or_ge l' (T m n u c k + 1) with h' | h'
    · exact ok_T hk l' a (by omega)
    · have : l' = T m n u c k + 1 := by omega
      subst this; omega
  have := T_ge h hok; omega

/-- T is characterised by ok at T and failure right after it. -/
lemma T_eq_of (hk : k < n) (hl : l < n) (hkl : k ≤ l) (hok : ok m u c k l)
    (hf : l + 1 < n → u k + m * (l + 1) ≤ u (l + 1) + m * k + c) : T m n u c k = l := by
  apply le_antisymm _ (T_ge hl hok)
  by_contra h
  push Not at h
  have := ok_T (c := c) (u := u) (m := m) hk (l + 1) (by omega) (by omega)
  have := hf (by have := @T_lt m n u c k hk; omega)
  omega

lemma laminar (hk : k < n) (hkl : k < l) (hlT : l ≤ T m n u c k) (c' : ℕ) :
    T m n u c' l ≤ T m n u c k := by
  by_contra hc
  push Not at hc
  have hl : l < n := lt_of_le_of_lt hlT (T_lt hk)
  have h2 := T_lt (m := m) (u := u) (c := c') hl
  have hfail := T_fail (m := m) (u := u) (c := c) hk (by omega)
  have h1 := ok_T (m := m) (u := u) (c := c') hl (T m n u c k + 1) (by omega) (by omega)
  have h3 := ok_T (m := m) (u := u) (c := c) hk l hkl hlT
  nlinarith

lemma T_anti (hk : k < n) {c' : ℕ} (hc : c ≤ c') : T m n u c' k ≤ T m n u c k :=
  T_ge (T_lt hk) (fun l' a b => by have := ok_T (m := m) (u := u) (c := c') hk l' a b; omega)

/-- relation (17), 0-indexed: rotation at block i with primitive subsequence i..K. -/
def Cover (m n : ℕ) (u w : ℕ → ℕ) : Prop :=
  ∃ i K, 1 ≤ i ∧ i ≤ K ∧ K < n ∧ u (i - 1) < u i ∧
    (∀ j, i < j → j ≤ K → (u j : ℤ) - u i < m * ((j : ℤ) - i)) ∧
    (K + 1 = n ∨ (m : ℤ) * ((K : ℤ) + 1 - i) ≤ (u (K + 1) : ℤ) - u i) ∧
    ∀ j, w j = if i ≤ j ∧ j ≤ K then u j - 1 else u j

def Tle (m n : ℕ) (u v : ℕ → ℕ) : Prop := ∀ c < m, ∀ k < n, T m n u c k ≤ T m n v c k

lemma cover_K {w : ℕ → ℕ} (hu : IsPath m n u) {i K : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ K) (h3 : K < n)
    (h5 : ∀ j, i < j → j ≤ K → (u j : ℤ) - u i < m * ((j : ℤ) - i))
    (h6 : K + 1 = n ∨ (m : ℤ) * ((K : ℤ) + 1 - i) ≤ (u (K + 1) : ℤ) - u i) :
    T m n u 0 i = K := by
  apply T_eq_of (by omega) h3 h2
  · intro l' a b
    have := h5 l' a b
    have e : ((l' : ℤ) - i) = ((l' - i : ℕ) : ℤ) := by push_cast [show i ≤ l' by omega]; ring
    rw [e] at this
    have : u l' < u i + m * (l' - i) := by exact_mod_cast (by linarith : (u l' : ℤ) < u i + m * ((l' - i : ℕ) : ℤ))
    have : m * l' = m * i + m * (l' - i) := by rw [← mul_add]; congr 1; omega
    omega
  · intro hK
    rcases h6 with h6 | h6
    · omega
    · have e : ((K : ℤ) + 1 - i) = ((K + 1 - i : ℕ) : ℤ) := by push_cast [show i ≤ K + 1 by omega]; ring
      rw [e] at h6
      have : u i + m * (K + 1 - i) ≤ u (K + 1) := by exact_mod_cast (by linarith : (u i : ℤ) + m * ((K + 1 - i : ℕ) : ℤ) ≤ u (K+1))
      have : m * (K + 1) = m * i + m * (K + 1 - i) := by rw [← mul_add]; congr 1; omega
      omega


lemma T_le_of (hk : k < n) {X : ℕ} (hkX : k ≤ X)
    (hX : X + 1 < n → u k + m * (X + 1) ≤ u (X + 1) + m * k + c) : T m n u c k ≤ X := by
  by_contra h
  push Not at h
  have h1 := ok_T (m := m) (u := u) (c := c) hk (X + 1) (by omega) (by omega)
  have h2 := hX (by have := @T_lt m n u c k hk; omega)
  omega

section cover
variable {w : ℕ → ℕ} {i K : ℕ}

lemma cover_path (hu : IsPath m n u) (h1 : 1 ≤ i) (h3 : K < n) (h4 : u (i - 1) < u i)
    (hw : ∀ j, w j = if i ≤ j ∧ j ≤ K then u j - 1 else u j) : IsPath m n w := by
  refine ⟨fun a b hab hb => ?_, fun k hk => ?_, fun k hk => ?_⟩
  · rw [hw a, hw b]
    have hab' := hu.mono a b hab hb
    split_ifs with ha hb'
    · omega
    · omega
    · have := hu.mono a (i - 1) (by omega) (by omega)
      have := hu.mono i b (by omega) hb
      omega
    · omega
  · rw [hw k]; have := hu.bound k hk; split_ifs <;> omega
  · rw [hw k, if_neg (by omega)]; exact hu.pad k hk

variable (hu : IsPath m n u) (h1 : 1 ≤ i) (h2 : i ≤ K) (h3 : K < n) (h4 : u (i - 1) < u i)
  (hK : T m n u 0 i = K)
  (hw : ∀ j, w j = if i ≤ j ∧ j ≤ K then u j - 1 else u j)
include hu h1 h2 h3 h4 hK hw

lemma ui_pos {j : ℕ} (hj : i ≤ j) (hjn : j < n) : 1 ≤ u j := by
  have := hu.mono i j hj hjn; omega

lemma T_in_le (hk1 : i ≤ k) (hk2 : k ≤ K) : T m n u c k ≤ K := by
  rcases eq_or_lt_of_le hk1 with h | h
  · subst h; rw [← hK]; exact T_anti (by omega) (Nat.zero_le _)
  · rw [← hK]; exact laminar (by omega) h (by omega) c

lemma cover_fwd (hk : k < n) : T m n u c k ≤ T m n w c k := by
  apply T_ge (T_lt hk)
  intro l' a b
  have hu' := ok_T (m := m) (u := u) (c := c) hk l' a b
  rw [hw l', hw k]
  have hl'n : l' < n := lt_of_le_of_lt b (T_lt hk)
  split_ifs with hA hB hB
  · have := ui_pos hu h1 h2 h3 h4 hK hw hA.1 hl'n
    have := ui_pos hu h1 h2 h3 h4 hK hw hB.1 hk
    omega
  · omega
  · have := T_in_le hu h1 h2 h3 h4 hK hw (c := c) hB.1 hB.2
    omega
  · omega

/-- after a cover, T can only grow at an entry that closes right before block i with equality -/
lemma cover_T_le (hk : k < n) :
    T m n w c k ≤ T m n u c k ∨
      (k < i ∧ T m n u c k = i - 1 ∧ u k + m * i = u i + m * k + c) := by
  by_cases hex : k < i ∧ T m n u c k = i - 1 ∧ u k + m * i = u i + m * k + c
  · exact Or.inr hex
  left
  apply T_le_of hk (le_T hk)
  intro hs
  have hf := T_fail (m := m) (u := u) (c := c) hk hs
  set s := T m n u c k with hsdef
  rw [hw k, hw (s + 1)]
  split_ifs with hA hB hB
  · have := ui_pos hu h1 h2 h3 h4 hK hw hA.1 hk; omega
  · have := ui_pos hu h1 h2 h3 h4 hK hw hA.1 hk; omega
  · -- k < i or k > K, s+1 in [i, K]
    have hki : k < i := by
      by_contra hc
      have := le_T (m := m) (u := u) (c := c) hk
      omega
    rcases eq_or_lt_of_le hB.1 with he | he
    · have hs' : s = i - 1 := by omega
      have : u k + m * i ≠ u i + m * k + c := fun h => hex ⟨hki, hs', h⟩
      rw [he] at this
      omega
    · have := laminar (m := m) (u := u) (c := c) hk hki (by omega) 0
      rw [hK] at this
      omega
  · omega

end cover

lemma back {v : ℕ → ℕ} (hu : IsPath m n u) (hv : IsPath m n v) (hle : Tle m n u v)
    (hc : c < m) (hk : k < n) (hlt : T m n u c k < T m n v c k)
    (hmin : ∀ k2 c2, c2 < m → k2 < n → (k2 < k ∨ (k2 = k ∧ c2 < c)) →
      T m n u c2 k2 = T m n v c2 k2) :
    ∃ w, Cover m n u w ∧ IsPath m n w ∧ Tle m n w v ∧ (∀ j, w j ≤ u j) ∧ ∃ j < n, w j < u j := by
  set t := T m n u c k with htdef
  have htv : T m n v c k < n := T_lt hk
  have hi : t + 1 < n := by omega
  have hkt : k ≤ t := le_T hk
  have hok := ok_T (m := m) (u := u) (c := c) hk
  rw [← htdef] at hok
  have hfail := T_fail (m := m) (u := u) (c := c) hk hi
  rw [← htdef] at hfail
  have hE : u k + m * (t + 1) = u (t + 1) + m * k + c := by
    by_contra hne
    have hst : u k + m * (t + 1) < u (t + 1) + m * k + c := by omega
    rcases Nat.eq_zero_or_pos c with hc0 | hc0
    · subst hc0
      have hb := hu.bound (t + 1) hi
      have hkm : u k < m * k := by omega
      have hk1 : 1 ≤ k := by
        rcases Nat.eq_zero_or_pos k with h | h
        · subst h; simp at hkm
        · exact h
      have hC0 : m * 0 + u k + 1 ≤ m * k + u 0 := by simp; omega
      set k2 := Nat.findGreatest (fun j => m * j + u k + 1 ≤ m * k + u j) (k - 1) with hk2def
      have hk2C : m * k2 + u k + 1 ≤ m * k + u k2 :=
        Nat.findGreatest_spec (P := fun j => m * j + u k + 1 ≤ m * k + u j) (Nat.zero_le _) hC0
      have hk2le : k2 ≤ k - 1 := Nat.findGreatest_le _
      have hnot : ∀ j, k2 < j → j ≤ k - 1 → ¬ (m * j + u k + 1 ≤ m * k + u j) :=
        fun j a b => Nat.findGreatest_is_greatest (P := fun j => m * j + u k + 1 ≤ m * k + u j) (n := k - 1) a b
      set c2 := m * k + u k2 - m * k2 - u k - 1 with hc2def
      have hc2 : c2 < m := by
        rcases Nat.lt_or_ge (k2 + 1) k with h | h
        · have := hnot (k2 + 1) (by omega) (by omega)
          have := hu.mono k2 (k2 + 1) (by omega) (by omega)
          have : m * (k2 + 1) = m * k2 + m := by ring
          omega
        · have := hu.mono k2 k (by omega) hk
          have : m * k = m * k2 + m := by rw [show k = k2 + 1 by omega]; ring
          omega
      have hT2 : T m n u c2 k2 = t := by
        apply T_eq_of (by omega) (by omega) (by omega)
        · intro l' a b
          rcases Nat.lt_trichotomy l' k with h | h | h
          · have := hnot l' a (by omega); omega
          · subst h; omega
          · have := hok l' h b; omega
        · intro _; omega
      have hv2 := hmin k2 c2 hc2 (by omega) (Or.inl (by omega))
      rw [hT2] at hv2
      have := laminar (m := m) (u := v) (c := c2) (n := n) (k := k2) (l := k) (by omega) (by omega)
        (by omega) 0
      omega
    · have hT1 : T m n u (c - 1) k = t := by
        apply T_eq_of hk (by omega) hkt
        · intro l' a b; have := hok l' a b; omega
        · intro _; omega
      have hv1 := hmin k (c - 1) (by omega) hk (Or.inr ⟨rfl, by omega⟩)
      have := T_anti (m := m) (u := v) (n := n) (k := k) hk (show c - 1 ≤ c by omega)
      omega
  have hui : u t < u (t + 1) := by
    rcases eq_or_lt_of_le hkt with h | h
    · rw [← h] at hE ⊢
      have : m * (k + 1) = m * k + m := by ring
      omega
    · have := hok t h le_rfl
      have : m * (t + 1) = m * t + m := by ring
      omega
  set i := t + 1 with hidef
  set K := T m n u 0 i with hKdef
  have hiK : i ≤ K := le_T hi
  have hKn : K < n := T_lt hi
  set w : ℕ → ℕ := fun j => if i ≤ j ∧ j ≤ K then u j - 1 else u j with hwdef
  have hw : ∀ j, w j = if i ≤ j ∧ j ≤ K then u j - 1 else u j := fun j => rfl
  have h4 : u (i - 1) < u i := by simpa [hidef] using hui
  have hwp : IsPath m n w := cover_path hu (by omega) hKn h4 hw
  refine ⟨w, ⟨i, K, by omega, hiK, hKn, h4, ?_, ?_, hw⟩, hwp, ?_, ?_, ⟨i, hi, ?_⟩⟩
  · intro j a b
    have h := ok_T (m := m) (u := u) (c := 0) hi j a b
    try rw [← hKdef] at h
    have h' : ((u j + m * i + 0 : ℕ) : ℤ) < ((u i + m * j : ℕ) : ℤ) := by exact_mod_cast h
    push_cast at h'
    rw [mul_sub]; linarith
  · by_cases hK1 : K + 1 = n
    · exact Or.inl hK1
    · right
      have h := T_fail (m := m) (u := u) (c := 0) hi (by omega)
      try rw [← hKdef] at h
      have h' : ((u i + m * (K + 1) : ℕ) : ℤ) ≤ ((u (K + 1) + m * i + 0 : ℕ) : ℤ) := by
        exact_mod_cast h
      push_cast at h'
      rw [mul_sub, mul_add]; linarith
  · intro c' hc' k' hk'
    rcases cover_T_le hu (by omega) hiK hKn h4 hKdef.symm hw (c := c') hk' with h | ⟨hki, hs, hE'⟩
    · exact le_trans h (hle c' hc' k' hk')
    · -- uniqueness: (c', k') = (c, k)
      have hs' : T m n u c' k' = t := by omega
      have hkk : k' = k := by
        rcases Nat.lt_trichotomy k' k with h | h | h
        · exfalso
          have h5 := ok_T (m := m) (u := u) (c := c') hk' k h (by omega)
          omega
        · exact h
        · exfalso
          have h5 := hok k' h (by omega)
          omega
      subst hkk
      have hcc : c' = c := by omega
      subst hcc
      have h6 : T m n w c' k' ≤ K := by
        apply T_le_of hk' (by omega)
        intro hK1
        have h := T_fail (m := m) (u := u) (c := 0) hi hK1
        try rw [← hKdef] at h
        rw [hw k', hw (K + 1), if_neg (by omega), if_neg (by omega)]
        omega
      have h7 : K ≤ T m n v 0 i := hle 0 (by omega) i hi
      have h8 := laminar (m := m) (u := v) (c := c') (n := n) (k := k') (l := i) hk' (by omega)
        (by omega) 0
      omega
  · intro j; rw [hw j]; split_ifs <;> omega
  · rw [hw i, if_pos ⟨le_rfl, hiK⟩]
    have := ui_pos hu (by omega) hiK hKn h4 hKdef.symm hw le_rfl hi
    omega


lemma inj_aux {v : ℕ → ℕ} (hu : IsPath m n u) (hv : IsPath m n v) (hl : l < n)
    (hag : ∀ j < l, u j = v j) (hlt : u l < v l) : ∃ c < m, ∃ k < n, T m n u c k ≠ T m n v c k := by
  have hl1 : 1 ≤ l := by
    rcases Nat.eq_zero_or_pos l with h | h
    · subst h; have := hv.bound 0 hl; simp at this; omega
    · exact h
  have hC0 : m * 0 + v l ≤ m * l + u 0 := by simp; exact le_trans (hv.bound l hl) (by omega)
  set k2 := Nat.findGreatest (fun j => m * j + v l ≤ m * l + u j) (l - 1) with hk2def
  have hk2C : m * k2 + v l ≤ m * l + u k2 :=
    Nat.findGreatest_spec (P := fun j => m * j + v l ≤ m * l + u j) (Nat.zero_le _) hC0
  have hk2le : k2 ≤ l - 1 := Nat.findGreatest_le _
  have hnot : ∀ j, k2 < j → j ≤ l - 1 → ¬ (m * j + v l ≤ m * l + u j) :=
    fun j a b => Nat.findGreatest_is_greatest (P := fun j => m * j + v l ≤ m * l + u j) (n := l - 1) a b
  set c2 := m * l + u k2 - m * k2 - v l with hc2def
  have hc2 : c2 < m := by
    rcases Nat.lt_or_ge (k2 + 1) l with h | h
    · have := hnot (k2 + 1) (by omega) (by omega)
      have := hu.mono k2 (k2 + 1) (by omega) (by omega)
      have : m * (k2 + 1) = m * k2 + m := by ring
      omega
    · have := hu.mono k2 l (by omega) hl
      have : m * l = m * k2 + m := by rw [show l = k2 + 1 by omega]; ring
      omega
  refine ⟨c2, hc2, k2, by omega, ?_⟩
  have hTv : T m n v c2 k2 = l - 1 := by
    apply T_eq_of (by omega) (by omega) (by omega)
    · intro l' a b
      have := hnot l' a b
      rw [← hag l' (by omega), ← hag k2 (by omega)]
      omega
    · intro _
      rw [show l - 1 + 1 = l by omega, ← hag k2 (by omega)]
      omega
  have hTu : l ≤ T m n u c2 k2 := by
    apply T_ge hl
    intro l' a b
    rcases Nat.lt_or_ge l' l with h | h
    · have := hnot l' a (by omega); omega
    · have : l' = l := by omega
      subst this; omega
  omega

lemma inj {v : ℕ → ℕ} (hu : IsPath m n u) (hv : IsPath m n v)
    (h : ∀ c < m, ∀ k < n, T m n u c k = T m n v c k) : u = v := by
  by_contra hne
  have hex : ∃ j, u j ≠ v j := by
    by_contra hh; push Not at hh; exact hne (funext hh)
  let j := Nat.find hex
  have hj : u j ≠ v j := Nat.find_spec hex
  have hjm : ∀ i < j, u i = v i := fun i hi => by
    have := Nat.find_min hex hi; push Not at this; exact this
  have hjn : j < n := by
    by_contra hc; push Not at hc; exact hj (by rw [hu.pad j hc, hv.pad j hc])
  rcases Nat.lt_or_gt_of_ne hj with hlt | hlt
  · obtain ⟨c, hc, k, hk, hne⟩ := inj_aux hu hv hjn hjm hlt
    exact hne (h c hc k hk)
  · obtain ⟨c, hc, k, hk, hne⟩ := inj_aux hv hu hjn (fun i hi => (hjm i hi).symm) hlt
    exact hne (h c hc k hk).symm

lemma cover_isPath {w : ℕ → ℕ} (hu : IsPath m n u) (h : Cover m n u w) : IsPath m n w := by
  obtain ⟨i, K, h1, h2, h3, h4, -, -, hw⟩ := h
  exact cover_path hu h1 h3 h4 hw

lemma cover_Tle {w : ℕ → ℕ} (hu : IsPath m n u) (h : Cover m n u w) : Tle m n u w := by
  obtain ⟨i, K, h1, h2, h3, h4, h5, h6, hw⟩ := h
  have hK := cover_K (w := w) hu h1 h2 h3 h5 h6
  intro c _ k hk
  exact cover_fwd hu h1 h2 h3 h4 hK hw hk

lemma rtg_path {v : ℕ → ℕ} (h : Relation.ReflTransGen (Cover m n) u v) (hu : IsPath m n u) :
    IsPath m n v := by
  induction h with
  | refl => exact hu
  | tail _ hbc ih => exact cover_isPath ih hbc

lemma rot_to_Tle {v : ℕ → ℕ} (h : Relation.ReflTransGen (Cover m n) u v) (hu : IsPath m n u) :
    Tle m n u v := by
  induction h with
  | refl => intro c _ k _; exact le_rfl
  | tail hab hbc ih =>
    intro c hc k hk
    exact le_trans (ih c hc k hk) (cover_Tle (rtg_path hab hu) hbc c hc k hk)

lemma Tle_to_rot {v : ℕ → ℕ} (hv : IsPath m n v) :
    ∀ s, ∀ u, (∑ j ∈ Finset.range n, u j) = s → IsPath m n u → Tle m n u v →
      Relation.ReflTransGen (Cover m n) u v := by
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
  intro u hs hu hle
  by_cases heq : u = v
  · subst heq; exact Relation.ReflTransGen.refl
  have hstrict : ∃ N, ∃ k c, c < m ∧ k < n ∧ k * m + c = N ∧ T m n u c k < T m n v c k := by
    by_contra hh
    push Not at hh
    apply heq
    apply inj hu hv
    intro c hc k hk
    exact le_antisymm (hle c hc k hk) (hh _ k c hc hk rfl)
  let N := Nat.find hstrict
  obtain ⟨k, c, hc, hk, hN, hlt⟩ := Nat.find_spec hstrict
  have hmin : ∀ k2 c2, c2 < m → k2 < n → (k2 < k ∨ (k2 = k ∧ c2 < c)) →
      T m n u c2 k2 = T m n v c2 k2 := by
    intro k2 c2 hc2 hk2 hlex
    apply le_antisymm (hle c2 hc2 k2 hk2)
    by_contra hh
    push Not at hh
    have hlt2 : k2 * m + c2 < Nat.find hstrict := by
      rw [← hN]
      rcases hlex with h | ⟨rfl, h⟩
      · have : (k2 + 1) * m ≤ k * m := Nat.mul_le_mul_right _ (by omega)
        have : (k2 + 1) * m = k2 * m + m := by ring
        omega
      · omega
    exact Nat.find_min hstrict hlt2 ⟨k2, c2, hc2, hk2, rfl, hh⟩
  obtain ⟨w, hcov, hw, hwle, hwu, j, hj, hjlt⟩ := back hu hv hle hc hk hlt hmin
  have hsum : (∑ j ∈ Finset.range n, w j) < s := by
    rw [← hs]
    exact Finset.sum_lt_sum (fun i _ => hwu i) ⟨j, Finset.mem_range.2 hj, hjlt⟩
  exact Relation.ReflTransGen.head hcov (ih _ hsum w rfl hw hwle)

/-- Theorem A: the rotation order (transitive-reflexive closure of (17)) is the bracket order. -/
theorem rot_iff {v : ℕ → ℕ} (hu : IsPath m n u) (hv : IsPath m n v) :
    Relation.ReflTransGen (Cover m n) u v ↔ Tle m n u v :=
  ⟨fun h => rot_to_Tle h hu, fun h => Tle_to_rot hv _ u rfl hu h⟩


/-! ## Part B: Dyck paths (m = 1), realizability, strips -/

lemma card_filter_ge {P : ℕ → Prop} [DecidablePred P] (n : ℕ) (hP : ∀ a b, a ≤ b → b < n → P b → P a)
    {N : ℕ} (hN : 1 ≤ N) :
    N ≤ ((Finset.range n).filter P).card ↔ N ≤ n ∧ P (N - 1) := by
  constructor
  · intro h
    refine ⟨le_trans h (by simpa using Finset.card_filter_le (Finset.range n) P), ?_⟩
    by_contra hc
    have hsub : (Finset.range n).filter P ⊆ Finset.range (N - 1) := by
      intro y hy
      simp only [Finset.mem_filter, Finset.mem_range] at hy ⊢
      by_contra hy'
      exact hc (hP _ _ (by omega) hy.1 hy.2)
    have := Finset.card_le_card hsub
    simp at this; omega
  · rintro ⟨h1, h2⟩
    have hsub : Finset.range N ⊆ (Finset.range n).filter P := by
      intro y hy
      simp only [Finset.mem_filter, Finset.mem_range] at hy ⊢
      exact ⟨by omega, hP _ _ (by omega) (by omega) h2⟩
    simpa using Finset.card_le_card hsub

/-- the Dyck path whose bracket (first-return) vector is f -/
noncomputable def realize (n : ℕ) (f : ℕ → ℕ) : ℕ → ℕ :=
  fun k => if k < n then ((Finset.range k).filter (fun j => f j < k)).card else 0

def Laminar (n : ℕ) (f : ℕ → ℕ) : Prop :=
  (∀ k < n, k ≤ f k ∧ f k < n) ∧ ∀ k l, k < n → k < l → l ≤ f k → f l ≤ f k

lemma realize_path {f : ℕ → ℕ} : IsPath 1 n (realize n f) := by
  refine ⟨fun a b hab hb => ?_, fun k hk => ?_, fun k hk => ?_⟩
  · simp only [realize, if_pos hb, if_pos (lt_of_le_of_lt hab hb)]
    apply Finset.card_le_card
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢
    omega
  · simp only [realize, if_pos hk, one_mul]
    simpa using Finset.card_filter_le (Finset.range k) _
  · simp [realize, show ¬ k < n by omega]

lemma realize_T {f : ℕ → ℕ} (hf : Laminar n f) {k : ℕ} (hk : k < n) :
    T 1 n (realize n f) 0 k = f k := by
  obtain ⟨hf1, hf2⟩ := hf
  have hk1 := hf1 k hk
  apply T_eq_of hk hk1.2 hk1.1
  · intro l' a b
    have hl' : l' < n := by omega
    simp only [realize, if_pos hl', if_pos hk, one_mul, add_zero]
    have hsub : (Finset.range l').filter (fun j => f j < l') ⊆
        (Finset.range k).filter (fun j => f j < k) ∪ Finset.Ioo k l' := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_Ioo] at hj ⊢
      rcases Nat.lt_trichotomy j k with h | h | h
      · left
        refine ⟨h, ?_⟩
        by_contra hc
        have := hf2 j k (by omega) h (by omega)
        omega
      · subst h; omega
      · right; omega
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_union_le ((Finset.range k).filter (fun j => f j < k)) (Finset.Ioo k l')
    simp only [Nat.card_Ioo] at h2
    omega
  · intro hfk
    simp only [realize, if_pos hfk, if_pos hk, one_mul, add_zero]
    have hdisj : Disjoint ((Finset.range k).filter (fun j => f j < k)) (Finset.Icc k (f k)) := by
      rw [Finset.disjoint_left]
      intro j hj hj'
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc] at hj hj'
      omega
    have hsub : (Finset.range k).filter (fun j => f j < k) ∪ Finset.Icc k (f k) ⊆
        (Finset.range (f k + 1)).filter (fun j => f j < f k + 1) := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_Icc] at hj ⊢
      rcases hj with hj | hj
      · omega
      · rcases eq_or_lt_of_le hj.1 with h | h
        · subst h; omega
        · have := hf2 k j hk h hj.2; omega
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj, Nat.card_Icc] at h1
    omega


/-- brackets of a single m-path give laminar choice vectors -/
lemma choice_laminar {p : ℕ → ℕ} (σ : ℕ → ℕ) : Laminar n (fun k => T m n p (σ k) k) :=
  ⟨fun k hk => ⟨le_T hk, T_lt hk⟩, fun k l hk hkl hl => laminar hk hkl hl (σ l)⟩


/-- height of the x-th east step (0-indexed): number of north steps before it -/
noncomputable def height (n : ℕ) (u : ℕ → ℕ) (x : ℕ) : ℕ := ((Finset.range n).filter (fun j => u j ≤ x)).card

/-- strip decomposition: the r-th strip (0 ≤ r < m) takes the heights h_r, h_{r+m}, …; its step
sequence is read off from these heights. -/
noncomputable def strip (m n : ℕ) (u : ℕ → ℕ) (r : ℕ) : ℕ → ℕ :=
  fun k => if k < n then ((Finset.range n).filter (fun y => height n u (r + m * y) ≤ k)).card else 0

lemma height_le_iff (hu : IsPath m n u) (hk : k < n) (x : ℕ) : height n u x ≤ k ↔ x < u k := by
  have h := card_filter_ge (P := fun j => u j ≤ x) n
    (fun a b hab hb h => le_trans (hu.mono a b hab hb) h) (N := k + 1) (by omega)
  simp only [height]
  constructor
  · intro h1; by_contra h2; push Not at h2
    have := h.2 ⟨by omega, by simpa using h2⟩; omega
  · intro h1; by_contra h2; push Not at h2
    have := (h.1 (by omega)).2; simp at this; omega

lemma strip_eq (hu : IsPath m n u) (r : ℕ) (hk : k < n) :
    strip m n u r k = ((Finset.range n).filter (fun y => r + m * y < u k)).card := by
  simp only [strip, if_pos hk]
  congr 1
  apply Finset.filter_congr
  intro y _
  exact height_le_iff hu hk _

lemma strip_path (hu : IsPath m n u) (hm : 1 ≤ m) (r : ℕ) : IsPath 1 n (strip m n u r) := by
  refine ⟨fun a b hab hb => ?_, fun k hk => ?_, fun k hk => ?_⟩
  · rw [strip_eq hu r hb, strip_eq hu r (by omega)]
    apply Finset.card_le_card
    intro y hy
    simp only [Finset.mem_filter, Finset.mem_range] at hy ⊢
    exact ⟨hy.1, lt_of_lt_of_le hy.2 (hu.mono a b hab hb)⟩
  · rw [strip_eq hu r hk, one_mul]
    have hsub : (Finset.range n).filter (fun y => r + m * y < u k) ⊆ Finset.range k := by
      intro y hy
      simp only [Finset.mem_filter, Finset.mem_range] at hy ⊢
      have := hu.bound k hk
      by_contra hc; push Not at hc
      have : m * k ≤ m * y := Nat.mul_le_mul_left _ hc
      omega
    simpa using Finset.card_le_card hsub
  · simp [strip, show ¬ k < n by omega]

/-- the m-path entry matched by strip r at block k -/
noncomputable def cidx (m n : ℕ) (u : ℕ → ℕ) (r k : ℕ) : ℕ := u k + m - 1 - (r + m * strip m n u r k)

lemma strip_facts (hu : IsPath m n u) (hm : 1 ≤ m) {r : ℕ} (hr : r < m) (hk : k < n) :
    strip m n u r k ≤ k ∧ u k ≤ r + m * strip m n u r k ∧ r + m * strip m n u r k < u k + m := by
  have hle : strip m n u r k ≤ k := by
    have := (strip_path hu hm r).bound k hk; simpa using this
  set a := strip m n u r k with hadef
  have hP : ∀ a b, a ≤ b → b < n → r + m * b < u k → r + m * a < u k :=
    fun a b hab _ h => lt_of_le_of_lt (by have := Nat.mul_le_mul_left m hab; omega) h
  have ha : a = ((Finset.range n).filter (fun y => r + m * y < u k)).card := strip_eq hu r hk
  refine ⟨hle, ?_, ?_⟩
  · by_contra hc; push Not at hc
    have h := (card_filter_ge (P := fun y => r + m * y < u k) n hP (N := a + 1) (by omega)).2
      ⟨by omega, by simpa using hc⟩
    omega
  · rcases Nat.eq_zero_or_pos a with h0 | h0
    · rw [h0]; omega
    · have h := (card_filter_ge (P := fun y => r + m * y < u k) n hP (N := a) h0).1 (by omega)
      have h' : r + m * (a - 1) < u k := h.2
      have : m * a = m * (a - 1) + m := by
        rw [show a = (a - 1) + 1 by omega, mul_add, mul_one]; simp
      omega

lemma cidx_lt (hu : IsPath m n u) (hm : 1 ≤ m) {r : ℕ} (hr : r < m) (hk : k < n) :
    cidx m n u r k < m := by
  have := strip_facts hu hm hr hk; simp only [cidx]; omega

/-- Proposition 3 -/
lemma strip_T (hu : IsPath m n u) (hm : 1 ≤ m) {r : ℕ} (hr : r < m) (hk : k < n) :
    T 1 n (strip m n u r) 0 k = T m n u (cidx m n u r k) k := by
  obtain ⟨hle, h1, h2⟩ := strip_facts hu hm hr hk
  set a := strip m n u r k with hadef
  set c := cidx m n u r k with hcdef
  have hc : c = u k + m - 1 - (r + m * a) := rfl
  have key : ∀ l', k < l' → l' < n →
      (strip m n u r l' + 1 * k + 0 < a + 1 * l' ↔ u l' + m * k + c < u k + m * l') := by
    intro l' hkl hl'
    have hP : ∀ a b, a ≤ b → b < n → r + m * b < u l' → r + m * a < u l' :=
      fun a b hab _ h => lt_of_le_of_lt (by have := Nat.mul_le_mul_left m hab; omega) h
    have hb := strip_eq hu r hl'
    have hcf := card_filter_ge (P := fun y => r + m * y < u l') n hP (N := a + (l' - k))
      (by omega)
    rw [← hb] at hcf
    have e1 : m * (a + (l' - k) - 1) = m * a + m * (l' - k - 1) := by
      rw [show a + (l' - k) - 1 = a + (l' - k - 1) by omega, mul_add]
    have e2 : m * l' = m * k + m + m * (l' - k - 1) := by
      have hh : l' = k + 1 + (l' - k - 1) := by omega
      nth_rewrite 1 [hh]; ring
    simp only [one_mul, add_zero]
    constructor
    · intro h
      have : ¬ (a + (l' - k) ≤ strip m n u r l') := by omega
      rw [hcf] at this
      push Not at this
      have h3 := this (by omega)
      omega
    · intro h
      by_contra h'
      have h4 := (hcf.1 (by omega)).2
      omega
  apply le_antisymm
  · apply T_ge (T_lt hk)
    intro l' a' b
    have hl' : l' < n := lt_of_le_of_lt b (T_lt hk)
    exact (key l' a' hl').1 (ok_T hk l' a' b)
  · apply T_ge (T_lt hk)
    intro l' a' b
    have hl' : l' < n := lt_of_le_of_lt b (T_lt hk)
    exact (key l' a' hl').2 (ok_T hk l' a' b)

lemma cidx_inj (hu : IsPath m n u) (hm : 1 ≤ m) {r r' : ℕ} (hr : r < m) (hr' : r' < m) (hk : k < n)
    (h : cidx m n u r k = cidx m n u r' k) : r = r' := by
  have f1 := strip_facts hu hm hr hk
  have f2 := strip_facts hu hm hr' hk
  simp only [cidx] at h
  have e : r + m * strip m n u r k = r' + m * strip m n u r' k := by omega
  have := congrArg (· % m) e
  simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt hr'] at this
  exact this


/-! ## Tamari meets and joins (m = 1) -/

/-- Tamari order on Dyck paths: the rotation order of the paper for m = 1 -/
def Rot1 (n : ℕ) : (ℕ → ℕ) → (ℕ → ℕ) → Prop := Relation.ReflTransGen (Cover 1 n)

def IsMeet (n : ℕ) (meet : (ℕ → ℕ) → (ℕ → ℕ) → (ℕ → ℕ)) : Prop :=
  ∀ q q', IsPath 1 n q → IsPath 1 n q' →
    IsPath 1 n (meet q q') ∧ Rot1 n (meet q q') q ∧ Rot1 n (meet q q') q' ∧
      ∀ z, IsPath 1 n z → Rot1 n z q → Rot1 n z q' → Rot1 n z (meet q q')

def IsJoin (n : ℕ) (join : (ℕ → ℕ) → (ℕ → ℕ) → (ℕ → ℕ)) : Prop :=
  ∀ q q', IsPath 1 n q → IsPath 1 n q' →
    IsPath 1 n (join q q') ∧ Rot1 n q (join q q') ∧ Rot1 n q' (join q q') ∧
      ∀ z, IsPath 1 n z → Rot1 n q z → Rot1 n q' z → Rot1 n (join q q') z

lemma Tle1_iff {q q' : ℕ → ℕ} : Tle 1 n q q' ↔ ∀ k < n, T 1 n q 0 k ≤ T 1 n q' 0 k :=
  ⟨fun h k hk => h 0 (by omega) k hk, fun h c hc k hk => by
    obtain rfl : c = 0 := by omega
    exact h k hk⟩

lemma rot1_iff {q q' : ℕ → ℕ} (hq : IsPath 1 n q) (hq' : IsPath 1 n q') :
    Rot1 n q q' ↔ ∀ k < n, T 1 n q 0 k ≤ T 1 n q' 0 k := by
  rw [Rot1, rot_iff hq hq', Tle1_iff]

lemma meet_T {meet : (ℕ → ℕ) → (ℕ → ℕ) → (ℕ → ℕ)} (hM : IsMeet n meet) {q q' : ℕ → ℕ}
    (hq : IsPath 1 n q) (hq' : IsPath 1 n q') {k : ℕ} (hk : k < n) :
    T 1 n (meet q q') 0 k = min (T 1 n q 0 k) (T 1 n q' 0 k) := by
  obtain ⟨hp, h1, h2, h3⟩ := hM q q' hq hq'
  set f : ℕ → ℕ := fun k => min (T 1 n q 0 k) (T 1 n q' 0 k) with hf
  have hlam : Laminar n f := by
    refine ⟨fun k hk => ⟨le_min (le_T hk) (le_T hk), lt_of_le_of_lt (min_le_left _ _) (T_lt hk)⟩,
      fun k l hk hkl hl => ?_⟩
    simp only [hf] at hl ⊢
    exact min_le_min (laminar hk hkl (le_trans hl (min_le_left _ _)) 0)
      (laminar hk hkl (le_trans hl (min_le_right _ _)) 0)
  have hz := realize_path (n := n) (f := f)
  have hzT : ∀ k < n, T 1 n (realize n f) 0 k = f k := fun k hk => realize_T hlam hk
  have hzq : Rot1 n (realize n f) q := (rot1_iff hz hq).2 fun k hk => by
    rw [hzT k hk]; exact min_le_left _ _
  have hzq' : Rot1 n (realize n f) q' := (rot1_iff hz hq').2 fun k hk => by
    rw [hzT k hk]; exact min_le_right _ _
  have a1 := (rot1_iff hz hp).1 (h3 _ hz hzq hzq') k hk
  have a2 := (rot1_iff hp hq).1 h1 k hk
  have a3 := (rot1_iff hp hq').1 h2 k hk
  rw [hzT k hk] at a1
  exact le_antisymm (le_min a2 a3) a1

/-- vectors chosen among the brackets of one m-path p -/
def InV (m n : ℕ) (p q : ℕ → ℕ) : Prop := ∀ k < n, ∃ c < m, T 1 n q 0 k = T m n p c k

lemma join_T {join : (ℕ → ℕ) → (ℕ → ℕ) → (ℕ → ℕ)} (hJ : IsJoin n join) {p q q' : ℕ → ℕ}
    (hq : IsPath 1 n q) (hq' : IsPath 1 n q') (hv : InV m n p q) (hv' : InV m n p q')
    {k : ℕ} (hk : k < n) :
    T 1 n (join q q') 0 k = max (T 1 n q 0 k) (T 1 n q' 0 k) := by
  obtain ⟨hp, h1, h2, h3⟩ := hJ q q' hq hq'
  let σ : ℕ → ℕ := fun k =>
    if hk : k < n then
      (if T 1 n q' 0 k ≤ T 1 n q 0 k then Classical.choose (hv k hk) else Classical.choose (hv' k hk))
    else 0
  have hσ : ∀ k < n, T m n p (σ k) k = max (T 1 n q 0 k) (T 1 n q' 0 k) := by
    intro k hk
    simp only [σ, dif_pos hk]
    split_ifs with h
    · rw [← (Classical.choose_spec (hv k hk)).2, max_eq_left h]
    · rw [← (Classical.choose_spec (hv' k hk)).2, max_eq_right (by omega)]
  have hlam := choice_laminar (m := m) (n := n) (p := p) σ
  have hz := realize_path (n := n) (f := fun k => T m n p (σ k) k)
  have hzT : ∀ k < n, T 1 n (realize n (fun k => T m n p (σ k) k)) 0 k =
      max (T 1 n q 0 k) (T 1 n q' 0 k) := fun k hk => by rw [realize_T hlam hk, hσ k hk]
  have hqz := (rot1_iff hq hz).2 fun k hk => by rw [hzT k hk]; exact le_max_left _ _
  have hqz' := (rot1_iff hq' hz).2 fun k hk => by rw [hzT k hk]; exact le_max_right _ _
  have a1 := (rot1_iff hp hz).1 (h3 _ hz hqz hqz') k hk
  have a2 := (rot1_iff hq hp).1 h1 k hk
  have a3 := (rot1_iff hq' hp).1 h2 k hk
  rw [hzT k hk] at a1
  exact le_antisymm a1 (max_le a2 a3)


/-! ## Bouncing -/

/-- the pairs (i, j), i < j < m, in the order of (22): (0,1), (0,2), …, (0,m-1), (1,2), … -/
def pairs (m : ℕ) : List (ℕ × ℕ) :=
  (List.range m).flatMap (fun i => ((List.range m).filter (fun j => i < j)).map (fun j => (i, j)))

lemma mem_pairs {m : ℕ} {x : ℕ × ℕ} (h : x ∈ pairs m) : x.1 < x.2 ∧ x.2 < m := by
  simp only [pairs, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
    decide_eq_true_eq] at h
  obtain ⟨i, _, j, ⟨hj, hij⟩, rfl⟩ := h
  exact ⟨hij, hj⟩

/-- β_{i,j}: (q_i, q_j) ↦ (q_i ∧ q_j, q_i ∨ q_j) -/
def bstep (meet join : (ℕ → ℕ) → (ℕ → ℕ) → (ℕ → ℕ)) (i j : ℕ) (qs : ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ :=
  fun r => if r = i then meet (qs i) (qs j) else if r = j then join (qs i) (qs j) else qs r

def bounce (meet join : (ℕ → ℕ) → (ℕ → ℕ) → (ℕ → ℕ)) (m : ℕ) (qs : ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ :=
  (pairs m).foldl (fun qs x => bstep meet join x.1 x.2 qs) qs

/-- ζ = β ∘ δ -/
noncomputable def zeta (meet join : (ℕ → ℕ) → (ℕ → ℕ) → (ℕ → ℕ)) (m n : ℕ) (p : ℕ → ℕ) :
    ℕ → ℕ → ℕ :=
  bounce meet join m (fun r => strip m n p r)

/-- comparator on values -/
def cmpv (i j : ℕ) (g : ℕ → ℕ) : ℕ → ℕ :=
  fun r => if r = i then min (g i) (g j) else if r = j then max (g i) (g j) else g r

def netv (L : List (ℕ × ℕ)) (g : ℕ → ℕ) : ℕ → ℕ := L.foldl (fun g x => cmpv x.1 x.2 g) g

section bnc
variable {meet join : (ℕ → ℕ) → (ℕ → ℕ) → (ℕ → ℕ)} {p : ℕ → ℕ}

def Inv (m n : ℕ) (p : ℕ → ℕ) (qs : ℕ → ℕ → ℕ) : Prop :=
  ∀ r < m, IsPath 1 n (qs r) ∧ InV m n p (qs r)

lemma bstep_inv (hM : IsMeet n meet) (hJ : IsJoin n join) {i j : ℕ} (hij : i < j) (hj : j < m)
    {qs : ℕ → ℕ → ℕ} (hI : Inv m n p qs) :
    Inv m n p (bstep meet join i j qs) ∧
      ∀ r, ∀ k < n, T 1 n (bstep meet join i j qs r) 0 k =
        cmpv i j (fun r => T 1 n (qs r) 0 k) r := by
  obtain ⟨hpi, hvi⟩ := hI i (by omega)
  obtain ⟨hpj, hvj⟩ := hI j hj
  have hT : ∀ r, ∀ k < n, T 1 n (bstep meet join i j qs r) 0 k =
      cmpv i j (fun r => T 1 n (qs r) 0 k) r := by
    intro r k hk
    simp only [bstep, cmpv]
    split_ifs
    · exact meet_T hM hpi hpj hk
    · exact join_T hJ hpi hpj hvi hvj hk
    · rfl
  refine ⟨fun r hr => ⟨?_, fun k hk => ?_⟩, hT⟩
  · simp only [bstep]
    split_ifs
    · exact (hM _ _ hpi hpj).1
    · exact (hJ _ _ hpi hpj).1
    · exact (hI r hr).1
  · rw [hT r k hk]
    simp only [cmpv]
    obtain ⟨ci, hci, ei⟩ := hvi k hk
    obtain ⟨cj, hcj, ej⟩ := hvj k hk
    split_ifs
    · rcases min_choice (T 1 n (qs i) 0 k) (T 1 n (qs j) 0 k) with h | h <;> rw [h]
      · exact ⟨ci, hci, ei⟩
      · exact ⟨cj, hcj, ej⟩
    · rcases max_choice (T 1 n (qs i) 0 k) (T 1 n (qs j) 0 k) with h | h <;> rw [h]
      · exact ⟨ci, hci, ei⟩
      · exact ⟨cj, hcj, ej⟩
    · exact (hI r hr).2 k hk

lemma fold_inv (hM : IsMeet n meet) (hJ : IsJoin n join) :
    ∀ (L : List (ℕ × ℕ)), (∀ x ∈ L, x.1 < x.2 ∧ x.2 < m) → ∀ qs, Inv m n p qs →
      Inv m n p (L.foldl (fun qs x => bstep meet join x.1 x.2 qs) qs) ∧
      ∀ r, ∀ k < n, T 1 n ((L.foldl (fun qs x => bstep meet join x.1 x.2 qs) qs) r) 0 k =
        netv L (fun r => T 1 n (qs r) 0 k) r := by
  intro L
  induction L with
  | nil => intro _ qs hI; exact ⟨hI, fun r k _ => rfl⟩
  | cons x L ih =>
    intro hL qs hI
    have hx := hL x (by simp)
    obtain ⟨hI', hT'⟩ := bstep_inv hM hJ hx.1 hx.2 hI
    obtain ⟨hI'', hT''⟩ := ih (fun y hy => hL y (by simp [hy])) _ hI'
    refine ⟨hI'', fun r k hk => ?_⟩
    rw [List.foldl_cons, hT'' r k hk]
    have e : (fun r => T 1 n (bstep meet join x.1 x.2 qs r) 0 k) =
        cmpv x.1 x.2 (fun r => T 1 n (qs r) 0 k) := funext fun r' => hT' r' k hk
    rw [e]; rfl

end bnc

/-! ## The selection network sorts -/

def Pre (m a : ℕ) (g : ℕ → ℕ) : Prop := ∀ x < a, ∀ y, x ≤ y → y < m → g x ≤ g y

lemma cmpv_pre {m a j : ℕ} {g : ℕ → ℕ} (haj : a < j) (hj : j < m) (h : Pre m a g) :
    Pre m a (cmpv a j g) := by
  intro x hx y hxy hy
  have gx : cmpv a j g x = g x := by simp [cmpv, show x ≠ a by omega, show x ≠ j by omega]
  rw [gx]
  simp only [cmpv]
  have h1 := h x hx a (by omega) (by omega)
  have h2 := h x hx j (by omega) hj
  split_ifs
  · exact le_min h1 h2
  · exact le_trans h1 (le_max_left _ _)
  · exact h x hx y hxy hy

lemma row_pre {m a : ℕ} (ha : a < m) :
    ∀ (J : List ℕ), (∀ j ∈ J, a < j ∧ j < m) → ∀ g, Pre m a g →
      Pre m a (netv (J.map (fun j => (a, j))) g) ∧
        ∀ y ∈ J, netv (J.map (fun j => (a, j))) g a ≤ netv (J.map (fun j => (a, j))) g y := by
  intro J
  induction J using List.reverseRecOn with
  | nil => intro _ g hg; exact ⟨hg, fun y hy => by simp at hy⟩
  | append_singleton J j ih =>
    intro hJ g hg
    obtain ⟨h1, h2⟩ := ih (fun y hy => hJ y (by simp [hy])) g hg
    have hj := hJ j (by simp)
    set g' := netv (J.map (fun j => (a, j))) g with hg'
    have e : netv ((J ++ [j]).map (fun j => (a, j))) g = cmpv a j g' := by
      simp [netv, List.foldl_append, hg']
    rw [e]
    refine ⟨cmpv_pre hj.1 hj.2 h1, fun y hy => ?_⟩
    have ea : cmpv a j g' a = min (g' a) (g' j) := by simp [cmpv]
    rw [ea]
    by_cases hyj : y = j
    · subst hyj
      have eb : cmpv a y g' y = max (g' a) (g' y) := by simp [cmpv, show y ≠ a by omega]
      rw [eb]; exact min_le_max
    · rcases List.mem_append.1 hy with hy | hy
      · have hya : y ≠ a := by have := hJ y (by simp [hy]); omega
        have eb : cmpv a j g' y = g' y := by simp [cmpv, hya, hyj]
        rw [eb]; exact le_trans (min_le_left _ _) (h2 y hy)
      · simp at hy; exact absurd hy hyj

lemma pairs_prefix_pre (m : ℕ) : ∀ a ≤ m, ∀ g,
    Pre m a (netv ((List.range a).flatMap
      (fun i => ((List.range m).filter (fun j => i < j)).map (fun j => (i, j)))) g) := by
  intro a
  induction a with
  | zero => intro _ g x hx; omega
  | succ a ih =>
    intro ha g
    rw [List.range_succ, List.flatMap_append]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    set g' := netv ((List.range a).flatMap
      (fun i => ((List.range m).filter (fun j => i < j)).map (fun j => (i, j)))) g with hg'
    have e : netv ((List.range a).flatMap
        (fun i => ((List.range m).filter (fun j => i < j)).map (fun j => (i, j))) ++
        ((List.range m).filter (fun j => a < j)).map (fun j => (a, j))) g =
        netv (((List.range m).filter (fun j => a < j)).map (fun j => (a, j))) g' := by
      simp [netv, List.foldl_append, hg']
    rw [e]
    obtain ⟨h1, h2⟩ := row_pre (m := m) (a := a) (by omega) ((List.range m).filter (fun j => a < j))
      (fun j hj => by simp at hj; omega) g' (ih (by omega) g)
    intro x hx y hxy hy
    rcases Nat.lt_or_ge x a with h | h
    · exact h1 x h y hxy hy
    · obtain rfl : x = a := by omega
      rcases eq_or_lt_of_le hxy with h' | h'
      · rw [h']
      · exact h2 y (by simp; omega)

lemma net_sorted (m : ℕ) (g : ℕ → ℕ) : Pre m m (netv (pairs m) g) :=
  pairs_prefix_pre m m le_rfl g

/-- threshold counts -/
noncomputable def cnt (m θ : ℕ) (g : ℕ → ℕ) : ℕ := ((Finset.range m).filter (fun r => θ ≤ g r)).card

lemma cmpv_cnt {m i j θ : ℕ} {g : ℕ → ℕ} (hij : i < j) (hj : j < m) :
    cnt m θ (cmpv i j g) = cnt m θ g := by
  simp only [cnt, Finset.card_filter]
  have hi : i ∈ Finset.range m := Finset.mem_range.2 (by omega)
  have hj' : j ∈ (Finset.range m).erase i := Finset.mem_erase.2 ⟨by omega, Finset.mem_range.2 hj⟩
  rw [← Finset.add_sum_erase _ _ hi, ← Finset.add_sum_erase _ _ hj',
    ← Finset.add_sum_erase _ _ hi, ← Finset.add_sum_erase _ _ hj']
  have hrest : ∑ x ∈ ((Finset.range m).erase i).erase j, (if θ ≤ cmpv i j g x then 1 else 0) =
      ∑ x ∈ ((Finset.range m).erase i).erase j, (if θ ≤ g x then 1 else 0) := by
    apply Finset.sum_congr rfl
    intro x hx
    simp only [Finset.mem_erase] at hx
    simp [cmpv, hx.1, hx.2.1]
  rw [hrest]
  have ea : cmpv i j g i = min (g i) (g j) := by simp [cmpv]
  have eb : cmpv i j g j = max (g i) (g j) := by simp [cmpv, show j ≠ i by omega]
  rw [ea, eb]
  rcases le_total (g i) (g j) with h | h
  · rw [min_eq_left h, max_eq_right h]
  · rw [min_eq_right h, max_eq_left h]; split_ifs <;> omega

lemma net_cnt {m θ : ℕ} : ∀ (L : List (ℕ × ℕ)), (∀ x ∈ L, x.1 < x.2 ∧ x.2 < m) →
    ∀ g, cnt m θ (netv L g) = cnt m θ g := by
  intro L
  induction L with
  | nil => intro _ g; rfl
  | cons x L ih =>
    intro hL g
    have hx := hL x (by simp)
    simp only [netv, List.foldl_cons] at ih ⊢
    rw [ih (fun y hy => hL y (by simp [hy]))]
    exact cmpv_cnt hx.1 hx.2

lemma sorted_eq {m : ℕ} {f h : ℕ → ℕ} (hf : Pre m m f) (hh : Pre m m h)
    (hc : ∀ θ, cnt m θ f = cnt m θ h) : ∀ r < m, f r = h r := by
  have key : ∀ {f : ℕ → ℕ}, Pre m m f → ∀ θ r, r < m → (θ ≤ f r ↔ m ≤ r + cnt m θ f) := by
    intro f hf θ r hr
    constructor
    · intro h1
      have hsub : Finset.Ico r m ⊆ (Finset.range m).filter (fun r => θ ≤ f r) := by
        intro y hy
        simp only [Finset.mem_Ico, Finset.mem_filter, Finset.mem_range] at hy ⊢
        exact ⟨hy.2, le_trans h1 (hf r hr y hy.1 hy.2)⟩
      have := Finset.card_le_card hsub
      simp only [Nat.card_Ico] at this
      simp only [cnt]; omega
    · intro h1
      by_contra h2
      push Not at h2
      have hsub : (Finset.range m).filter (fun r => θ ≤ f r) ⊆ Finset.Ico (r + 1) m := by
        intro y hy
        simp only [Finset.mem_Ico, Finset.mem_filter, Finset.mem_range] at hy ⊢
        refine ⟨?_, hy.1⟩
        by_contra h3
        have := hf y (by omega) r (by omega) hr
        omega
      have := Finset.card_le_card hsub
      simp only [Nat.card_Ico] at this
      simp only [cnt] at h1; omega
  intro r hr
  apply le_antisymm
  · have := (key hf (f r) r hr).1 le_rfl
    rw [hc] at this
    exact (key hh (f r) r hr).2 this
  · have := (key hh (h r) r hr).1 le_rfl
    rw [← hc] at this
    exact (key hf (h r) r hr).2 this


/-! ## Assembly -/

section main
variable {meet join : (ℕ → ℕ) → (ℕ → ℕ) → (ℕ → ℕ)} {p : ℕ → ℕ}

lemma strips_inv (hp : IsPath m n p) (hm : 1 ≤ m) : Inv m n p (fun r => strip m n p r) :=
  fun r hr => ⟨strip_path hp hm r, fun k hk => ⟨cidx m n p r k, cidx_lt hp hm hr hk, strip_T hp hm hr hk⟩⟩

lemma cnt_strips (hp : IsPath m n p) (hm : 1 ≤ m) (θ : ℕ) (hk : k < n) :
    cnt m θ (fun r => T 1 n (strip m n p r) 0 k) = cnt m θ (fun c => T m n p c k) := by
  simp only [cnt]
  rw [Finset.filter_congr (p := fun r => θ ≤ T 1 n (strip m n p r) 0 k)
    (q := fun r => θ ≤ T m n p (cidx m n p r k) k)
    (fun r hr => by rw [strip_T hp hm (Finset.mem_range.1 hr) hk])]
  have hinj : Set.InjOn (fun r => cidx m n p r k) (Finset.range m : Set ℕ) :=
    fun a ha b hb h => cidx_inj hp hm (Finset.mem_range.1 ha) (Finset.mem_range.1 hb) hk h
  have himg : (Finset.range m).image (fun r => cidx m n p r k) = Finset.range m := by
    apply Finset.eq_of_subset_of_card_le
    · intro c hc
      simp only [Finset.mem_image, Finset.mem_range] at hc ⊢
      obtain ⟨r, hr, rfl⟩ := hc
      exact cidx_lt hp hm hr hk
    · rw [Finset.card_image_of_injOn hinj]
  apply Finset.card_bij (fun r _ => cidx m n p r k)
  · intro r hr
    simp only [Finset.mem_filter, Finset.mem_range] at hr ⊢
    exact ⟨cidx_lt hp hm hr.1 hk, hr.2⟩
  · intro a ha b hb h
    simp only [Finset.mem_filter, Finset.mem_range] at ha hb
    exact cidx_inj hp hm ha.1 hb.1 hk h
  · intro c hc
    simp only [Finset.mem_filter, Finset.mem_range] at hc
    have : c ∈ (Finset.range m).image (fun r => cidx m n p r k) := by
      rw [himg]; exact Finset.mem_range.2 hc.1
    obtain ⟨r, hr, hrc⟩ := Finset.mem_image.1 this
    refine ⟨r, ?_, hrc⟩
    simp only [Finset.mem_filter]
    exact ⟨hr, by rw [hrc]; exact hc.2⟩

lemma cnt_rev (θ k : ℕ) :
    cnt m θ (fun r => T m n p (m - 1 - r) k) = cnt m θ (fun c => T m n p c k) := by
  simp only [cnt]
  apply Finset.card_bij (fun r _ => m - 1 - r)
  · intro r hr
    simp only [Finset.mem_filter, Finset.mem_range] at hr ⊢
    exact ⟨by omega, hr.2⟩
  · intro a ha b hb h
    simp only [Finset.mem_filter, Finset.mem_range] at ha hb
    omega
  · intro c hc
    simp only [Finset.mem_filter, Finset.mem_range] at hc
    refine ⟨m - 1 - c, ?_, by omega⟩
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, by rw [show m - 1 - (m - 1 - c) = c by omega]; exact hc.2⟩

lemma rev_pre (hk : k < n) : Pre m m (fun r => T m n p (m - 1 - r) k) :=
  fun x _ y hxy _ => T_anti hk (by omega)

/-- Proposition 5: the r-th component of ζ(p) has brackets T(p)_{m-1-r, k}. -/
theorem zeta_T (hm : 1 ≤ m) (hM : IsMeet n meet) (hJ : IsJoin n join) (hp : IsPath m n p) :
    ∀ r < m, IsPath 1 n (zeta meet join m n p r) ∧
      ∀ k < n, T 1 n (zeta meet join m n p r) 0 k = T m n p (m - 1 - r) k := by
  obtain ⟨hI, hT⟩ := fold_inv (p := p) hM hJ (pairs m) (fun x hx => mem_pairs hx) _ (strips_inv hp hm)
  intro r hr
  refine ⟨(hI r hr).1, fun k hk => ?_⟩
  have e := hT r k hk
  simp only [zeta, bounce]
  rw [e]
  apply sorted_eq (net_sorted m _) (rev_pre hk) _ r hr
  intro θ
  rw [net_cnt (pairs m) (fun x hx => mem_pairs hx), cnt_strips hp hm θ hk, cnt_rev]

/-- Kallipoliti–Mühle, Conjecture 3.28: ζ is an order embedding of the m-Tamari lattice
(rotation order of (17)) into the componentwise Tamari order on m-tuples of Dyck paths. -/
theorem conjecture_3_28 (hm : 1 ≤ m) (hM : IsMeet n meet) (hJ : IsJoin n join) {p p' : ℕ → ℕ}
    (hp : IsPath m n p) (hp' : IsPath m n p') :
    Relation.ReflTransGen (Cover m n) p p' ↔
      ∀ r < m, Rot1 n (zeta meet join m n p r) (zeta meet join m n p' r) := by
  have Z := zeta_T hm hM hJ hp
  have Z' := zeta_T hm hM hJ hp'
  rw [rot_iff hp hp']
  constructor
  · intro h r hr
    rw [rot1_iff (Z r hr).1 (Z' r hr).1]
    intro k hk
    rw [(Z r hr).2 k hk, (Z' r hr).2 k hk]
    exact h _ (by omega) k hk
  · intro h c hc k hk
    have := (rot1_iff (Z (m - 1 - c) (by omega)).1 (Z' (m - 1 - c) (by omega)).1).1
      (h (m - 1 - c) (by omega)) k hk
    rwa [(Z _ (by omega)).2 k hk, (Z' _ (by omega)).2 k hk,
      show m - 1 - (m - 1 - c) = c by omega] at this

theorem zeta_injective (hm : 1 ≤ m) (hM : IsMeet n meet) (hJ : IsJoin n join) {p p' : ℕ → ℕ}
    (hp : IsPath m n p) (hp' : IsPath m n p')
    (h : ∀ r < m, zeta meet join m n p r = zeta meet join m n p' r) : p = p' := by
  have Z := zeta_T hm hM hJ hp
  have Z' := zeta_T hm hM hJ hp'
  apply inj hp hp'
  intro c hc k hk
  have := (Z (m - 1 - c) (by omega)).2 k hk
  rw [h _ (by omega), (Z' _ (by omega)).2 k hk, show m - 1 - (m - 1 - c) = c by omega] at this
  exact this.symm

end main

/-! ## The Tamari lattice: meets and joins exist -/

noncomputable def dyckEmb (n : ℕ) (F : Fin n → Fin n) : ℕ → ℕ :=
  fun k => if h : k < n then (F ⟨k, h⟩ : ℕ) else 0

noncomputable def dyckFin (n : ℕ) : Finset (ℕ → ℕ) := Finset.univ.image (dyckEmb n)

lemma mem_dyckFin {z : ℕ → ℕ} (hz : IsPath 1 n z) : z ∈ dyckFin n := by
  simp only [dyckFin, Finset.mem_image, Finset.mem_univ, true_and]
  refine ⟨fun k => ⟨z k, by have := hz.bound k k.2; omega⟩, funext fun k => ?_⟩
  simp only [dyckEmb]
  split_ifs with h
  · rfl
  · exact (hz.pad k (by omega)).symm

def topP : ℕ → ℕ := fun _ => 0

lemma topP_path : IsPath 1 n topP := ⟨fun _ _ _ _ => le_rfl, fun _ _ => Nat.zero_le _, fun _ _ => rfl⟩

lemma topP_T (hk : k < n) : T 1 n topP 0 k = n - 1 :=
  le_antisymm T_le (T_ge (by omega) (fun l' a _ => by simp [topP]; omega))

theorem tamari_lattice : ∃ meet join, IsMeet n meet ∧ IsJoin n join := by
  refine ⟨fun q q' => realize n (fun k => min (T 1 n q 0 k) (T 1 n q' 0 k)), fun q q' => ?_, ?_, ?_⟩
  · exact realize n (fun k => if h : ∃ z ∈ dyckFin n, IsPath 1 n z ∧ Rot1 n q z ∧ Rot1 n q' z then
      ((dyckFin n).filter (fun z => IsPath 1 n z ∧ Rot1 n q z ∧ Rot1 n q' z)).inf'
        (by obtain ⟨z, hz, h'⟩ := h; exact ⟨z, Finset.mem_filter.2 ⟨hz, h'⟩⟩)
        (fun z => T 1 n z 0 k) else 0)
  · intro q q' hq hq'
    set f : ℕ → ℕ := fun k => min (T 1 n q 0 k) (T 1 n q' 0 k) with hf
    have hlam : Laminar n f := by
      refine ⟨fun k hk => ⟨le_min (le_T hk) (le_T hk), lt_of_le_of_lt (min_le_left _ _) (T_lt hk)⟩,
        fun k l hk hkl hl => ?_⟩
      simp only [hf] at hl ⊢
      exact min_le_min (laminar hk hkl (le_trans hl (min_le_left _ _)) 0)
        (laminar hk hkl (le_trans hl (min_le_right _ _)) 0)
    have hz := realize_path (n := n) (f := f)
    have hzT : ∀ k < n, T 1 n (realize n f) 0 k = f k := fun k hk => realize_T hlam hk
    refine ⟨hz, (rot1_iff hz hq).2 fun k hk => ?_, (rot1_iff hz hq').2 fun k hk => ?_,
      fun z hz' h1 h2 => (rot1_iff hz' hz).2 fun k hk => ?_⟩
    · rw [hzT k hk]; exact min_le_left _ _
    · rw [hzT k hk]; exact min_le_right _ _
    · rw [hzT k hk]
      exact le_min ((rot1_iff hz' hq).1 h1 k hk) ((rot1_iff hz' hq').1 h2 k hk)
  · intro q q' hq hq'
    have hex : ∃ z ∈ dyckFin n, IsPath 1 n z ∧ Rot1 n q z ∧ Rot1 n q' z :=
      ⟨topP, mem_dyckFin topP_path, topP_path,
        (rot1_iff hq topP_path).2 fun k hk => by rw [topP_T hk]; have := @T_le 1 n q 0 k; omega,
        (rot1_iff hq' topP_path).2 fun k hk => by rw [topP_T hk]; have := @T_le 1 n q' 0 k; omega⟩
    set U := (dyckFin n).filter (fun z => IsPath 1 n z ∧ Rot1 n q z ∧ Rot1 n q' z) with hU
    have hne : U.Nonempty := by
      obtain ⟨z, hz, h'⟩ := hex; exact ⟨z, Finset.mem_filter.2 ⟨hz, h'⟩⟩
    have hf : (fun k => if h : ∃ z ∈ dyckFin n, IsPath 1 n z ∧ Rot1 n q z ∧ Rot1 n q' z then
        ((dyckFin n).filter (fun z => IsPath 1 n z ∧ Rot1 n q z ∧ Rot1 n q' z)).inf'
          (by obtain ⟨z, hz, h'⟩ := h; exact ⟨z, Finset.mem_filter.2 ⟨hz, h'⟩⟩)
          (fun z => T 1 n z 0 k) else 0) = fun k => U.inf' hne (fun z => T 1 n z 0 k) := by
      funext k; rw [dif_pos hex]
    simp only [hf]
    set f : ℕ → ℕ := fun k => U.inf' hne (fun z => T 1 n z 0 k) with hfdef
    have hmemU : ∀ z ∈ U, IsPath 1 n z ∧ Rot1 n q z ∧ Rot1 n q' z := fun z hz =>
      (Finset.mem_filter.1 hz).2
    have htopU : topP ∈ U := Finset.mem_filter.2 ⟨mem_dyckFin topP_path,
      ⟨topP_path, (rot1_iff hq topP_path).2 fun k hk => by rw [topP_T hk]; have := @T_le 1 n q 0 k; omega,
        (rot1_iff hq' topP_path).2 fun k hk => by rw [topP_T hk]; have := @T_le 1 n q' 0 k; omega⟩⟩
    have hlam : Laminar n f := by
      refine ⟨fun k hk => ⟨Finset.le_inf' _ _ fun z _ => le_T hk,
        lt_of_le_of_lt (Finset.inf'_le _ htopU) (T_lt hk)⟩, fun k l hk hkl hl => ?_⟩
      obtain ⟨z, hzU, hz⟩ := Finset.exists_mem_eq_inf' hne (fun z => T 1 n z 0 k)
      simp only [hfdef] at hl ⊢
      rw [hz] at hl ⊢
      exact le_trans (Finset.inf'_le _ hzU) (laminar hk hkl hl 0)
    have hz := realize_path (n := n) (f := f)
    have hzT : ∀ k < n, T 1 n (realize n f) 0 k = f k := fun k hk => realize_T hlam hk
    refine ⟨hz, (rot1_iff hq hz).2 fun k hk => ?_, (rot1_iff hq' hz).2 fun k hk => ?_,
      fun z hz' h1 h2 => (rot1_iff hz hz').2 fun k hk => ?_⟩
    · rw [hzT k hk]
      exact Finset.le_inf' _ _ fun z hzU => (rot1_iff hq (hmemU z hzU).1).1 (hmemU z hzU).2.1 k hk
    · rw [hzT k hk]
      exact Finset.le_inf' _ _ fun z hzU => (rot1_iff hq' (hmemU z hzU).1).1 (hmemU z hzU).2.2 k hk
    · rw [hzT k hk]
      exact Finset.inf'_le _ (Finset.mem_filter.2 ⟨mem_dyckFin hz', hz', h1, h2⟩)

end MT
