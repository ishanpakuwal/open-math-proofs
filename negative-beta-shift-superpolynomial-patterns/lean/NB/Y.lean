import NB.Sym

namespace NB
open Classical

def z0 : Sq := fun _ => false

noncomputable def A (j : ℕ) : Sq := phi^[j] z0

def Agree (n : ℕ) (s t : Sq) : Prop := ∀ i < n, s i = t i

lemma phi_agree {n : ℕ} {s t : Sq} (h : Agree n s t) : Agree (n+1) (phi s) (phi t) := by
  have hp : ∀ j ≤ n, pos s j = pos t j := fun j hj => pos_congr (fun i hi => h i (by omega))
  intro m hm
  apply Bool.eq_iff_iff.2
  rw [phi_true_iff, phi_true_iff]
  have hn : n ≤ pos s n := le_pos s n
  constructor
  · rintro ⟨j, hj⟩
    have : j ≤ n := by
      by_contra hc; push_neg at hc
      have := (pos_strict s) hc; omega
    exact ⟨j, by rw [← hp j this]; exact hj⟩
  · rintro ⟨j, hj⟩
    have : j ≤ n := by
      by_contra hc; push_neg at hc
      have := (pos_strict t) hc; rw [← hp n le_rfl] at this; omega
    exact ⟨j, by rw [hp j this]; exact hj⟩

lemma A_succ (j : ℕ) : A (j+1) = phi (A j) := by
  simp [A, Function.iterate_succ_apply']

lemma A_agree (j : ℕ) : Agree j (A j) (A (j+1)) := by
  induction j with
  | zero => intro i hi; omega
  | succ j ih => have := phi_agree ih; rw [← A_succ, ← A_succ] at this; exact this

lemma A_stable (i j : ℕ) (h : i < j) : A j i = A (i+1) i := by
  induction j with
  | zero => omega
  | succ j ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.1 h with h | h
    · rw [← ih h]; exact (A_agree j i h).symm
    · subst h; rfl

/-- the fixed point u = 100111001001… of φ(0)=1, φ(1)=100 -/
noncomputable def u : Sq := fun i => A (i+1) i

lemma u_agree (j : ℕ) : Agree j u (A j) := fun i hi => (A_stable i j hi).symm

lemma phi_u : phi u = u := by
  funext m
  have h := phi_agree (u_agree (m+1))
  rw [← A_succ] at h
  rw [h m (by omega)]
  show A (m+1+1) m = A (m+1) m
  exact A_stable m (m+2) (by omega)

lemma u_zero : u 0 = true := by rw [← phi_u]; exact phi_zero u

/-! ### The set Y -/

def Ycond (s : Sq) : Prop := ALe (cons false u) s ∧ ALe s u

def InY (w : Sq) : Prop := ∀ k, Ycond (sh k w)

lemma alt_zero_of {s t : Sq} (hs : s 0 = false) (ht : t 0 = true) : ALt s t :=
  ⟨0, fun i hi => by omega, by rw [hs, ht]; simp, by simp [hs]⟩

lemma Ycond_phi {z : Sq} (h : Ycond z) : Ycond (phi z) := by
  refine ⟨?_, ?_⟩
  · have h1 := phi_mono_le h.1
    rw [phi_cons_false, phi_u] at h1
    exact Or.inr (alt_of_alt_ale (alt_zero_of rfl rfl) h1)
  · have := phi_mono_le h.2; rwa [phi_u] at this

lemma Ycond_zeros {z : Sq} (h : Ycond z) : ∀ b, Ycond (zeros b (phi z)) := by
  have h0 := Ycond_phi h
  intro b
  induction b with
  | zero => exact h0
  | succ b ih =>
    refine ⟨?_, Or.inr (alt_zero_of rfl u_zero)⟩
    show ALe (cons false u) (cons false (zeros b (phi z)))
    rw [ale_cons]; exact ih.2

lemma InY_sh {w : Sq} (h : InY w) (j : ℕ) : InY (sh j w) := by
  intro k; rw [sh_sh]; exact h _

lemma InY_zeros_phi {z : Sq} (hz : InY z) (b : ℕ) : InY (zeros b (phi z)) := by
  -- the set Z of all zeros b (phi z), z ∈ Y, is shift-closed
  let Z : Sq → Prop := fun s => ∃ z, InY z ∧ ∃ b, s = zeros b (phi z)
  have hZ1 : ∀ s, Z s → Z (sh 1 s) := by
    rintro s ⟨z, hz, b, rfl⟩
    cases b with
    | succ b => exact ⟨z, hz, b, by simp [zeros]⟩
    | zero =>
      refine ⟨sh 1 z, InY_sh hz 1, ?_⟩
      rw [zeros, phi_eq]
      cases z 0
      · exact ⟨0, by simp [zeros]⟩
      · exact ⟨2, by simp [zeros]⟩
  have hZk : ∀ k s, Z s → Z (sh k s) := by
    intro k
    induction k with
    | zero => intro s hs; simpa using hs
    | succ k ih => intro s hs
                   have := hZ1 _ (ih s hs); rwa [sh_sh, Nat.add_comm] at this
  intro k
  obtain ⟨z', hz', b', he⟩ := hZk k _ ⟨z, hz, b, rfl⟩
  rw [he]; exact Ycond_zeros (by simpa using hz' 0) b'

lemma z0_InY : InY z0 := by
  intro k
  have : sh k z0 = z0 := rfl
  rw [this]
  refine ⟨?_, Or.inr (alt_zero_of rfl u_zero)⟩
  have e : z0 = cons false z0 := by funext i; cases i <;> rfl
  have : ALe (cons false u) (cons false z0) := by
    rw [ale_cons]; exact Or.inr (alt_zero_of rfl u_zero)
  rwa [← e] at this

lemma A_InY (j : ℕ) : InY (A j) := by
  induction j with
  | zero => exact z0_InY
  | succ j ih => rw [A_succ]; simpa [zeros] using InY_zeros_phi ih 0

lemma u_InY : InY u := by
  intro k
  refine ⟨?_, ?_⟩
  · apply ale_of_not_alt
    rintro ⟨m, hm⟩
    have hA := (A_InY (k+m+1) k).1
    apply not_alt_of_ale hA
    refine ⟨m, altAt_congr hm (fun i hi => ?_) (fun i _ => rfl)⟩
    simp only [sh_apply]; exact (u_agree (k+m+1) (i+k) (by omega)).symm
  · apply ale_of_not_alt
    rintro ⟨m, hm⟩
    have hA := (A_InY (k+m+1) k).2
    apply not_alt_of_ale hA
    refine ⟨m, altAt_congr hm (fun i _ => rfl) (fun i hi => ?_)⟩
    simp only [sh_apply]; exact (u_agree (k+m+1) (i+k) (by omega)).symm

/-! ### Aperiodicity -/

def EP (s : Sq) : Prop := ∃ i q, 1 ≤ q ∧ sh i s = sh (i+q) s

lemma sh_eq_shift {s : Sq} {i q : ℕ} (h : sh i s = sh (i+q) s) (k : ℕ) :
    sh (k+i) s = sh (k+i+q) s := by
  have := congrArg (sh k) h
  rwa [sh_sh, sh_sh, ← Nat.add_assoc] at this

lemma per_mod {t : Sq} {j q : ℕ} (hq : 1 ≤ q) (h : sh j t = sh (j+q) t) :
    ∀ r, t (j + r) = t (j + r % q) := by
  intro r
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    by_cases hr : r < q
    · rw [Nat.mod_eq_of_lt hr]
    · have h1 := congrFun h (r - q)
      simp only [sh_apply] at h1
      have e1 : t (j + r) = t (j + (r - q)) := by
        rw [show j + r = r - q + (j + q) by omega, ← h1, show r - q + j = j + (r - q) by omega]
      rw [e1, ih (r-q) (by omega), ← Nat.mod_eq_sub_mod (by omega)]

lemma pos_add_ge (t : Sq) (j d : ℕ) : pos t j + d ≤ pos t (j+d) := by
  induction d with
  | zero => simp
  | succ d ih => rw [show j + (d+1) = (j+d) + 1 by ring, pos_succ]; have := L_pos (t (j+d)); omega

lemma pos_add_true (t : Sq) (j d r : ℕ) (hr : j ≤ r) (hr2 : r < j + d) (ht : t r = true) :
    pos t j + d + 2 ≤ pos t (j+d) := by
  induction d with
  | zero => omega
  | succ d ih =>
    rw [show j + (d+1) = (j+d) + 1 by ring, pos_succ]
    rcases Nat.lt_succ_iff_lt_or_eq.1 (show r < j + d + 1 by omega) with h | h
    · have := ih h; have := L_pos (t (j+d)); omega
    · subst h; rw [ht]; simp [L]; have := pos_add_ge t j d; omega

lemma parse {t : Sq} {i q : ℕ} (hq : 1 ≤ q) (h : sh i (phi t) = sh (i+q) (phi t)) :
    ∃ j q', 1 ≤ q' ∧ q' ≤ q ∧ sh j t = sh (j+q') t ∧ (q' = q → ∀ r, j ≤ r → t r = false) := by
  set p := pos t i with hpdef
  have hip : i ≤ p := le_pos t i
  have hp : sh p (phi t) = sh (p+q) (phi t) := by
    have := sh_eq_shift h (p - i)
    rwa [show p - i + i = p by omega] at this
  have h1 : phi t (p + q) = true := by
    have := congrFun hp 0
    simp only [sh_apply, zero_add] at this
    rw [← this, phi_true_iff]; exact ⟨i, rfl⟩
  obtain ⟨j', hj'⟩ := (phi_true_iff t _).1 h1
  have hij : i < j' := by
    by_contra hc; push_neg at hc
    have := (pos_strict t).monotone hc; omega
  have he : sh i t = sh j' t := by
    apply phi_inj
    rw [← sh_phi_pos, ← sh_phi_pos, ← hpdef, hj', hp]
  refine ⟨i, j' - i, by omega, ?_, by rw [show i + (j' - i) = j' by omega]; exact he, ?_⟩
  · have := pos_add_ge t i (j' - i); rw [show i + (j' - i) = j' by omega] at this; omega
  · intro hqq r hr
    have hz : ∀ r', r' < q → t (i + r') = false := by
      intro r' hr'
      by_contra hc
      have ht : t (i + r') = true := by simpa using hc
      have := pos_add_true t i (j' - i) (i + r') (by omega) (by omega) ht
      rw [show i + (j' - i) = j' by omega] at this; omega
    have hper := per_mod (by omega : 1 ≤ j' - i) (by rw [show i + (j' - i) = j' by omega]; exact he) (r - i)
    rw [show i + (r - i) = r by omega] at hper
    rw [hper, hqq]; exact hz _ (Nat.mod_lt _ (by omega))

lemma u_not_EP : ¬ EP u := by
  rintro ⟨i, q, hq, h⟩
  induction q using Nat.strong_induction_on generalizing i with
  | _ q ih =>
    rw [← phi_u] at h
    obtain ⟨j, q', hq1, hq2, he, hz⟩ := parse hq h
    rcases Nat.lt_or_eq_of_le hq2 with hlt | heq
    · exact ih q' hlt j hq1 he
    · have := hz heq (pos u j) (le_pos u j)
      rw [← phi_u] at this
      rw [(phi_true_iff _ _).2 ⟨j, by rw [phi_u]⟩] at this
      exact Bool.noConfusion this

lemma not_EP_zeros_phi {w : Sq} (hw : ¬ EP w) (a : ℕ) : ¬ EP (zeros a (phi w)) := by
  rintro ⟨i, q, hq, h⟩
  have h2 := sh_eq_shift h a
  have e1 : sh (a + i) (zeros a (phi w)) = sh i (phi w) := by
    rw [Nat.add_comm, ← sh_sh, sh_zeros]
  have e2 : sh (a + i + q) (zeros a (phi w)) = sh (i + q) (phi w) := by
    rw [show a + i + q = (i + q) + a by ring, ← sh_sh, sh_zeros]
  rw [e1, e2] at h2
  obtain ⟨j, q', hq1, -, he, -⟩ := parse hq h2
  exact hw ⟨j, q', hq1, he⟩

def Yp (w : Sq) : Prop := InY w ∧ ¬ EP w

lemma u_Yp : Yp u := ⟨u_InY, u_not_EP⟩

lemma Yp_zeros_phi {w : Sq} (hw : Yp w) (a : ℕ) : Yp (zeros a (phi w)) :=
  ⟨InY_zeros_phi hw.1 a, not_EP_zeros_phi hw.2 a⟩

lemma Yp_sh_ne {w : Sq} (hw : Yp w) {i j : ℕ} (hij : i < j) : sh i w ≠ sh j w := by
  intro h; exact hw.2 ⟨i, j - i, by omega, by rw [show i + (j - i) = j by omega]; exact h⟩

/-! ### Counting prefixes -/

noncomputable def Pref (m : ℕ) : Finset (Fin m → Bool) :=
  Finset.univ.filter (fun v => ∃ w, Yp w ∧ ∀ i : Fin m, w i = v i)

noncomputable def P (m : ℕ) : ℕ := (Pref m).card

noncomputable def W {m : ℕ} (v : Fin m → Bool) : Sq :=
  if h : ∃ w, Yp w ∧ ∀ i : Fin m, w i = v i then Classical.choose h else u

lemma W_spec {m : ℕ} {v : Fin m → Bool} (hv : v ∈ Pref m) :
    Yp (W v) ∧ ∀ i : Fin m, W v i = v i := by
  simp only [Pref, Finset.mem_filter, Finset.mem_univ, true_and] at hv
  simp only [W, dif_pos hv]; exact Classical.choose_spec hv

lemma restrict_mem {m : ℕ} {w : Sq} (hw : Yp w) : (fun i : Fin m => w i) ∈ Pref m := by
  simp only [Pref, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨w, hw, fun _ => rfl⟩

lemma P_pos (m : ℕ) : 1 ≤ P m :=
  Finset.card_pos.2 ⟨_, restrict_mem (m := m) u_Yp⟩

lemma P_mono {k m : ℕ} (h : k ≤ m) : P k ≤ P m := by
  apply Finset.card_le_card_of_injOn (fun v => fun i : Fin m => W v i)
  · intro v hv; exact restrict_mem (W_spec hv).1
  · intro v hv v' hv' he
    funext i
    have := congrFun he ⟨i.1, by omega⟩
    simp only at this
    rw [← (W_spec hv).2 i, ← (W_spec hv').2 i]; exact this

lemma P_rec (m : ℕ) : (m/2 + 1) * P (m/6 - 1) ≤ P m := by
  set k := m/6 - 1 with hk
  have hcard : ((Finset.univ : Finset (Fin (m/2+1))) ×ˢ Pref k).card = (m/2+1) * P k := by
    rw [Finset.card_product]; simp [P]
  rw [← hcard]
  apply Finset.card_le_card_of_injOn (fun av => fun i : Fin m => zeros av.1 (phi (W av.2)) i)
  · rintro ⟨a, v⟩ hav
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe] at hav
    exact restrict_mem (Yp_zeros_phi (W_spec hav.2).1 a)
  · rintro ⟨a, v⟩ hav ⟨a', v'⟩ hav' he
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.coe_univ,
      Set.mem_univ, true_and] at hav hav'
    simp only at he
    have ha : a = a' := by
      have key : ∀ (b b' : Fin (m/2+1)) (x x' : Sq), b.1 < b'.1 →
          (fun i : Fin m => zeros b.1 (phi x) i) ≠ (fun i : Fin m => zeros b'.1 (phi x') i) := by
        intro b b' x x' hb hh
        have h1 := congrFun hh ⟨b.1, by omega⟩
        simp only at h1
        have e1 : zeros b.1 (phi x) b.1 = true := by
          have := zeros_add b.1 (phi x) 0; rw [zero_add] at this; rw [this, phi_zero]
        rw [e1, zeros_lt _ _ _ hb] at h1
        exact Bool.noConfusion h1
      rcases lt_trichotomy a.1 a'.1 with h | h | h
      · exact absurd he (key a a' _ _ h)
      · exact Fin.ext h
      · exact absurd he.symm (key a' a _ _ h)
    subst ha
    have hW : ∀ i, i < k → W v i = W v' i := by
      intro i
      induction i using Nat.strong_induction_on with
      | _ i ih =>
        intro hi
        have hp : pos (W v) i = pos (W v') i := pos_congr (fun r hr => ih r hr (by omega))
        have hb1 := pos_le (W v) i
        have hidx : pos (W v) i + 1 + a.1 < m := by have := a.2; omega
        have h1 := congrFun he ⟨pos (W v) i + 1 + a.1, hidx⟩
        simp only [zeros_add] at h1
        rw [phi_after_pos, hp, phi_after_pos] at h1
        simpa using h1
    have hv := (W_spec hav).2
    have hv' := (W_spec hav').2
    congr 1
    funext i
    rw [← hv i, ← hv' i]; exact hW i.1 i.2

lemma P_poly (d : ℕ) : ∃ c : ℝ, 0 < c ∧ ∃ M : ℕ, ∀ m ≥ M, c * (m:ℝ)^d ≤ P m := by
  induction d with
  | zero => exact ⟨1, one_pos, 0, fun m _ => by simp; exact_mod_cast P_pos m⟩
  | succ d ih =>
    obtain ⟨c, hc, M, hM⟩ := ih
    refine ⟨c / (2 * 12^d), by positivity, 12*M + 24, fun m hm => ?_⟩
    have hk1 : M ≤ m/6 - 1 := by omega
    have hk2 : m ≤ 12 * (m/6 - 1) := by omega
    have hk3 : m ≤ 2 * (m/2 + 1) := by omega
    have hrec := P_rec m
    have hPk := hM _ hk1
    have hr : ((m/2 + 1 : ℕ) : ℝ) * (P (m/6-1) : ℝ) ≤ P m := by exact_mod_cast hrec
    have hk2' : (m:ℝ) / 12 ≤ ((m/6 - 1 : ℕ) : ℝ) := by
      have : (m:ℝ) ≤ 12 * ((m/6 - 1 : ℕ) : ℝ) := by exact_mod_cast hk2
      linarith
    have hk3' : (m:ℝ) / 2 ≤ ((m/2 + 1 : ℕ) : ℝ) := by
      have : (m:ℝ) ≤ 2 * ((m/2 + 1 : ℕ) : ℝ) := by exact_mod_cast hk3
      linarith
    have hm0 : (0:ℝ) ≤ m := by positivity
    have hpow : ((m:ℝ)/12)^d ≤ ((m/6 - 1 : ℕ) : ℝ)^d :=
      pow_le_pow_left₀ (by positivity) hk2' d
    calc c / (2 * 12^d) * (m:ℝ)^(d+1) = (m/2) * (c * (m/12)^d) := by
          rw [div_pow]; field_simp; ring
      _ ≤ ((m/2 + 1 : ℕ) : ℝ) * (c * ((m/6 - 1 : ℕ) : ℝ)^d) := by
          apply mul_le_mul hk3' (mul_le_mul_of_nonneg_left hpow hc.le) (by positivity) (by positivity)
      _ ≤ ((m/2 + 1 : ℕ) : ℝ) * (P (m/6-1) : ℝ) := by
          apply mul_le_mul_of_nonneg_left hPk (by positivity)
      _ ≤ P m := hr

end NB
