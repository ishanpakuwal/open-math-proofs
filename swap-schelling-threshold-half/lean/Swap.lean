import Mathlib

/-!
# Swap Schelling games with tolerance `τ`: stable placements exist iff `τ ≤ 1/2`

Model (Chauhan, Lenzner, Molitor, "Schelling segregation with strategic agents", SAGT 2018,
arXiv 1806.08713, window size 1, no favourite nodes): every vertex of a finite graph holds one
agent of type `true` or `false`. An agent's utility is `min τ (s / deg)`, where `s` is the number
of its neighbours of its own type (`0` for an isolated agent); this is the paper's cost
`max(0, τ - s/deg)` with the sign flipped. Two agents of different types swap if both strictly
gain; a placement is stable if no such swap exists.

* `SwapGen.exists_stable`: for `τ ≤ 1/2` a stable placement exists on every finite graph, for
  every numbers of agents (the potential argument of Chauhan et al., Theorem 1).
* `SwapSch.no_stable`: on the connected graph `G j` (`j` even; a triangle, a pendant at each
  triangle vertex, and `j` disjoint edges whose ends are joined to all three triangle vertices),
  no placement with `j + 3` agents of each type is stable once `τ > (j+2)/(2j+3)`.
* `SwapSch.no_stable_of_gt_half`: hence for every `τ > 1/2` some game has no stable placement.
* `SwapSch.threshold`: the two together, as an "if and only if".
-/

namespace SwapGen

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

def I (p : Prop) [Decidable p] : ℤ := if p then 1 else 0

def E (x y : V) : ℤ := I (G.Adj x y)

/-- number of neighbours of `x` with colour `col` under `d` -/
def sm (d : V → Bool) (x : V) (col : Bool) : ℤ := ∑ y, E G x y * I (d y = col)

def dg (x : V) : ℤ := ∑ y, E G x y

noncomputable def util (τ : ℝ) (s n : ℤ) : ℝ := min τ ((s : ℝ) / n)

def sw (d : V → Bool) (u v : V) : V → Bool := fun w => d (Equiv.swap u v w)

def Improving (τ : ℝ) (d : V → Bool) (u v : V) : Prop :=
  d u ≠ d v ∧
  util τ (sm G d u (d u)) (dg G u) < util τ (sm G (sw d u v) v (d u)) (dg G v) ∧
  util τ (sm G d v (d v)) (dg G v) < util τ (sm G (sw d u v) u (d v)) (dg G u)

def Stable (τ : ℝ) (d : V → Bool) : Prop := ∀ u v, ¬ Improving G τ d u v

def cnt (d : V → Bool) : ℤ := ∑ w, I (d w = true)

/-- the potential: twice the number of monochromatic edges -/
def Φ (d : V → Bool) : ℤ := ∑ x, sm G d x (d x)

lemma dg_eq_degree (x : V) : dg G x = G.degree x := by
  unfold dg E I
  rw [← G.card_neighborFinset_eq_degree, Finset.sum_boole]
  congr 2; ext y; simp

lemma split (f : V → ℤ) {u v : V} (huv : u ≠ v) :
    ∑ y, f y = f u + f v + ∑ y ∈ (Finset.univ.erase u).erase v, f y := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩)]
  ring

lemma mem_R {u v y : V} (hy : y ∈ (Finset.univ.erase u).erase v) : y ≠ u ∧ y ≠ v := by
  simp at hy; exact ⟨hy.2, hy.1⟩

lemma E_symm (x y : V) : E G x y = E G y x := by
  unfold E I; simp [G.adj_comm]

lemma E_self (x : V) : E G x x = 0 := by unfold E I; simp

lemma bool_ne {a b : Bool} (h : a ≠ b) (c : Bool) : I (c = a) + I (c = b) = 1 := by
  cases a <;> cases b <;> cases c <;> simp_all [I]

section swap
variable {G}
variable {d : V → Bool} {u v : V} (huv : u ≠ v) (hd : d u ≠ d v)
include huv hd

lemma sw_u : sw d u v u = d v := by simp [sw]
lemma sw_v : sw d u v v = d u := by simp [sw]
lemma sw_R {y : V} (hy : y ∈ (Finset.univ.erase u).erase v) : sw d u v y = d y := by
  obtain ⟨h1, h2⟩ := mem_R hy; simp [sw, Equiv.swap_apply_of_ne_of_ne h1 h2]

lemma su_eq : sm G d u (d u) = ∑ y ∈ (Finset.univ.erase u).erase v, E G u y * I (d y = d u) := by
  unfold sm; rw [split _ huv, E_self]; simp [I, Ne.symm hd]

lemma sv_eq : sm G d v (d v) = ∑ y ∈ (Finset.univ.erase u).erase v, E G v y * I (d y = d v) := by
  unfold sm; rw [split _ huv, E_self]; simp [I, hd]

lemma tu_eq : sm G (sw d u v) u (d v) =
    ∑ y ∈ (Finset.univ.erase u).erase v, E G u y * I (d y = d v) := by
  unfold sm; rw [split _ huv, E_self, sw_u huv hd, sw_v huv hd]
  simp only [I, hd, if_false, mul_zero, zero_mul, zero_add, if_true]
  apply Finset.sum_congr rfl; intro y hy; rw [sw_R huv hd hy]

lemma tv_eq : sm G (sw d u v) v (d u) =
    ∑ y ∈ (Finset.univ.erase u).erase v, E G v y * I (d y = d u) := by
  unfold sm; rw [split _ huv, E_self, sw_u huv hd, sw_v huv hd]
  simp only [I, Ne.symm hd, if_false, mul_zero, zero_mul, add_zero, if_true, zero_add]
  apply Finset.sum_congr rfl; intro y hy; rw [sw_R huv hd hy]

lemma dg_u : dg G u = sm G d u (d u) + sm G (sw d u v) u (d v) + E G u v := by
  rw [su_eq huv hd, tu_eq huv hd]; unfold dg; rw [split _ huv, E_self, ← Finset.sum_add_distrib]
  have : ∀ y, E G u y * I (d y = d u) + E G u y * I (d y = d v) = E G u y := by
    intro y; rw [← mul_add, bool_ne hd, mul_one]
  simp only [this]; ring

lemma dg_v : dg G v = sm G d v (d v) + sm G (sw d u v) v (d u) + E G u v := by
  rw [sv_eq huv hd, tv_eq huv hd]; unfold dg; rw [split _ huv, E_self, ← Finset.sum_add_distrib,
    E_symm G v u]
  have : ∀ y, E G v y * I (d y = d v) + E G v y * I (d y = d u) = E G v y := by
    intro y; rw [← mul_add, bool_ne (Ne.symm hd), mul_one]
  simp only [this]; ring

/-- change of the potential under a swap of differently coloured agents -/
lemma Φ_sw : Φ G (sw d u v) - Φ G d =
    2 * ((sm G (sw d u v) u (d v) - sm G d u (d u)) +
      (sm G (sw d u v) v (d u) - sm G d v (d v))) := by
  rw [su_eq huv hd, sv_eq huv hd, tu_eq huv hd, tv_eq huv hd]
  set R := (Finset.univ.erase u).erase v
  -- H x y = contribution change of the ordered pair (x, y)
  let H : V → V → ℤ := fun x y =>
    E G x y * (I (sw d u v y = sw d u v x) - I (d y = d x))
  have hΦ : Φ G (sw d u v) - Φ G d = ∑ x, ∑ y, H x y := by
    unfold Φ sm; rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro x _; rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro y _; simp only [H]; ring
  have hsym : ∀ x y, H x y = H y x := by
    intro x y; simp only [H]; rw [E_symm G x y]; unfold I; simp [eq_comm]
  have hRR : ∀ x ∈ R, ∀ y ∈ R, H x y = 0 := by
    intro x hx y hy; simp only [H]; rw [sw_R huv hd hx, sw_R huv hd hy]; ring
  have huu : H u u = 0 := by simp only [H, E_self]; ring
  have hvv : H v v = 0 := by simp only [H, E_self]; ring
  have huv' : H u v = 0 := by
    simp only [H]; rw [sw_u huv hd, sw_v huv hd]; unfold I; simp [eq_comm]
  have hvu : H v u = 0 := by rw [hsym]; exact huv'
  have hrow : ∀ x ∈ R, ∑ y, H x y = H u x + H v x := by
    intro x hx; rw [split _ huv, Finset.sum_eq_zero (hRR x hx), hsym x u, hsym x v]; ring
  rw [hΦ, split _ huv, split (H u) huv, split (H v) huv, Finset.sum_congr rfl hrow,
    huu, hvv, huv', hvu, Finset.sum_add_distrib]
  have e1 : ∑ y ∈ R, H u y = ∑ y ∈ R, E G u y * I (d y = d v) -
      ∑ y ∈ R, E G u y * I (d y = d u) := by
    rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro y hy
    simp only [H]; rw [sw_R huv hd hy, sw_u huv hd]; ring
  have e2 : ∑ y ∈ R, H v y = ∑ y ∈ R, E G v y * I (d y = d u) -
      ∑ y ∈ R, E G v y * I (d y = d v) := by
    rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro y hy
    simp only [H]; rw [sw_R huv hd hy, sw_v huv hd]; ring
  rw [e1, e2]; ring

end swap

lemma min_lt {τ x y : ℝ} (h : min τ x < min τ y) : x < τ ∧ x < y := by
  constructor
  · by_contra hc; push Not at hc
    have : min τ x = τ := min_eq_left hc
    rw [this] at h; exact absurd (min_le_left τ y) (not_le.mpr h)
  · by_contra hc; push Not at hc
    exact absurd (min_le_min_left τ hc) (not_le.mpr h)

/-- an improving swap strictly increases the potential when `τ ≤ 1/2` (Chauhan, Lenzner,
Molitor 2018, Theorem 1) -/
lemma Φ_increases {τ : ℝ} (hτ : τ ≤ 1 / 2) {d : V → Bool} {u v : V}
    (h : Improving G τ d u v) : Φ G d < Φ G (sw d u v) := by
  obtain ⟨hd, h1, h2⟩ := h
  have huv : u ≠ v := fun e => hd (by rw [e])
  have hΦ := Φ_sw (G := G) huv hd
  have du := dg_u (G := G) huv hd
  have dv := dg_v (G := G) huv hd
  set su := sm G d u (d u); set sv := sm G d v (d v)
  set tu := sm G (sw d u v) u (d v); set tv := sm G (sw d u v) v (d u)
  set e := E G u v
  have he : 0 ≤ e ∧ e ≤ 1 := by unfold e E I; split <;> omega
  have hnn : ∀ (d' : V → Bool) x c, 0 ≤ sm G d' x c := by
    intro d' x c; unfold sm; apply Finset.sum_nonneg; intro y _; unfold E I
    split <;> split <;> omega
  have su0 := hnn d u (d u); have sv0 := hnn d v (d v)
  have tu0 := hnn (sw d u v) u (d v); have tv0 := hnn (sw d u v) v (d u)
  unfold util at h1 h2
  obtain ⟨a1, a2⟩ := min_lt h1
  obtain ⟨b1, b2⟩ := min_lt h2
  -- degrees are positive
  have hdu : (0 : ℝ) < dg G u := by
    rcases lt_or_eq_of_le (show (0:ℤ) ≤ dg G u by omega) with h | h
    · exact_mod_cast h
    · exfalso; rw [← h] at b2; simp at b2
      have : (0:ℝ) ≤ (sv:ℝ) / (dg G v) := div_nonneg (by exact_mod_cast sv0)
        (by have : (0:ℤ) ≤ dg G v := by omega
            exact_mod_cast this)
      linarith
  have hdv : (0 : ℝ) < dg G v := by
    rcases lt_or_eq_of_le (show (0:ℤ) ≤ dg G v by omega) with h | h
    · exact_mod_cast h
    · exfalso; rw [← h] at a2; simp at a2
      have : (0:ℝ) ≤ (su:ℝ) / (dg G u) := div_nonneg (by exact_mod_cast su0) hdu.le
      linarith
  have c1 : 2 * su < dg G u := by
    have : (su:ℝ) / dg G u < 1 / 2 := by linarith
    rw [div_lt_iff₀ hdu] at this
    have : (2 * su : ℝ) < dg G u := by linarith
    exact_mod_cast this
  have c2 : 2 * sv < dg G v := by
    have : (sv:ℝ) / dg G v < 1 / 2 := by linarith
    rw [div_lt_iff₀ hdv] at this
    have : (2 * sv : ℝ) < dg G v := by linarith
    exact_mod_cast this
  rw [div_lt_div_iff₀ hdu hdv] at a2
  rw [div_lt_div_iff₀ hdv hdu] at b2
  by_contra hc
  have htu : tu = su := by omega
  have htv : tv = sv := by omega
  rw [htu] at b2; rw [htv] at a2
  linarith

/-- **Converse (Chauhan–Lenzner–Molitor).** For `τ ≤ 1/2`, on every finite graph and for every
number of agents of each type, a stable placement exists. -/
theorem exists_stable {τ : ℝ} (hτ : τ ≤ 1 / 2) (d₀ : V → Bool) :
    ∃ d : V → Bool, cnt d = cnt d₀ ∧ Stable G τ d := by
  obtain ⟨d, hd, hmax⟩ := Finset.exists_max_image
    (Finset.univ.filter fun d : V → Bool => cnt d = cnt d₀) (Φ G) ⟨d₀, by simp⟩
  refine ⟨d, by simpa using hd, fun u v h => ?_⟩
  have hc : cnt (sw d u v) = cnt d := by
    unfold cnt sw; exact Equiv.sum_comp (Equiv.swap u v) (fun w => I (d w = true))
  have := hmax (sw d u v) (by simp at hd ⊢; rw [hc, hd])
  exact absurd (Φ_increases G hτ h) (not_lt.mpr this)
end SwapGen


namespace SwapSch

/-- Vertices of `G j`: triangle `inl i`, pendants `inr (inl i)`, pair vertices `inr (inr (k,b))`. -/
abbrev V (j : ℕ) := Fin 3 ⊕ (Fin 3 ⊕ (Fin j × Bool))

def adjB {j : ℕ} : V j → V j → Bool
  | .inl i, .inl i' => decide (i ≠ i')
  | .inl i, .inr (.inl i') => decide (i = i')
  | .inr (.inl i'), .inl i => decide (i = i')
  | .inl _, .inr (.inr _) => true
  | .inr (.inr _), .inl _ => true
  | .inr (.inr (k, b)), .inr (.inr (k', b')) => decide (k = k' ∧ b ≠ b')
  | _, _ => false

/-- number of neighbours of `v` whose colour under `d` is `col` -/
def same {j : ℕ} (d : V j → Bool) (v : V j) (col : Bool) : ℕ :=
  ∑ w, if adjB v w = true ∧ d w = col then 1 else 0

def deg {j : ℕ} (v : V j) : ℕ := ∑ w, if adjB v w = true then 1 else 0

def cnt {j : ℕ} (d : V j → Bool) (col : Bool) : ℕ := ∑ w, if d w = col then 1 else 0

/-- utility `min τ (same-type fraction)` -/
noncomputable def util (τ : ℝ) (s d : ℕ) : ℝ := min τ ((s : ℝ) / d)

/-- colouring after agents at `u` and `v` swap -/
def sw {j : ℕ} (d : V j → Bool) (u v : V j) : V j → Bool := fun w => d (Equiv.swap u v w)

/-- the swap of the agents at `u` and `v` is improving: different types, both strictly gain -/
def Improving {j : ℕ} (τ : ℝ) (d : V j → Bool) (u v : V j) : Prop :=
  d u ≠ d v ∧
  util τ (same d u (d u)) (deg u) < util τ (same (sw d u v) v (d u)) (deg v) ∧
  util τ (same d v (d v)) (deg v) < util τ (same (sw d u v) u (d v)) (deg u)

def Stable {j : ℕ} (τ : ℝ) (d : V j → Bool) : Prop := ∀ u v, ¬ Improving τ d u v

def ind (p : Prop) [Decidable p] : ℕ := if p then 1 else 0

/-! ### counting lemmas -/

lemma sum_split {j : ℕ} (f : V j → ℕ) :
    ∑ w, f w = (f (.inl 0) + f (.inl 1) + f (.inl 2)) +
      (f (.inr (.inl 0)) + f (.inr (.inl 1)) + f (.inr (.inl 2))) +
      ∑ p : Fin j × Bool, f (.inr (.inr p)) := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fin.sum_univ_three, Fin.sum_univ_three]
  ring

def prc {j : ℕ} (d : V j → Bool) (col : Bool) : ℕ :=
  ∑ p : Fin j × Bool, if d (.inr (.inr p)) = col then 1 else 0

lemma cnt_eq {j : ℕ} (d : V j → Bool) (col : Bool) :
    cnt d col = (ind (d (.inl 0) = col) + ind (d (.inl 1) = col) + ind (d (.inl 2) = col)) +
      (ind (d (.inr (.inl 0)) = col) + ind (d (.inr (.inl 1)) = col) +
        ind (d (.inr (.inl 2)) = col)) + prc d col := by
  unfold cnt; rw [sum_split]; rfl

lemma same_tri {j : ℕ} (d : V j → Bool) (a b c : Fin 3) (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) (col : Bool) :
    same d (.inl a) col + ind (d (.inl a) = col) + ind (d (.inr (.inl b)) = col)
      + ind (d (.inr (.inl c)) = col) = cnt d col := by
  rw [cnt_eq]; unfold same; rw [sum_split]
  have hp : (∑ p : Fin j × Bool,
      (if adjB (.inl a : V j) (.inr (.inr p)) = true ∧ d (.inr (.inr p)) = col then 1 else 0))
      = prc d col := by
    unfold prc; apply Finset.sum_congr rfl; intro p _; simp [adjB]
  rw [hp]
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all [adjB, ind] <;> omega

lemma same_pen {j : ℕ} (d : V j → Bool) (i : Fin 3) (col : Bool) :
    same d (.inr (.inl i)) col = ind (d (.inl i) = col) := by
  unfold same; rw [sum_split]
  have hp : (∑ p : Fin j × Bool,
      (if adjB (.inr (.inl i) : V j) (.inr (.inr p)) = true ∧ d (.inr (.inr p)) = col
        then 1 else 0)) = 0 := by
    apply Finset.sum_eq_zero; intro p _; simp [adjB]
  rw [hp]; fin_cases i <;> simp [adjB, ind]

lemma same_pr {j : ℕ} (d : V j → Bool) (k : Fin j) (b : Bool) (col : Bool) :
    same d (.inr (.inr (k, b))) col = ind (d (.inl 0) = col) + ind (d (.inl 1) = col)
      + ind (d (.inl 2) = col) + ind (d (.inr (.inr (k, !b))) = col) := by
  unfold same; rw [sum_split]
  have hp : (∑ p : Fin j × Bool,
      (if adjB (.inr (.inr (k, b)) : V j) (.inr (.inr p)) = true ∧ d (.inr (.inr p)) = col
        then 1 else 0)) = ind (d (.inr (.inr (k, !b))) = col) := by
    rw [Finset.sum_eq_single (k, !b)]
    · simp [adjB, ind]
    · rintro ⟨k', b'⟩ _ hne
      simp only [adjB]
      by_cases hk : k = k'
      · subst hk
        have : b' = b := by
          cases b <;> cases b' <;> simp_all
        subst this; simp
      · simp [hk]
    · simp
  rw [hp]; simp [adjB, ind]

lemma deg_tri {j : ℕ} (i : Fin 3) : deg (.inl i : V j) = 2 * j + 3 := by
  unfold deg; rw [sum_split]
  have hp : (∑ p : Fin j × Bool, (if adjB (.inl i : V j) (.inr (.inr p)) = true then 1 else 0))
      = 2 * j := by
    simp [adjB]; ring
  rw [hp]; fin_cases i <;> simp [adjB] <;> ring

lemma deg_pen {j : ℕ} (i : Fin 3) : deg (.inr (.inl i) : V j) = 1 := by
  unfold deg; rw [sum_split]
  have hp : (∑ p : Fin j × Bool,
      (if adjB (.inr (.inl i) : V j) (.inr (.inr p)) = true then 1 else 0)) = 0 := by
    simp [adjB]
  rw [hp]; fin_cases i <;> simp [adjB]

lemma deg_pr {j : ℕ} (k : Fin j) (b : Bool) : deg (.inr (.inr (k, b)) : V j) = 4 := by
  have := same_pr (fun _ => true) k b true
  unfold same at this; unfold deg; simpa [ind] using this

lemma cnt_sw {j : ℕ} (d : V j → Bool) (u v : V j) (col : Bool) :
    cnt (sw d u v) col = cnt d col := by
  unfold cnt sw
  exact Equiv.sum_comp (Equiv.swap u v) (fun w => if d w = col then 1 else 0)

lemma cnt_total {j : ℕ} (d : V j → Bool) : cnt d true + cnt d false = 2 * j + 6 := by
  unfold cnt; rw [← Finset.sum_add_distrib]
  have : ∀ w : V j, ((if d w = true then 1 else 0) + (if d w = false then 1 else 0) : ℕ) = 1 := by
    intro w; cases d w <;> simp
  simp only [this, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
  simp [Fintype.card_sum, Fintype.card_prod]; ring

lemma cnt_both {j : ℕ} (d : V j → Bool) (h : cnt d true = j + 3) (col : Bool) :
    cnt d col = j + 3 := by
  have := cnt_total d; cases col <;> omega

/-! ### real arithmetic -/

lemma gain {τ a b : ℝ} (hb : b < τ) (hab : b < a) : min τ b < min τ a :=
  lt_of_le_of_lt (min_le_right _ _) (lt_min hb hab)

/-- the main inequality chain: the threshold `(j+2)/(2j+3)` exceeds `1/2` -/
lemma half_lt (j : ℕ) : (1 : ℝ) / 2 < ((j : ℝ) + 2) / (2 * j + 3) := by
  rw [div_lt_div_iff₀ (by norm_num) (by positivity)]; linarith

lemma tri_lt {j : ℕ} {τ : ℝ} (hτ : ((j : ℝ) + 2) / (2 * j + 3) < τ) {s : ℕ} (hs : s ≤ j + 2) :
    (s : ℝ) / (2 * j + 3) < τ := by
  refine lt_of_le_of_lt ?_ hτ
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast hs


/-! ### the four swaps -/

variable {j : ℕ}

local notation "T" i => (Sum.inl i : V _)
local notation "P" i => (Sum.inr (Sum.inl i) : V _)
local notation "Q" k "," b => (Sum.inr (Sum.inr (k, b)) : V _)

lemma ind_le (p : Prop) [Decidable p] : ind p ≤ 1 := by unfold ind; split <;> omega

lemma tau_pos {τ : ℝ} (hτ : ((j : ℝ) + 2) / (2 * j + 3) < τ) : (1:ℝ)/2 < τ :=
  lt_trans (half_lt j) hτ

/-- (A) an unhappy pendant at `i` swaps with another triangle vertex `i'` of `i`'s colour -/
lemma swapA {τ : ℝ} (hτ : ((j : ℝ) + 2) / (2 * j + 3) < τ) (d : V j → Bool)
    (hd : cnt d true = j + 3) (i i' i'' : Fin 3) (h1 : i ≠ i') (h2 : i ≠ i'') (h3 : i' ≠ i'')
    (hp : d (P i) ≠ d (T i)) (ht : d (T i') = d (T i)) :
    Improving τ d (P i) (T i') := by
  have hτ2 := tau_pos hτ
  refine ⟨by rw [ht]; exact hp, ?_, ?_⟩
  · -- the pendant agent moves into the triangle
    have e1 := same_tri (sw d (P i) (T i')) i' i i'' (Ne.symm h1) h3 h2 (d (P i))
    rw [cnt_sw, cnt_both d hd] at e1
    have hs1 : sw d (P i) (T i') (T i') = d (P i) := by simp [sw, Equiv.swap_apply_of_ne_of_ne]
    have hs2 : sw d (P i) (T i') (P i) = d (T i') := by simp [sw, Equiv.swap_apply_of_ne_of_ne]
    have hs3 : sw d (P i) (T i') (P i'') = d (P i'') := by
      simp [sw, Equiv.swap_apply_of_ne_of_ne, Equiv.swap_apply_of_ne_of_ne, Ne.symm h2]
    rw [hs1, hs2] at e1
    rw [hs3] at e1
    have hi1 : ind (d (P i) = d (P i)) = 1 := by simp [ind]
    have hi2 : ind (d (T i') = d (P i)) = 0 := by rw [ht]; simp [ind, Ne.symm hp]
    have := ind_le (d (P i'') = d (P i))
    have hold : same d (P i) (d (P i)) = 0 := by rw [same_pen]; simp [ind, Ne.symm hp]
    unfold util; rw [hold, deg_pen, deg_tri]
    apply gain (by simp; linarith)
    have : (j : ℝ) + 1 ≤ (same (sw d (P i) (T i')) (T i') (d (P i)) : ℝ) := by
      have : j + 1 ≤ same (sw d (P i) (T i')) (T i') (d (P i)) := by omega
      exact_mod_cast this
    simp; apply div_pos (by linarith) (by positivity)
  · -- the triangle agent moves to the pendant
    have e1 := same_tri d i' i i'' (Ne.symm h1) h3 h2 (d (T i'))
    rw [cnt_both d hd] at e1
    have hi : ind (d (T i') = d (T i')) = 1 := by simp [ind]
    have hnew : same (sw d (P i) (T i')) (P i) (d (T i')) = 1 := by
      rw [same_pen]; simp [sw, Equiv.swap_apply_of_ne_of_ne, Equiv.swap_apply_of_ne_of_ne, h1, ind, ht]
    unfold util; rw [hnew, deg_pen, deg_tri]
    have hle : same d (T i') (d (T i')) ≤ j + 2 := by omega
    have hlt := tri_lt hτ hle
    push_cast
    apply gain hlt
    simp
    rw [div_lt_one (by positivity)]
    have : (same d (T i') (d (T i')) : ℝ) ≤ j + 2 := by exact_mod_cast hle
    linarith


lemma sum3 (f : Fin 3 → ℕ) (a b c : Fin 3) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    f 0 + f 1 + f 2 = f a + f b + f c := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all <;> omega

lemma bool_eq_of_ne {x y col : Bool} (hx : x ≠ col) (hy : y ≠ col) : x = y := by
  cases x <;> cases y <;> cases col <;> simp_all

/-- (B) one-coloured triangle and pendants: a triangle agent swaps with an opposite pair vertex -/
lemma swapB {τ : ℝ} (hτ : ((j : ℝ) + 2) / (2 * j + 3) < τ) (d : V j → Bool)
    (hd : cnt d true = j + 3) (col : Bool)
    (t0 : d (T 0) = col) (t1 : d (T 1) = col) (t2 : d (T 2) = col)
    (p1 : d (P 1) = col) (p2 : d (P 2) = col) (k : Fin j) (b : Bool)
    (hq : d (Q k, b) ≠ col) : Improving τ d (T 0) (Q k, b) := by
  have hτ2 := tau_pos hτ
  refine ⟨by rw [t0]; exact Ne.symm hq, ?_, ?_⟩
  · have e1 := same_tri d 0 1 2 (by decide) (by decide) (by decide) col
    rw [cnt_both d hd, t0, p1, p2] at e1
    simp only [ind, if_true] at e1
    have hold : same d (T 0) (d (T 0)) = j := by rw [t0]; omega
    have hnew : 2 ≤ same (sw d (T 0) (Q k, b)) (Q k, b) (d (T 0)) := by
      rw [same_pr, t0]; simp [sw, Equiv.swap_apply_of_ne_of_ne, Equiv.swap_apply_of_ne_of_ne, ind, hq, t1, t2]
    unfold util; rw [hold, deg_tri, deg_pr]
    have hn : (2:ℝ) ≤ same (sw d (T 0) (Q k, b)) (Q k, b) (d (T 0)) := by exact_mod_cast hnew
    have hj : (j:ℝ) / (2 * j + 3) < 1 / 2 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
    push_cast
    apply gain (by linarith)
    calc (j:ℝ) / (2 * j + 3) < 1 / 2 := hj
      _ ≤ _ := by rw [le_div_iff₀ (by norm_num)]; linarith
  · set q := d (Q k, b) with hqd
    have hold : same d (Q k, b) q ≤ 1 := by
      rw [same_pr]; simp [ind, t0, t1, t2, Ne.symm hq]; split <;> omega
    have e1 := same_tri (sw d (T 0) (Q k, b)) 0 1 2 (by decide) (by decide) (by decide) q
    rw [cnt_sw, cnt_both d hd] at e1
    have hs1 : sw d (T 0) (Q k, b) (T 0) = q := by simp [sw, Equiv.swap_apply_of_ne_of_ne, hqd]
    have hs2 : sw d (T 0) (Q k, b) (P 1) = col := by simp [sw, Equiv.swap_apply_of_ne_of_ne, p1]
    have hs3 : sw d (T 0) (Q k, b) (P 2) = col := by simp [sw, Equiv.swap_apply_of_ne_of_ne, p2]
    rw [hs1, hs2, hs3] at e1
    simp [ind, Ne.symm hq] at e1
    unfold util; rw [deg_tri, deg_pr]
    have ho : (same d (Q k, b) q : ℝ) ≤ 1 := by exact_mod_cast hold
    have hnew : same (sw d (T 0) (Q k, b)) (T 0) q = j + 2 := by omega
    rw [hnew]; push_cast
    have h4 : (same d (Q k, b) q : ℝ) / 4 ≤ 1 / 4 := by linarith
    apply gain (by linarith)
    calc (same d (Q k, b) q : ℝ) / 4 ≤ 1 / 4 := h4
      _ < 1 / 2 := by norm_num
      _ < _ := half_lt j

/-- (C) triangle `col,col,¬col` with a mixed pair: triangle vertex `a` swaps with the
opposite-coloured end of the pair -/
lemma swapC {τ : ℝ} (hτ : ((j : ℝ) + 2) / (2 * j + 3) < τ) (d : V j → Bool)
    (hd : cnt d true = j + 3) (col : Bool) (a b c : Fin 3) (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) (ta : d (T a) = col) (tb : d (T b) = col) (tc : d (T c) ≠ col)
    (pb : d (P b) = col) (k : Fin j) (β : Bool)
    (hq : d (Q k, β) ≠ col) (hq' : d (Q k, !β) = col) : Improving τ d (T a) (Q k, β) := by
  have hτ2 := tau_pos hτ
  have hne : (Q k, !β) ≠ (Q k, β) := by simp
  refine ⟨by rw [ta]; exact Ne.symm hq, ?_, ?_⟩
  · have e1 := same_tri d a b c hab hac hbc col
    rw [cnt_both d hd, ta, pb] at e1
    have := ind_le (d (P c) = col)
    simp only [ind, if_true] at e1
    have hold : same d (T a) (d (T a)) ≤ j + 1 := by rw [ta]; unfold ind at this; omega
    have hnew : same (sw d (T a) (Q k, β)) (Q k, β) (d (T a)) = 2 := by
      rw [same_pr, ta]
      rw [sum3 (fun i => ind (sw d (T a) (Q k, β) (T i) = col)) a b c hab hac hbc]
      simp [sw, Equiv.swap_apply_of_ne_of_ne, Equiv.swap_apply_of_ne_of_ne, ind, hq, tb, tc, hab.symm, hac.symm, hq']
    unfold util; rw [hnew, deg_tri, deg_pr]
    have ho : (same d (T a) (d (T a)) : ℝ) ≤ j + 1 := by exact_mod_cast hold
    have hj : (same d (T a) (d (T a)) : ℝ) / (2 * j + 3) < 1 / 2 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
    push_cast
    apply gain (by linarith)
    norm_num; linarith
  · set q := d (Q k, β) with hqd
    have hold : same d (Q k, β) q = 1 := by
      rw [same_pr]
      rw [sum3 (fun i => ind (d (T i) = q)) a b c hab hac hbc]
      have : d (T c) = q := bool_eq_of_ne tc hq
      simp [ind, ta, tb, this, Ne.symm hq, hq']
    have e1 := same_tri (sw d (T a) (Q k, β)) a b c hab hac hbc q
    rw [cnt_sw, cnt_both d hd] at e1
    have hs1 : sw d (T a) (Q k, β) (T a) = q := by simp [sw, Equiv.swap_apply_of_ne_of_ne, hqd]
    have hs2 : sw d (T a) (Q k, β) (P b) = col := by simp [sw, Equiv.swap_apply_of_ne_of_ne, pb]
    rw [hs1, hs2] at e1
    have := ind_le (sw d (T a) (Q k, β) (P c) = q)
    simp [ind, Ne.symm hq] at e1
    unfold ind at this
    have hnew : j + 1 ≤ same (sw d (T a) (Q k, β)) (T a) q := by omega
    unfold util; rw [hold, deg_tri, deg_pr]
    have hn : (j:ℝ) + 1 ≤ same (sw d (T a) (Q k, β)) (T a) q := by exact_mod_cast hnew
    push_cast
    apply gain (by linarith)
    rw [div_lt_div_iff₀ (by norm_num) (by positivity)]; nlinarith

/-- (D) triangle `col,col,¬col`, all pendants `col`, a one-coloured `¬col` pair: the unhappy
pendant at `c` swaps with an end of that pair (this is where `τ > 1/2` is used) -/
lemma swapD {τ : ℝ} (hτ : ((j : ℝ) + 2) / (2 * j + 3) < τ) (d : V j → Bool)
    (col : Bool) (a b c : Fin 3) (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) (ta : d (T a) = col) (tb : d (T b) = col) (tc : d (T c) ≠ col)
    (pc : d (P c) = col) (k : Fin j) (β : Bool)
    (hq : d (Q k, β) ≠ col) (hq' : d (Q k, !β) ≠ col) : Improving τ d (P c) (Q k, β) := by
  have hτ2 := tau_pos hτ
  refine ⟨by rw [pc]; exact Ne.symm hq, ?_, ?_⟩
  · have hold : same d (P c) (d (P c)) = 0 := by rw [same_pen, pc]; simp [ind, tc]
    have hnew : same (sw d (P c) (Q k, β)) (Q k, β) (d (P c)) = 2 := by
      rw [same_pr, pc]
      rw [sum3 (fun i => ind (sw d (P c) (Q k, β) (T i) = col)) a b c hab hac hbc]
      simp [sw, Equiv.swap_apply_of_ne_of_ne, Equiv.swap_apply_of_ne_of_ne, ind, ta, tb, tc, hq']
    unfold util; rw [hold, hnew, deg_pen, deg_pr]
    apply gain (by norm_num; linarith); norm_num
  · set q := d (Q k, β) with hqd
    have htc : d (T c) = q := bool_eq_of_ne tc hq
    have hq'' : d (Q k, !β) = q := bool_eq_of_ne hq' hq
    have hold : same d (Q k, β) q = 2 := by
      rw [same_pr]
      rw [sum3 (fun i => ind (d (T i) = q)) a b c hab hac hbc]
      simp [ind, ta, tb, htc, Ne.symm hq, hq'']
    have hnew : same (sw d (P c) (Q k, β)) (P c) q = 1 := by
      rw [same_pen]; simp [sw, Equiv.swap_apply_of_ne_of_ne, ind, htc]
    unfold util; rw [hold, hnew, deg_pen, deg_pr]
    apply gain (by norm_num; linarith); norm_num


lemma exists_pr {d : V j → Bool} {col : Bool} (h : 0 < prc d col) :
    ∃ k β, d (Q k, β) = col := by
  unfold prc at h
  obtain ⟨⟨k, β⟩, _, hp⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.pos_iff_ne_zero.mp h)
  exact ⟨k, β, by by_contra hc; simp [hc] at hp⟩

lemma tri_split (d : V j → Bool) (col : Bool) (a b c : Fin 3) (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) : cnt d col =
      (ind (d (T a) = col) + ind (d (T b) = col) + ind (d (T c) = col)) +
      (ind (d (P a) = col) + ind (d (P b) = col) + ind (d (P c) = col)) + prc d col := by
  rw [cnt_eq, sum3 (fun i => ind (d (T i) = col)) a b c hab hac hbc,
    sum3 (fun i => ind (d (P i) = col)) a b c hab hac hbc]

/-- triangle coloured `col, col, ¬col` (at `a, b, c`): never stable for even `j` -/
lemma not_stable_mixed {τ : ℝ} (hj : Even j) (hτ : ((j : ℝ) + 2) / (2 * j + 3) < τ)
    (d : V j → Bool) (hd : cnt d true = j + 3) (col : Bool) (a b c : Fin 3) (hab : a ≠ b)
    (hac : a ≠ c) (hbc : b ≠ c) (ta : d (T a) = col) (tb : d (T b) = col)
    (tc : d (T c) ≠ col) : ¬ Stable τ d := by
  intro hs
  have pa : d (P a) = col := by
    by_contra h
    exact hs _ _ (swapA hτ d hd a b c hab hac hbc (by rw [ta]; exact h) (tb.trans ta.symm))
  have pb : d (P b) = col := by
    by_contra h
    exact hs _ _ (swapA hτ d hd b a c (Ne.symm hab) hbc hac (by rw [tb]; exact h)
      (ta.trans tb.symm))
  by_cases hmix : ∃ k β, d (Q k, β) ≠ col ∧ d (Q k, !β) = col
  · obtain ⟨k, β, h1, h2⟩ := hmix
    exact hs _ _ (swapC hτ d hd col a b c hab hac hbc ta tb tc pb k β h1 h2)
  push Not at hmix
  have heven : Even (prc d col) := by
    unfold prc; rw [Fintype.sum_prod_type]
    apply Finset.even_sum; intro k _
    rw [Fintype.sum_bool]
    by_cases h : d (Q k, true) = col
    · have : d (Q k, false) = col := by
        by_contra h'; exact hmix k false h' h
      simp [h, this]
    · have : d (Q k, false) ≠ col := by
        intro h'; exact hmix k true h h'
      simp [h, this]
  have e := tri_split d col a b c hab hac hbc
  rw [cnt_both d hd, ta, tb, pa, pb] at e
  by_cases pc : d (P c) = col
  · have e' := tri_split d (d (T c)) a b c hab hac hbc
    rw [cnt_both d hd, ta, tb, pa, pb, pc] at e'
    have hx : ind (col = d (T c)) = 0 := by simp [ind, Ne.symm tc]
    have hy : ind (d (T c) = d (T c)) = 1 := by simp [ind]
    rw [hx, hy] at e'
    obtain ⟨k, β, hk⟩ := exists_pr (d := d) (col := d (T c)) (by omega)
    have hk' : d (Q k, β) ≠ col := by rw [hk]; exact tc
    exact hs _ _ (swapD hτ d col a b c hab hac hbc ta tb tc pc k β hk' (hmix k β hk'))
  · simp [ind, tc, pc] at e
    obtain ⟨r, hr⟩ := heven; obtain ⟨s, hs'⟩ := hj
    omega

/-- one-coloured triangle: never stable -/
lemma not_stable_mono {τ : ℝ} (hτ : ((j : ℝ) + 2) / (2 * j + 3) < τ)
    (d : V j → Bool) (hd : cnt d true = j + 3) (col : Bool)
    (t0 : d (T 0) = col) (t1 : d (T 1) = col) (t2 : d (T 2) = col) : ¬ Stable τ d := by
  intro hs
  have hp : ∀ i i' i'' : Fin 3, i ≠ i' → i ≠ i'' → i' ≠ i'' → d (T i) = col → d (T i') = col →
      d (P i) = col := by
    intro i i' i'' h1 h2 h3 hi hi'
    by_contra h
    exact hs _ _ (swapA hτ d hd i i' i'' h1 h2 h3 (by rw [hi]; exact h) (hi'.trans hi.symm))
  have p0 := hp 0 1 2 (by decide) (by decide) (by decide) t0 t1
  have p1 := hp 1 0 2 (by decide) (by decide) (by decide) t1 t0
  have p2 := hp 2 0 1 (by decide) (by decide) (by decide) t2 t0
  have e := cnt_eq d (!col)
  rw [cnt_both d hd, t0, t1, t2, p0, p1, p2] at e
  simp [ind] at e
  obtain ⟨k, β, hk⟩ := exists_pr (d := d) (col := !col) (by omega)
  exact hs _ _ (swapB hτ d hd col t0 t1 t2 p1 p2 k β (by rw [hk]; cases col <;> simp))

/-- **Main theorem.** For even `j`, every balanced placement on `G j` (`j + 3` agents of each
type) admits an improving swap whenever `τ > (j+2)/(2j+3)`. -/
theorem no_stable (j : ℕ) (hj : Even j) (τ : ℝ) (hτ : ((j : ℝ) + 2) / (2 * j + 3) < τ)
    (d : V j → Bool) (hd : cnt d true = j + 3) : ¬ Stable τ d := by
  rcases h0 : d (T 0) <;> rcases h1 : d (T 1) <;> rcases h2 : d (T 2)
  · exact not_stable_mono hτ d hd false h0 h1 h2
  · exact not_stable_mixed hj hτ d hd false 0 1 2 (by decide) (by decide) (by decide) h0 h1
      (by simp [h2])
  · exact not_stable_mixed hj hτ d hd false 0 2 1 (by decide) (by decide) (by decide) h0 h2
      (by simp [h1])
  · exact not_stable_mixed hj hτ d hd true 1 2 0 (by decide) (by decide) (by decide) h1 h2
      (by simp [h0])
  · exact not_stable_mixed hj hτ d hd false 1 2 0 (by decide) (by decide) (by decide) h1 h2
      (by simp [h0])
  · exact not_stable_mixed hj hτ d hd true 0 2 1 (by decide) (by decide) (by decide) h0 h2
      (by simp [h1])
  · exact not_stable_mixed hj hτ d hd true 0 1 2 (by decide) (by decide) (by decide) h0 h1
      (by simp [h2])
  · exact not_stable_mono hτ d hd true h0 h1 h2


/-! ### sanity facts about the graph and the corollary -/

lemma adjB_symm (v w : V j) : adjB v w = adjB w v := by
  rcases v with i | i | ⟨k, b⟩ <;> rcases w with i' | i' | ⟨k', b'⟩ <;>
    simp [adjB, eq_comm, and_comm]

lemma adjB_irrefl (v : V j) : adjB v v = false := by
  rcases v with i | i | ⟨k, b⟩ <;> simp [adjB]

/-- `G j` is connected: every vertex is `T 0`, a neighbour of `T 0`, or a neighbour of a
neighbour of `T 0`. -/
lemma connected (v : V j) :
    v = (T 0) ∨ adjB (T 0) v = true ∨
      ∃ w : V j, adjB (T 0) w = true ∧ adjB w v = true := by
  rcases v with i | i | ⟨k, b⟩
  · fin_cases i <;> simp [adjB]
  · fin_cases i
    · right; left; simp [adjB]
    · right; right; exact ⟨T 1, by simp [adjB]⟩
    · right; right; exact ⟨T 2, by simp [adjB]⟩
  · right; left; simp [adjB]

/-- balanced placements exist (so the theorem is not vacuous) -/
lemma exists_balanced : ∃ d : V j → Bool, cnt d true = j + 3 := by
  refine ⟨fun v => match v with
    | .inl _ => true | .inr (.inl _) => false | .inr (.inr (_, b)) => b, ?_⟩
  rw [cnt_eq]; unfold prc
  rw [Fintype.sum_prod_type]; simp [ind]; ring

/-- **Corollary.** For every `τ > 1/2` there is a connected graph (`G j`, `j` even) on which no
balanced placement is stable. -/
theorem no_stable_of_gt_half (τ : ℝ) (hτ : 1 / 2 < τ) :
    ∃ j : ℕ, Even j ∧ ∀ d : V j → Bool, cnt d true = j + 3 → ¬ Stable τ d := by
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / (τ - 1 / 2))
  refine ⟨2 * N, even_two_mul N, fun d hd => no_stable _ (even_two_mul N) τ ?_ d hd⟩
  have hε : 0 < τ - 1 / 2 := by linarith
  have hN' : (1 : ℝ) < N * (τ - 1 / 2) := by
    rw [div_lt_iff₀ hε] at hN; linarith
  push_cast
  rw [div_lt_iff₀ (by positivity)]
  have hN0 : (0:ℝ) ≤ N := by positivity
  nlinarith

end SwapSch

/-! ## Bridge: the family as a simple graph, and the threshold theorem -/

namespace SwapSch

def Gj (j : ℕ) : SimpleGraph (V j) where
  Adj v w := adjB v w = true
  symm := ⟨fun v w h => by rw [adjB_symm]; exact h⟩
  loopless := ⟨fun v h => by rw [adjB_irrefl] at h; exact Bool.false_ne_true h⟩

instance (j : ℕ) : DecidableRel (Gj j).Adj := fun v w =>
  inferInstanceAs (Decidable (adjB v w = true))

lemma sm_eq {j : ℕ} (d : V j → Bool) (x : V j) (col : Bool) :
    SwapGen.sm (Gj j) d x col = (same d x col : ℤ) := by
  unfold SwapGen.sm SwapGen.E SwapGen.I same
  push_cast
  apply Finset.sum_congr rfl; intro y _
  by_cases h1 : adjB x y = true <;> by_cases h2 : d y = col <;> simp [Gj, h1, h2]

lemma dg_eq {j : ℕ} (x : V j) : SwapGen.dg (Gj j) x = (deg x : ℤ) := by
  unfold SwapGen.dg SwapGen.E SwapGen.I deg
  push_cast
  apply Finset.sum_congr rfl; intro y _
  by_cases h1 : adjB x y = true <;> simp [Gj, h1]

lemma stable_iff {j : ℕ} (τ : ℝ) (d : V j → Bool) :
    SwapGen.Stable (Gj j) τ d ↔ Stable τ d := by
  unfold SwapGen.Stable Stable SwapGen.Improving Improving SwapGen.util util SwapGen.sw sw
  simp only [sm_eq, dg_eq, Int.cast_natCast]

lemma cnt_eq_gen {j : ℕ} (d : V j → Bool) : SwapGen.cnt d = (cnt d true : ℤ) := by
  unfold SwapGen.cnt SwapGen.I cnt; push_cast; rfl

/-- **Threshold theorem.** In two-type swap Schelling games with tolerance `τ`, a stable
placement exists on every finite graph for every numbers of agents of the two types if and only
if `τ ≤ 1/2`. -/
theorem threshold (τ : ℝ) :
    (∀ (W : Type) [Fintype W] [DecidableEq W] (G : SimpleGraph W) [DecidableRel G.Adj]
      (d₀ : W → Bool), ∃ d, SwapGen.cnt d = SwapGen.cnt d₀ ∧ SwapGen.Stable G τ d) ↔
    τ ≤ 1 / 2 := by
  constructor
  · intro h
    by_contra hτ; push Not at hτ
    obtain ⟨j, hj, hno⟩ := no_stable_of_gt_half τ hτ
    obtain ⟨d₀, hd₀⟩ := exists_balanced (j := j)
    obtain ⟨d, hc, hs⟩ := h (V j) (Gj j) d₀
    rw [cnt_eq_gen, cnt_eq_gen, hd₀] at hc
    exact hno d (by exact_mod_cast hc) ((stable_iff τ d).mp hs)
  · intro hτ W _ _ G _ d₀
    exact SwapGen.exists_stable G hτ d₀

end SwapSch
