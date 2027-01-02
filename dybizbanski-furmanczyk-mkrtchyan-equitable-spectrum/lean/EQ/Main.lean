import EQ.Defs
import EQ.Level
import EQ.Arith

namespace EQ
open Finset

variable {n k t : ℕ}

/-- Parent of a level-`(h+1)` vertex. -/
def par {h : ℕ} (x : Lev n k (h + 1)) : Lev n k h := (x.1, fun i => x.2 (Fin.castSucc i))
/-- Last letter `(a, b)` of a level-`(h+1)` vertex. -/
def lastL {h : ℕ} (x : Lev n k (h + 1)) : Fin (k - 1) × Fin (n - 1) := x.2 (Fin.last h)

lemma lev_ext {h : ℕ} (x y : Lev n k (h + 1)) (hp : par x = par y) (hl : lastL x = lastL y) :
    x = y := by
  obtain ⟨r, w⟩ := x; obtain ⟨r', w'⟩ := y
  simp only [par, lastL, Prod.mk.injEq] at hp hl
  obtain ⟨rfl, hw⟩ := hp
  refine Prod.ext rfl ?_
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · exact hl
  · exact congrFun hw j

/-- `Lev (h+1) ≃ Lev h × (letters)`. -/
def levEquiv (h : ℕ) : Lev n k (h + 1) ≃ Lev n k h × (Fin (k - 1) × Fin (n - 1)) where
  toFun x := (par x, lastL x)
  invFun p := (p.1.1, Fin.snoc p.1.2 p.2)
  left_inv x := lev_ext _ _ (by simp [par]) (by simp [lastL])
  right_inv p := by
    obtain ⟨⟨r, w⟩, ab⟩ := p
    simp [par, lastL]

lemma card_lev (h : ℕ) : Fintype.card (Lev n k h) = n * ((k - 1) * (n - 1)) ^ h := by
  simp [Lev]

/-- Number of vertices on levels `0..h`. -/
def NN (n k h : ℕ) : ℕ := ∑ i ∈ range (h + 1), Fintype.card (Lev n k i)

/-- Invariant after colouring levels `0..h`. -/
structure Inv (n k t h : ℕ) (κ : (i : ℕ) → Lev n k i → Fin t) : Prop where
  root : Function.Injective (κ 0)
  child : ∀ i < h, ∀ x : Lev n k (i + 1), κ (i + 1) x ≠ κ i (par x)
  sib : ∀ i < h, ∀ x y : Lev n k (i + 1), par x = par y → (lastL x).1 = (lastL y).1 →
    κ (i + 1) x = κ (i + 1) y → x = y
  cnt : ∀ j : Fin t, ∑ i ∈ range (h + 1), #(univ.filter (fun x : Lev n k i => κ i x = j)) =
    (NN n k h + j) / t
  top : ∀ j : Fin t, #(univ.filter (fun x : Lev n k h => κ h x = j)) ≤
    (Fintype.card (Lev n k h) + t - 1) / t

lemma inv_zero (hn : 2 ≤ n) (ht : n ≤ t) :
    ∃ κ : (i : ℕ) → Lev n k i → Fin t, Inv n k t 0 κ := by
  classical
  let κ : (i : ℕ) → Lev n k i → Fin t := fun i x => ⟨t - n + x.1, by omega⟩
  have hcount : ∀ j : Fin t, #(univ.filter (fun x : Lev n k 0 => κ 0 x = j)) =
      if t - n ≤ (j : ℕ) then 1 else 0 := by
    intro j
    split_ifs with hj
    · rw [card_eq_one]
      refine ⟨(⟨j - (t - n), by omega⟩, fun i => i.elim0), ?_⟩
      ext ⟨r, f⟩
      simp only [mem_filter, mem_univ, true_and, mem_singleton, κ, Fin.ext_iff, Prod.mk.injEq]
      constructor
      · intro h; exact ⟨by omega, funext fun i => i.elim0⟩
      · rintro ⟨h, -⟩; omega
    · rw [card_eq_zero, filter_eq_empty_iff]
      intro x _ h
      simp only [κ, Fin.ext_iff] at h; omega
  have hval : ∀ j : Fin t, (n + (j : ℕ)) / t = if t - n ≤ (j : ℕ) then 1 else 0 := by
    intro j
    have := j.2
    split_ifs with hj
    · exact Nat.div_eq_of_lt_le (by omega) (by omega)
    · exact Nat.div_eq_of_lt (by omega)
  refine ⟨κ, ⟨?_, fun i hi => absurd hi (Nat.not_lt_zero _),
    fun i hi => absurd hi (Nat.not_lt_zero _), ?_, ?_⟩⟩
  · rintro ⟨r, f⟩ ⟨r', f'⟩ h
    have h' : (r : ℕ) = r' := by
      have := congrArg Fin.val h; simp only [κ] at this; omega
    exact Prod.ext (Fin.ext h') (funext fun i => i.elim0)
  · intro j
    simp only [zero_add, range_one, sum_singleton, NN, card_lev, pow_zero, mul_one]
    rw [hcount, hval]
  · intro j
    rw [hcount, card_lev, pow_zero, mul_one]
    split_ifs
    · exact (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
    · exact Nat.zero_le _

lemma inv_succ (hn : 2 ≤ n) (hk : 2 ≤ k) (ht : n ≤ t) (h : ℕ)
    (κ : (i : ℕ) → Lev n k i → Fin t) (hI : Inv n k t h κ) :
    ∃ κ' : (i : ℕ) → Lev n k i → Fin t, Inv n k t (h + 1) κ' := by
  classical
  have ht0 : 0 < t := by omega
  set N := NN n k h with hN
  set P := Fintype.card (Lev n k h) with hP
  set D := (k - 1) * (n - 1) * P with hD
  have hcardD : Fintype.card (Lev n k (h + 1)) = D := by
    rw [hD, hP, card_lev, card_lev, pow_succ]; ring
  let y : Fin t → ℕ := fun j => (N + D + j) / t - (N + j) / t
  have hmono : ∀ j : Fin t, (N + j) / t ≤ (N + D + j) / t :=
    fun j => Nat.div_le_div_right (by omega)
  have hysum : ∑ j, y j = (k - 1) * (n - 1) * P := by
    simp only [y]
    rw [Finset.sum_tsub_distrib _ (fun j _ => hmono j), hermite t ht0, hermite t ht0]
    omega
  have hY : ∀ j, y j ≤ (D + t - 1) / t := by
    intro j
    show (N + D + j) / t - (N + j) / t ≤ (D + t - 1) / t
    have h1 := div_add_le (N + j) D t ht0
    rw [show N + (j : ℕ) + D = N + D + j by ring] at h1
    exact Nat.sub_le_iff_le_add'.mpr h1
  have hPn : n ≤ P := by
    rw [hP, card_lev]
    have : 1 ≤ ((k - 1) * (n - 1)) ^ h := Nat.one_le_pow _ _ (Nat.mul_pos (by omega) (by omega))
    nlinarith
  have hkey := key (k - 1) n t P hn ht (by rw [hP, card_lev]; exact dvd_mul_right _ _) hPn
  have hgale := gale_of_bounds (K := k - 1) (n := n) (by omega) (κ h) y _ _ hysum hY hI.top
    (by rw [← hP]; exact hkey)
  obtain ⟨g, hg0, hg1, hg2⟩ := level_step hn hk ht (κ h) y hysum hgale
  let new : Lev n k (h + 1) → Fin t := fun x => g (par x) (lastL x)
  have hnewcnt : ∀ j, #(univ.filter (fun x : Lev n k (h + 1) => new x = j)) = y j := by
    intro j
    rw [← hg2 j]
    rw [show (∑ v, #(univ.filter (fun ab => g v ab = j))) =
        #(univ.filter (fun p : Lev n k h × (Fin (k - 1) × Fin (n - 1)) => g p.1 p.2 = j)) by
      rw [← card_sigma]
      refine Finset.card_equiv (Equiv.sigmaEquivProd _ _) (fun p => ?_)
      obtain ⟨v, ab⟩ := p
      simp]
    exact Finset.card_equiv (levEquiv h) (fun x => by simp [levEquiv, new])
  let κ' : (i : ℕ) → Lev n k i → Fin t := Function.update κ (h + 1) new
  have hκ'new : κ' (h + 1) = new := Function.update_self _ _ _
  have hκ'old : ∀ i, i ≠ h + 1 → κ' i = κ i := fun i hi => Function.update_of_ne hi _ _
  refine ⟨κ', ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [hκ'old 0 (by omega)]; exact hI.root
  · intro i hi x
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
    · rw [hκ'old (i + 1) (by omega), hκ'old i (by omega)]; exact hI.child i hi x
    · rw [hκ'new, hκ'old i (by omega)]; exact hg0 _ _
  · intro i hi x y' hp ha hc
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
    · rw [hκ'old (i + 1) (by omega)] at hc; exact hI.sib i hi x y' hp ha hc
    · rw [hκ'new] at hc
      simp only [new] at hc
      rw [hp] at hc
      change g (par y') ((lastL x).1, (lastL x).2) = g (par y') ((lastL y').1, (lastL y').2) at hc
      rw [← ha] at hc
      have hb := hg1 _ _ _ _ hc
      exact lev_ext x y' hp (Prod.ext ha hb)
  · intro j
    rw [Finset.sum_range_succ]
    rw [Finset.sum_congr rfl (g := fun i => #(univ.filter (fun x : Lev n k i => κ i x = j)))
      (fun i hi => by rw [hκ'old i (by simp only [mem_range] at hi; omega)])]
    rw [hI.cnt j, hκ'new, hnewcnt]
    have : NN n k (h + 1) = N + D := by
      rw [NN, Finset.sum_range_succ, ← hcardD]; rfl
    rw [this]
    show (N + j) / t + ((N + D + j) / t - (N + j) / t) = (N + D + j) / t
    have := hmono j
    omega
  · intro j
    rw [hκ'new, hnewcnt, hcardD]; exact hY j

lemma inv_all (hn : 2 ≤ n) (hk : 2 ≤ k) (ht : n ≤ t) :
    ∀ h, ∃ κ : (i : ℕ) → Lev n k i → Fin t, Inv n k t h κ := by
  intro h
  induction h with
  | zero => exact inv_zero hn ht
  | succ h ih => obtain ⟨κ, hκ⟩ := ih; exact inv_succ hn hk ht h κ hκ

theorem question_3_6 : Question36 := by
  intro n k l t hn hk hl ht
  classical
  obtain ⟨κ, hI⟩ := inv_all (k := k) hn hk ht (l - 1)
  let C : V n k l → Fin t := fun u => κ u.1 u.2
  have hadj : ∀ u v : V n k l, (B n k l).Adj u v → C u ≠ C v := by
    rintro ⟨⟨hu, hul⟩, x⟩ ⟨⟨hv, hvl⟩, y⟩ ⟨hne, hsb⟩ hc
    simp only [C] at hc
    rcases hsb with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨a, h⟩ | ⟨a, h⟩
    · simp only at h1 h2; subst h1; subst h2
      exact hne (by rw [hI.root hc])
    · cases hu with
      | zero => exact h1 rfl
      | succ hu' =>
        cases hv with
        | zero => simp [up] at h2
        | succ hv' =>
          obtain ⟨r, w⟩ := x; obtain ⟨r', w'⟩ := y
          simp only [up, Option.some.injEq, Prod.mk.injEq, Sigma.mk.injEq, Fin.mk.injEq] at h2
          obtain ⟨⟨rfl, hpar⟩, ha⟩ := h2
          have hpar' := eq_of_heq hpar
          exact hne (by
            rw [hI.sib hu' (by omega) (r, w) (r', w') hpar' ha hc])
    · cases hu with
      | zero => simp [up] at h
      | succ hu' =>
        obtain ⟨r, w⟩ := x
        simp only [up, Option.some.injEq, Prod.mk.injEq, Sigma.mk.injEq, Fin.mk.injEq] at h
        obtain ⟨⟨rfl, hpar⟩, -⟩ := h
        have hpar' := eq_of_heq hpar
        subst hpar'
        exact hI.child hu' (by omega) (r, w) hc
    · cases hv with
      | zero => simp [up] at h
      | succ hv' =>
        obtain ⟨r, w⟩ := y
        simp only [up, Option.some.injEq, Prod.mk.injEq, Sigma.mk.injEq, Fin.mk.injEq] at h
        obtain ⟨⟨rfl, hpar⟩, -⟩ := h
        have hpar' := eq_of_heq hpar
        subst hpar'
        exact hI.child hv' (by omega) (r, w) hc.symm
  refine ⟨SimpleGraph.Coloring.mk C (fun {u v} h => hadj u v h), ?_⟩
  have hcnt : ∀ j : Fin t, #(univ.filter (fun u : V n k l => C u = j)) = (NN n k (l - 1) + j) / t := by
    intro j
    have : univ.filter (fun u : V n k l => C u = j) =
        univ.sigma (fun h : Fin l => univ.filter (fun x : Lev n k h => κ h x = j)) := by
      ext ⟨h, x⟩; simp [C]
    rw [this, card_sigma, ← hI.cnt j,
      Fin.sum_univ_eq_sum_range (fun i => #(univ.filter (fun x : Lev n k i => κ i x = j))) l,
      show l - 1 + 1 = l by omega]
  intro i j
  change #(univ.filter (fun u : V n k l => C u = i)) ≤ #(univ.filter (fun u : V n k l => C u = j)) + 1
  rw [hcnt, hcnt]
  have ht0 : 0 < t := by omega
  calc (NN n k (l - 1) + i) / t ≤ (NN n k (l - 1) + j + t) / t :=
        Nat.div_le_div_right (by have := i.2; omega)
    _ = (NN n k (l - 1) + j) / t + 1 := Nat.add_div_right _ ht0

end EQ
