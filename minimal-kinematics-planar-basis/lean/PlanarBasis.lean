/-
The planar basis on minimal kinematics: Conjecture 9.1 of F. Cachazo and N. Early,
"Minimal Kinematics: An All k and n Peek into Trop+ G(k,n)", arXiv:2003.07958, SIGMA 17 (2021), 078.
AI-assisted proof (Claude).

Labels are 1, …, n with n = N+1.  Main results (end of the file): `planar_basis_MK`, `noncrossing`.
-/
import Mathlib
open Finset
namespace PlanarBasis

/-! ### Definitions -/

/-- indicator of a set of labels -/
def ind (I : Finset ℕ) (i : ℕ) : ℤ := if i ∈ I then 1 else 0

/-- `L_j(v) = v_{j+1} + 2 v_{j+2} + ⋯ + (n-1) v_{j-1}`, indices cyclic in `1,…,n` -/
def Lf (n j : ℕ) (v : ℕ → ℤ) : ℤ := ∑ t ∈ range n, (t : ℤ) * v ((j + t - 1) % n + 1)

/-- `min (L_1(e_I - e_J), …, L_n(e_I - e_J))` -/
def mn (n : ℕ) (hn : 0 < n) (J I : Finset ℕ) : ℤ :=
  (Icc 1 n).inf' (nonempty_Icc.2 hn) fun j => Lf n j fun i => ind I i - ind J i

/-- the planar basis element `η_J(s) = -(1/n) ∑_I s_I min(L_1(e_I - e_J), …, L_n(e_I - e_J))` -/
noncomputable def eta (n k : ℕ) (hn : 0 < n) (s : Finset ℕ → ℝ) (J : Finset ℕ) : ℝ :=
  -(1 / (n : ℝ)) * ∑ I ∈ powersetCard k (Icc 1 n), s I * (mn n hn J I : ℝ)

/-- the label in `1,…,N` of a residue modulo `N` -/
def lb {N : ℕ} (i : ZMod N) : ℕ := i.val + 1

/-- the cyclic interval `{i, i+1, …, i+k-1}` in `1,…,N` -/
def Wa {N : ℕ} (k : ℕ) (i : ZMod N) : Finset ℕ := (range k).image fun r : ℕ => lb (i + (r : ZMod N))
/-- the set `{i, …, i+k-2, n}` -/
def Wb {N : ℕ} (k : ℕ) (i : ZMod N) : Finset ℕ := insert (N+1) ((range (k-1)).image fun r : ℕ => lb (i + (r : ZMod N)))

/-- the minimal kinematics: `s_{i,…,i+k-1} = x_i - x_{i+k-1}`, `s_{i,…,i+k-2,n} = x_{i+k-1} - x_{i-1}`,
all other invariants zero -/
noncomputable def sMK (N k : ℕ) [NeZero N] (x : ℕ → ℝ) (I : Finset ℕ) : ℝ :=
  ∑ i : ZMod N, ((if I = Wa k i then x (lb i) - x (lb (i + ((k-1 : ℕ) : ZMod N))) else 0)
    + (if I = Wb k i then x (lb (i + ((k-1 : ℕ) : ZMod N))) - x (lb (i - 1)) else 0))

/-- the first label after the cyclic interval of `J` whose block contains `n` -/
noncomputable def fst (n : ℕ) (J : Finset ℕ) : ℕ := sInf {i | 1 ≤ i ∧ i ∉ J ∧ (n ∈ J ∨ ∃ j ∈ J, j < i)}
open Classical in
/-- the cyclic interval of `J` whose block (the interval with the gap before it) contains `n` -/
noncomputable def blk (n : ℕ) (J : Finset ℕ) : Finset ℕ := J.filter fun j => j < fst n J ∨ Icc j n ⊆ J
/-- `I_a`: the interval of length `k - s` that starts right after that cyclic interval -/
noncomputable def Ia (n : ℕ) (J : Finset ℕ) : Finset ℕ := Ico (fst n J) (fst n J + (J.card - (blk n J).card))
/-- `I_b`: the rest of `J` -/
noncomputable def Ib (n : ℕ) (J : Finset ℕ) : Finset ℕ := J \ blk n J

/-! ### The functions `L_j` -/

/-- number of elements of `I` in `1,…,j` -/
def pr (I : Finset ℕ) (j : ℕ) : ℤ := ∑ i ∈ range j, ind I (i+1)

lemma cyc_sum (n : ℕ) (hn : 0 < n) (v : ℕ → ℤ) (j : ℕ) :
    ∑ t ∈ range n, v ((j + t) % n + 1) = ∑ t ∈ range n, v (t + 1) := by
  induction j with
  | zero => apply sum_congr rfl; intro t ht; rw [zero_add, Nat.mod_eq_of_lt (mem_range.1 ht)]
  | succ j ih =>
    rw [← ih]
    have h1 := sum_range_succ (fun t => v ((j + t) % n + 1)) n
    have h2 := sum_range_succ' (fun t => v ((j + t) % n + 1)) n
    rw [h1] at h2
    simp only [Nat.add_mod_right, add_zero] at h2
    have h3 : ∑ t ∈ range n, v ((j + 1 + t) % n + 1) = ∑ t ∈ range n, v ((j + (t + 1)) % n + 1) :=
      sum_congr rfl fun t _ => by rw [show j + 1 + t = j + (t + 1) by ring]
    rw [h3]; linarith

lemma Lf_eq (n : ℕ) (hn : 0 < n) (v : ℕ → ℤ) (hv : ∑ t ∈ range n, v (t+1) = 0) (j : ℕ) (hj : j < n) :
    Lf n (j+1) v = Lf n 1 v + n * ∑ i ∈ range j, v (i+1) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [sum_range_succ, mul_add, ← add_assoc, ← ih (by omega)]
    simp only [Lf]
    have h0 : ∑ t ∈ range n, v ((j + 1 + t) % n + 1) = 0 := by rw [cyc_sum n hn, hv]
    have h1 := sum_range_succ (fun t => (t : ℤ) * v ((j + t) % n + 1)) n
    have h2 := sum_range_succ' (fun t => (t : ℤ) * v ((j + t) % n + 1)) n
    rw [h1] at h2
    simp only [Nat.add_mod_right, Nat.cast_zero, zero_mul, add_zero, Nat.mod_eq_of_lt (show j < n by omega)] at h2
    have h3 : ∑ t ∈ range n, ((t + 1 : ℕ) : ℤ) * v ((j + (t + 1)) % n + 1)
        = ∑ t ∈ range n, (t : ℤ) * v ((j + 1 + t) % n + 1) + ∑ t ∈ range n, v ((j + 1 + t) % n + 1) := by
      rw [← sum_add_distrib]; apply sum_congr rfl; intro t _
      rw [show j + (t + 1) = j + 1 + t by ring]; push_cast; ring
    rw [h3, h0, add_zero] at h2
    have e1 : ∑ t ∈ range n, (t : ℤ) * v ((j + 1 + 1 + t - 1) % n + 1) = ∑ t ∈ range n, (t : ℤ) * v ((j + 1 + t) % n + 1) :=
      sum_congr rfl fun t _ => by rw [show j + 1 + 1 + t - 1 = j + 1 + t by omega]
    have e2 : ∑ t ∈ range n, (t : ℤ) * v ((j + 1 + t - 1) % n + 1) = ∑ t ∈ range n, (t : ℤ) * v ((j + t) % n + 1) :=
      sum_congr rfl fun t _ => by rw [show j + 1 + t - 1 = j + t by omega]
    rw [e1, e2]; linarith

lemma card_ind (n : ℕ) (I : Finset ℕ) (hI : I ⊆ Icc 1 n) : ∑ t ∈ range n, ind I (t+1) = I.card := by
  have h : ∑ t ∈ range n, ind I (t+1) = ∑ i ∈ Icc 1 n, ind I i := by
    rw [range_eq_Ico, sum_Ico_add' (fun i => ind I i) 0 n 1]; rfl
  rw [h, card_eq_sum_ones, ← sum_subset hI (fun i _ hi => by simp [ind, hi])]
  push_cast; exact sum_congr rfl fun i hi => by simp [ind, hi]

/-- `max_j (P_J(j) - P_I(j))` -/
def hh (n : ℕ) (hn : 0 < n) (J I : Finset ℕ) : ℤ := (range n).sup' (nonempty_range_iff.2 hn.ne') fun j => pr J j - pr I j

lemma mn_eq (n : ℕ) (hn : 0 < n) (J I : Finset ℕ) (hJ : J ⊆ Icc 1 n) (hI : I ⊆ Icc 1 n) (hc : I.card = J.card) :
    mn n hn J I = Lf n 1 (ind I) - Lf n 1 (ind J) - n * hh n hn J I := by
  have hv : ∑ t ∈ range n, (ind I (t+1) - ind J (t+1)) = 0 := by
    rw [sum_sub_distrib, card_ind n I hI, card_ind n J hJ, hc, sub_self]
  have h1 : Lf n 1 (fun i => ind I i - ind J i) = Lf n 1 (ind I) - Lf n 1 (ind J) := by
    simp only [Lf, mul_sub, sum_sub_distrib]
  have h2 : ∀ j < n, Lf n (j+1) (fun i => ind I i - ind J i) = Lf n 1 (ind I) - Lf n 1 (ind J) - n * (pr J j - pr I j) := by
    intro j hj; rw [Lf_eq n hn _ hv j hj, h1, sum_sub_distrib]; simp only [pr]; ring
  apply le_antisymm
  · obtain ⟨j, hj, hj'⟩ := exists_mem_eq_sup' (nonempty_range_iff.2 hn.ne') (fun j => pr J j - pr I j)
    have hj := mem_range.1 hj
    rw [hh, hj', ← h2 j hj]
    exact inf'_le _ (mem_Icc.2 ⟨by omega, by omega⟩)
  · apply le_inf'; intro j hj
    have hj := mem_Icc.1 hj
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    rw [h2 i (by omega)]
    have := le_sup' (fun j => pr J j - pr I j) (mem_range.2 (show i < n by omega))
    have hn' : (0 : ℤ) < n := by exact_mod_cast hn
    have := mul_le_mul_of_nonneg_left this hn'.le
    rw [hh]; linarith

/-! ### Regrouping the sum -/

variable {N : ℕ} [NeZero N]

lemma lb_mem (i : ZMod N) : lb i ∈ Icc 1 N := mem_Icc.2 ⟨by simp [lb], by have := i.val_lt; simp [lb]; omega⟩
lemma lb_inj : Function.Injective (lb (N := N)) := fun i j h => ZMod.val_injective N (by simpa [lb] using h)

lemma cast_inj {r s : ℕ} (hr : r < N) (hs : s < N) (i : ZMod N) (h : i + (r : ZMod N) = i + (s : ZMod N)) : r = s := by
  have h2 := (ZMod.natCast_eq_natCast_iff' r s N).1 (add_left_cancel h)
  rwa [Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt hs] at h2

lemma win_card (m : ℕ) (hm : m ≤ N) (i : ZMod N) : ((range m).image fun r => lb (i + ((r : ℕ) : ZMod N))).card = m := by
  rw [card_image_of_injOn, card_range]
  intro r hr s hs h
  have hr := mem_range.1 (mem_coe.1 hr); have hs := mem_range.1 (mem_coe.1 hs)
  exact cast_inj (by omega) (by omega) i (lb_inj h)

lemma win_sub (m : ℕ) (i : ZMod N) : ((range m).image fun r => lb (i + ((r : ℕ) : ZMod N))) ⊆ Icc 1 N := by
  intro a ha; obtain ⟨r, _, rfl⟩ := mem_image.1 ha; exact lb_mem _

/-- the `m` labels before `a` -/
def Dn (m : ℕ) (a : ZMod N) : Finset ℕ := (range m).image fun r => lb (a - (m : ZMod N) + ((r : ℕ) : ZMod N))
/-- the `m` labels after `a` -/
def Up (m : ℕ) (a : ZMod N) : Finset ℕ := (range m).image fun r => lb (a + 1 + ((r : ℕ) : ZMod N))

lemma Wa_up (m : ℕ) (a : ZMod N) : Wa (m+1) a = insert (lb a) (Up m a) := by
  rw [Wa, range_add_one', image_insert, Up, map_eq_image, image_image]
  congr 1
  · simp
  · apply image_congr; intro r _; simp only [Function.comp]; congr 1
    show a + ((r + 1 : ℕ) : ZMod N) = _
    push_cast; ring
lemma Wa_dn (m : ℕ) (a : ZMod N) : Wa (m+1) (a - (m : ZMod N)) = insert (lb a) (Dn m a) := by
  rw [Wa, range_add_one, image_insert, Dn, sub_add_cancel]
lemma Wb_up (m : ℕ) (a : ZMod N) : Wb (m+1) (a + 1) = insert (N+1) (Up m a) := rfl
lemma Wb_dn (m : ℕ) (a : ZMod N) : Wb (m+1) (a - (m : ZMod N)) = insert (N+1) (Dn m a) := rfl

lemma sum_sMK (m : ℕ) (hm : m + 1 ≤ N) (x : ℕ → ℝ) (g : Finset ℕ → ℝ) :
    ∑ I ∈ powersetCard (m+1) (Icc 1 (N+1)), sMK N (m+1) x I * g I
      = ∑ a : ZMod N, x (lb a) * ((g (insert (N+1) (Dn m a)) - g (insert (lb a) (Dn m a)))
          - (g (insert (N+1) (Up m a)) - g (insert (lb a) (Up m a)))) := by
  have hsub : Icc 1 N ⊆ Icc 1 (N+1) := Icc_subset_Icc le_rfl (by omega)
  have hA : ∀ i : ZMod N, Wa (m+1) i ∈ powersetCard (m+1) (Icc 1 (N+1)) := fun i =>
    mem_powersetCard.2 ⟨(win_sub _ i).trans hsub, win_card _ hm i⟩
  have hB : ∀ i : ZMod N, Wb (m+1) i ∈ powersetCard (m+1) (Icc 1 (N+1)) := fun i => by
    refine mem_powersetCard.2 ⟨insert_subset (mem_Icc.2 ⟨by omega, le_rfl⟩) ((win_sub _ i).trans hsub), ?_⟩
    rw [Wb, card_insert_of_notMem, win_card _ (by omega)]; · rfl
    intro h; have := mem_Icc.1 (win_sub _ i h); omega
  have h1 : ∑ I ∈ powersetCard (m+1) (Icc 1 (N+1)), sMK N (m+1) x I * g I
      = ∑ i : ZMod N, ((x (lb i) - x (lb (i + (m : ZMod N)))) * g (Wa (m+1) i)
        + (x (lb (i + (m : ZMod N))) - x (lb (i - 1))) * g (Wb (m+1) i)) := by
    simp only [sMK, sum_mul]
    rw [sum_comm]; apply sum_congr rfl; intro i _
    simp only [add_mul, ite_mul, zero_mul, sum_add_distrib, sum_ite_eq', hA, hB, ite_true, Nat.add_sub_cancel]
  rw [h1]
  have e1 : ∑ i : ZMod N, x (lb (i + (m : ZMod N))) * (g (Wb (m+1) i) - g (Wa (m+1) i))
      = ∑ a : ZMod N, x (lb a) * (g (insert (N+1) (Dn m a)) - g (insert (lb a) (Dn m a))) := by
    rw [← Equiv.sum_comp (Equiv.subRight (m : ZMod N))]
    apply sum_congr rfl; intro a _
    simp only [Equiv.subRight_apply]; rw [Wa_dn, Wb_dn, sub_add_cancel]
  have e2 : ∑ i : ZMod N, x (lb (i - 1)) * g (Wb (m+1) i) = ∑ a : ZMod N, x (lb a) * g (insert (N+1) (Up m a)) := by
    rw [← Equiv.sum_comp (Equiv.addRight (1 : ZMod N))]
    apply sum_congr rfl; intro a _
    simp only [Equiv.coe_addRight]; rw [Wb_up, add_sub_cancel_right]
  have e3 : ∑ i : ZMod N, x (lb i) * g (Wa (m+1) i) = ∑ a : ZMod N, x (lb a) * g (insert (lb a) (Up m a)) :=
    sum_congr rfl fun a _ => by rw [Wa_up]
  have e4 : ∑ i : ZMod N, ((x (lb i) - x (lb (i + (m : ZMod N)))) * g (Wa (m+1) i)
        + (x (lb (i + (m : ZMod N))) - x (lb (i - 1))) * g (Wb (m+1) i))
      = ∑ i : ZMod N, x (lb (i + (m : ZMod N))) * (g (Wb (m+1) i) - g (Wa (m+1) i))
        - ∑ i : ZMod N, x (lb (i - 1)) * g (Wb (m+1) i) + ∑ i : ZMod N, x (lb i) * g (Wa (m+1) i) := by
    rw [← sum_sub_distrib, ← sum_add_distrib]; exact sum_congr rfl fun i _ => by ring
  rw [e4, e1, e2, e3, ← sum_sub_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun a _ => by ring

/-! ### Counting -/

lemma pr_insert (I : Finset ℕ) (a j : ℕ) (ha : a ∉ I) (h1 : 1 ≤ a) : pr (insert a I) j = pr I j + if a ≤ j then 1 else 0 := by
  have h : ∀ i, ind (insert a I) i = ind I i + if i = a then 1 else 0 := by
    intro i; by_cases h : i = a
    · subst h; simp [ind, ha]
    · simp [ind, h]
  simp only [pr, h, sum_add_distrib]; congr 1
  by_cases hj : a ≤ j
  · rw [ite_eq_left hj, sum_eq_single (a-1)]
    · rw [ite_eq_left (by omega)]
    · intro b _ hb; rw [ite_eq_right (by omega)]
    · intro h; exact absurd (mem_range.2 (by omega)) h
  · rw [ite_eq_right hj, sum_eq_zero]; intro i hi; have := mem_range.1 hi; rw [ite_eq_right (by omega)]

lemma pr_succ (I : Finset ℕ) (j : ℕ) : pr I (j+1) = pr I j + if j + 1 ∈ I then 1 else 0 := by
  rw [pr, sum_range_succ]; rfl
lemma pr_zero (I : Finset ℕ) : pr I 0 = 0 := rfl

lemma pr_lip (I : Finset ℕ) (i j : ℕ) (h : i ≤ j) : pr I i ≤ pr I j ∧ pr I j ≤ pr I i + (j - i) := by
  induction j, h using Nat.le_induction with
  | base => simp
  | succ j hj ih => rw [pr_succ]; push_cast; split_ifs <;> constructor <;> linarith [ih.1, ih.2]

/-- replacing the last point by `a` lowers the maximum by one exactly when it is not attained before `a` -/
lemma hh_diff (J U : Finset ℕ) (a : ℕ) (ha : a ∈ Icc 1 N) (hU : U ⊆ Icc 1 N) (haU : a ∉ U) (Q : Prop) [Decidable Q]
    (hQ : (∃ j, a ≤ j ∧ j ≤ N ∧ ∀ i < a, pr J i - pr U i < pr J j - pr U j) ↔ Q) :
    hh (N+1) (Nat.succ_pos N) J (insert (N+1) U) - hh (N+1) (Nat.succ_pos N) J (insert a U) = if Q then 1 else 0 := by
  have ha := mem_Icc.1 ha
  have hnU : N + 1 ∉ U := fun h => by have := mem_Icc.1 (hU h); omega
  set f : ℕ → ℤ := fun j => pr J j - pr U j with hf
  have h1 : hh (N+1) (Nat.succ_pos N) J (insert (N+1) U) = (range (N+1)).sup' (nonempty_range_iff.2 (Nat.succ_ne_zero N)) f := by
    apply sup'_congr _ rfl; intro j hj
    have := mem_range.1 hj
    rw [pr_insert _ _ _ hnU (by omega), ite_eq_right (by omega), add_zero]
  have h2 : hh (N+1) (Nat.succ_pos N) J (insert a U)
      = (range (N+1)).sup' (nonempty_range_iff.2 (Nat.succ_ne_zero N)) (fun j => f j - if a ≤ j then 1 else 0) := by
    apply sup'_congr _ rfl; intro j hj
    rw [pr_insert _ _ _ haU ha.1]; simp only [hf]; ring
  rw [h1, h2]
  obtain ⟨j, hj, hj'⟩ := exists_mem_eq_sup' (nonempty_range_iff.2 (Nat.succ_ne_zero N)) f
  obtain ⟨l, hl, hl'⟩ := exists_mem_eq_sup' (nonempty_range_iff.2 (Nat.succ_ne_zero N)) (fun j => f j - if a ≤ j then 1 else 0)
  have k1 : ∀ i ∈ range (N+1), f i ≤ f j := fun i hi => hj' ▸ le_sup' f hi
  have k2 : ∀ i ∈ range (N+1), (f i - if a ≤ i then 1 else 0) ≤ f l - if a ≤ l then 1 else 0 := fun i hi =>
    hl' ▸ le_sup' (fun j => f j - if a ≤ j then 1 else 0) hi
  rw [hj', hl']
  have k3 := k1 l hl
  have k4 := k2 j hj
  have hj0 := mem_range.1 hj
  have hl0 := mem_range.1 hl
  by_cases q : Q
  · rw [ite_eq_left q]
    obtain ⟨t, t1, t2, t3⟩ := hQ.2 q
    have k5 := k1 t (mem_range.2 (by omega))
    by_cases hal : a ≤ l
    · rw [ite_eq_left hal] at k4 ⊢
      by_cases haj : a ≤ j
      · rw [ite_eq_left haj] at k4; omega
      · have := t3 j (by omega); simp only [hf] at k5 this; omega
    · have := t3 l (by omega)
      rw [ite_eq_right hal] at k4 ⊢
      split_ifs at k4 <;> simp only [hf] at * <;> omega
  · rw [ite_eq_right q]
    have : ∃ i < a, f j ≤ f i := by
      by_contra h
      push Not at h
      apply q; apply hQ.1
      refine ⟨j, ?_, by omega, h⟩
      by_contra h'; exact lt_irrefl _ (h j (by omega))
    obtain ⟨i, i1, i2⟩ := this
    have k6 := k2 i (mem_range.2 (by omega))
    rw [ite_eq_right (by omega)] at k6
    split_ifs at k6 ⊢ <;> omega

lemma pr_fun (I : Finset ℕ) (f : ℕ → ℤ) (h0 : f 0 = 0) (M : ℕ)
    (h : ∀ j < M, f (j+1) = f j + if j + 1 ∈ I then 1 else 0) : ∀ j ≤ M, pr I j = f j := by
  intro j
  induction j with
  | zero => intro _; rw [h0, pr_zero]
  | succ j ih => intro hj; rw [pr_succ, h j (by omega), ih (by omega)]

lemma lb_add (a : ZMod N) (r : ℕ) (hr : r < N) :
    lb (a + (r : ZMod N)) = if lb a + r ≤ N then lb a + r else lb a + r - N := by
  have hlt := a.val_lt
  have h0 : lb a = a.val + 1 := rfl
  have h1 : a + (r : ZMod N) = ((a.val + r : ℕ) : ZMod N) := by push_cast; rw [ZMod.natCast_zmod_val]
  have h2 : lb (a + (r : ZMod N)) = (a.val + r) % N + 1 := by rw [lb, h1, ZMod.val_natCast]
  rw [h2]
  by_cases h : a.val + r < N
  · rw [Nat.mod_eq_of_lt h, ite_eq_left (show lb a + r ≤ N by omega)]; omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega), ite_eq_right (show ¬ lb a + r ≤ N by omega)]; omega

lemma mem_Up (m : ℕ) (hm : m + 1 ≤ N) (a : ZMod N) (l : ℕ) :
    l ∈ Up m a ↔ (lb a < l ∧ l ≤ lb a + m ∧ l ≤ N) ∨ (1 ≤ l ∧ l + N ≤ lb a + m) := by
  have hA := mem_Icc.1 (lb_mem a)
  have e : ∀ r : ℕ, a + 1 + (r : ZMod N) = a + ((r + 1 : ℕ) : ZMod N) := by intro r; push_cast; ring
  simp only [Up, mem_image, mem_range, e]
  constructor
  · rintro ⟨r, hr, rfl⟩
    rw [lb_add a (r+1) (by omega)]; split_ifs <;> omega
  · rintro (h | h)
    · exact ⟨l - lb a - 1, by omega, by rw [lb_add a _ (by omega), ite_eq_left (by omega)]; omega⟩
    · exact ⟨l + N - lb a - 1, by omega, by rw [lb_add a _ (by omega), ite_eq_right (by omega)]; omega⟩

lemma mem_Dn (m : ℕ) (hm : m + 1 ≤ N) (a : ZMod N) (l : ℕ) :
    l ∈ Dn m a ↔ (1 ≤ l ∧ l < lb a ∧ lb a ≤ l + m) ∨ (l ≤ N ∧ lb a + N ≤ l + m) := by
  have hA := mem_Icc.1 (lb_mem a)
  have e : ∀ r : ℕ, r < m → a - (m : ZMod N) + (r : ZMod N) = a + ((N - m + r : ℕ) : ZMod N) := by
    intro r hr; rw [Nat.cast_add, Nat.cast_sub (by omega), ZMod.natCast_self]; ring
  simp only [Dn, mem_image, mem_range]
  constructor
  · rintro ⟨r, hr, rfl⟩
    rw [e r hr, lb_add a _ (by omega)]; split_ifs <;> omega
  · rintro (h | h)
    · refine ⟨l + m - lb a, by omega, ?_⟩
      rw [e _ (by omega), lb_add a _ (by omega), ite_eq_right (by omega)]; omega
    · refine ⟨l + m - lb a - N, by omega, ?_⟩
      rw [e _ (by omega), lb_add a _ (by omega), ite_eq_left (by omega)]; omega

lemma pr_Up (m : ℕ) (hm : m + 1 ≤ N) (a : ZMod N) (j : ℕ) (hj : j ≤ N) :
    pr (Up m a) j = ((min (j - lb a) m + min j (lb a + m - N) : ℕ) : ℤ) := by
  have hA := mem_Icc.1 (lb_mem a)
  refine pr_fun _ (fun j => ((min (j - lb a) m + min j (lb a + m - N) : ℕ) : ℤ)) (by show ((min (0 - lb a) m + min 0 (lb a + m - N) : ℕ) : ℤ) = 0; omega) N ?_ j hj
  intro j hj; simp only [mem_Up m hm]
  split_ifs with h
  · push_cast; omega
  · push_cast; omega

lemma pr_Dn (m : ℕ) (hm : m + 1 ≤ N) (a : ZMod N) (j : ℕ) (hj : j ≤ N) :
    pr (Dn m a) j = (((min j (lb a - 1) - (lb a - 1 - m)) + (j - (N + lb a - m - 1)) : ℕ) : ℤ) := by
  have hA := mem_Icc.1 (lb_mem a)
  refine pr_fun _ (fun j => (((min j (lb a - 1) - (lb a - 1 - m)) + (j - (N + lb a - m - 1)) : ℕ) : ℤ)) (by show (((min 0 (lb a - 1) - (lb a - 1 - m)) + (0 - (N + lb a - m - 1)) : ℕ) : ℤ) = 0; omega) N ?_ j hj
  intro j hj; simp only [mem_Dn m hm]
  split_ifs with h <;> push_cast <;> omega

/-! ### The two cases -/

variable {m : ℕ} {J : Finset ℕ}

/-- `n ∉ J`; `p` is the smallest element of `J` -/
lemma D_out (hm : m + 1 ≤ N) (hN : pr J N = m + 1) (p : ℕ) (hp1 : 1 ≤ p) (hpN : p ≤ N) (hp : p ∈ J) (hp0 : pr J (p-1) = 0)
    (a : ZMod N) : (∃ j, lb a ≤ j ∧ j ≤ N ∧ ∀ i < lb a, pr J i - pr (Dn m a) i < pr J j - pr (Dn m a) j) ↔ lb a < p + (m+1) := by
  have hA := mem_Icc.1 (lb_mem a)
  constructor
  · rintro ⟨j, h1, h2, h3⟩
    by_contra h
    have h4 := h3 p (by omega)
    have h5 := (pr_lip J j N h2).1
    have h6 := pr_succ J (p-1)
    rw [show p - 1 + 1 = p by omega, ite_eq_left hp] at h6
    rw [pr_Dn m hm a p (by omega), pr_Dn m hm a j h2] at h4; omega
  · intro h
    by_cases h' : lb a ≤ m
    · refine ⟨N + lb a - m - 1, by omega, by omega, fun i hi => ?_⟩
      have h5 := (pr_lip J (N + lb a - m - 1) N (by omega)).2
      have h6 := (pr_lip J 0 i (by omega)).2
      rw [pr_zero] at h6
      rw [pr_Dn m hm a i (by omega), pr_Dn m hm a _ (by omega)]; omega
    · refine ⟨N, by omega, le_rfl, fun i hi => ?_⟩
      rw [pr_Dn m hm a i (by omega), pr_Dn m hm a _ (by omega), hN]
      by_cases h7 : i ≤ p - 1
      · have := (pr_lip J i (p-1) h7).1; omega
      · have := (pr_lip J (p-1) i (by omega)).2; omega

lemma U_out (hm : m + 1 ≤ N) (hN : pr J N = m + 1) (p : ℕ) (hp1 : 1 ≤ p) (hpN : p ≤ N) (hp : p ∈ J) (hp0 : pr J (p-1) = 0)
    (a : ZMod N) : (∃ j, lb a ≤ j ∧ j ≤ N ∧ ∀ i < lb a, pr J i - pr (Up m a) i < pr J j - pr (Up m a) j) ↔ (lb a < p ∨ lb a ∈ J) := by
  have hA := mem_Icc.1 (lb_mem a)
  have hs := pr_succ J (lb a - 1)
  rw [show lb a - 1 + 1 = lb a by omega] at hs
  constructor
  · rintro ⟨j, h1, h2, h3⟩
    by_contra h
    push Not at h
    rw [ite_eq_right h.2] at hs
    have h4 := h3 (lb a - 1) (by omega)
    have h5 := (pr_lip J j N h2).1
    have h6 := pr_succ J (p-1)
    rw [show p - 1 + 1 = p by omega, ite_eq_left hp] at h6
    have h7 : p ≤ lb a - 1 := by
      have : p ≠ lb a := by rintro rfl; exact h.2 hp
      omega
    have h8 := (pr_lip J p (lb a - 1) h7).1
    have h9 := (pr_lip J (lb a) j h1).2
    rw [pr_Up m hm a _ (by omega), pr_Up m hm a j h2] at h4; omega
  · intro h
    by_cases h' : lb a ∈ J
    · rw [ite_eq_left h'] at hs
      refine ⟨lb a, le_rfl, hA.2, fun i hi => ?_⟩
      have h5 := (pr_lip J (lb a) N hA.2).2
      have h6 := (pr_lip J 0 i (by omega)).2
      have h7 := (pr_lip J i (lb a - 1) (by omega)).1
      rw [pr_zero] at h6
      rw [pr_Up m hm a _ (by omega), pr_Up m hm a _ (by omega)]; omega
    · have h := h.resolve_right h'
      refine ⟨N, by omega, le_rfl, fun i hi => ?_⟩
      have h5 := (pr_lip J (p-1) N (by omega)).2
      have h6 := (pr_lip J i (p-1) (by omega)).1
      rw [pr_Up m hm a _ (by omega), pr_Up m hm a _ (by omega), hN]; omega

/-- `n ∈ J`; `q` is the largest label not in `J` -/
lemma D_in (hm : m + 1 ≤ N) (hN : pr J N = m) (q : ℕ) (hq1 : 1 ≤ q) (hqN : q ≤ N) (hq : q ∉ J)
    (hq2 : ∀ j, q ≤ j → j ≤ N → pr J j = m - (N - j))
    (a : ZMod N) : (∃ j, lb a ≤ j ∧ j ≤ N ∧ ∀ i < lb a, pr J i - pr (Dn m a) i < pr J j - pr (Dn m a) j) ↔ lb a + (N - q) ≤ m := by
  have hA := mem_Icc.1 (lb_mem a)
  constructor
  · rintro ⟨j, h1, h2, h3⟩
    by_contra h
    have h4 := h3 0 (by omega)
    have h5 := (pr_lip J j N h2).1
    rw [pr_Dn m hm a 0 (by omega), pr_Dn m hm a j h2, pr_zero] at h4
    by_cases h6 : q ≤ j
    · rw [hq2 j h6 h2] at h4; omega
    · have := (pr_lip J j q (by omega)).1
      rw [hq2 q le_rfl hqN] at this; omega
  · intro h
    refine ⟨N + lb a - m - 1, by omega, by omega, fun i hi => ?_⟩
    have h5 := (pr_lip J (N + lb a - m - 1) (q-1) (by omega)).2
    have h6 := (pr_lip J 0 i (by omega)).2
    have h7 := pr_succ J (q-1)
    rw [show q - 1 + 1 = q by omega, ite_eq_right hq, hq2 q le_rfl hqN] at h7
    rw [pr_zero] at h6
    rw [pr_Dn m hm a i (by omega), pr_Dn m hm a _ (by omega)]; omega

lemma U_in (hm : m + 1 ≤ N) (hN : pr J N = m) (q : ℕ) (hq1 : 1 ≤ q) (hqN : q ≤ N) (hq : q ∉ J)
    (hq2 : ∀ j, q ≤ j → j ≤ N → pr J j = m - (N - j))
    (a : ZMod N) : (∃ j, lb a ≤ j ∧ j ≤ N ∧ ∀ i < lb a, pr J i - pr (Up m a) i < pr J j - pr (Up m a) j) ↔ (lb a < q ∧ lb a ∈ J) := by
  have hA := mem_Icc.1 (lb_mem a)
  have hs := pr_succ J (lb a - 1)
  rw [show lb a - 1 + 1 = lb a by omega] at hs
  constructor
  · rintro ⟨j, h1, h2, h3⟩
    by_contra h
    have h5 := (pr_lip J j N h2).1
    have h9 := (pr_lip J (lb a) j h1).2
    by_cases h' : lb a ∈ J
    · have h6 : q ≤ lb a := by by_contra h7; exact h ⟨by omega, h'⟩
      have h4 := h3 0 (by omega)
      have := (pr_lip J 0 (q) (by omega)).1
      rw [pr_zero] at this
      rw [pr_Up m hm a _ (by omega), pr_Up m hm a j h2, pr_zero, hq2 j (by omega) h2] at h4
      rw [hq2 q le_rfl hqN] at this; omega
    · rw [ite_eq_right h'] at hs
      have h4 := h3 (lb a - 1) (by omega)
      have := (pr_lip J 0 (lb a - 1) (by omega)).1
      rw [pr_zero] at this
      rw [pr_Up m hm a _ (by omega), pr_Up m hm a j h2] at h4; omega
  · rintro ⟨h, h'⟩
    rw [ite_eq_left h'] at hs
    refine ⟨lb a, le_rfl, hA.2, fun i hi => ?_⟩
    have h5 := (pr_lip J (lb a) (q-1) (by omega)).2
    have h6 := (pr_lip J 0 i (by omega)).2
    have h7 := (pr_lip J i (lb a - 1) (by omega)).1
    have h8 := pr_succ J (q-1)
    rw [show q - 1 + 1 = q by omega, ite_eq_right hq, hq2 q le_rfl hqN] at h8
    rw [pr_zero] at h6
    rw [pr_Up m hm a _ (by omega), pr_Up m hm a _ (by omega)]; omega

/-! ### Assembling -/

lemma Lf_insert (n : ℕ) (U : Finset ℕ) (a b : ℕ) (ha : a ∉ U) (hb : b ∉ U) (V : Finset ℕ) (hVa : a ∉ V) (hVb : b ∉ V) :
    Lf n 1 (ind (insert b U)) - Lf n 1 (ind (insert a U)) = Lf n 1 (ind (insert b V)) - Lf n 1 (ind (insert a V)) := by
  have h : ∀ (W : Finset ℕ) (c : ℕ), c ∉ W → ∀ i, ind (insert c W) i = ind W i + if i = c then 1 else 0 := by
    intro W c hc i; by_cases h : i = c
    · subst h; simp [ind, hc]
    · simp [ind, h]
  simp only [Lf, h U a ha, h U b hb, h V a hVa, h V b hVb, ← sum_sub_distrib]
  apply sum_congr rfl; intro t _; ring

lemma eta_eq (hm : m + 1 ≤ N) (hJ : J ⊆ Icc 1 (N+1)) (hc : J.card = m + 1) (x : ℕ → ℝ) (D U : ℕ → Prop)
    [DecidablePred D] [DecidablePred U]
    (hD : ∀ a : ZMod N, (∃ j, lb a ≤ j ∧ j ≤ N ∧ ∀ i < lb a, pr J i - pr (Dn m a) i < pr J j - pr (Dn m a) j) ↔ D (lb a))
    (hU : ∀ a : ZMod N, (∃ j, lb a ≤ j ∧ j ≤ N ∧ ∀ i < lb a, pr J i - pr (Up m a) i < pr J j - pr (Up m a) j) ↔ U (lb a)) :
    eta (N+1) (m+1) (Nat.succ_pos N) (sMK N (m+1) x) J
      = ∑ i ∈ Icc 1 N, x i * ((if D i then 1 else 0) - (if U i then 1 else 0)) := by
  have hsub : Icc 1 N ⊆ Icc 1 (N+1) := Icc_subset_Icc le_rfl (by omega)
  have hn : ((N + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  rw [eta, sum_sMK m hm x (fun I => (mn (N+1) (Nat.succ_pos N) J I : ℝ)), mul_sum]
  have hbij : ∑ i ∈ Icc 1 N, x i * ((if D i then (1:ℝ) else 0) - (if U i then 1 else 0))
      = ∑ a : ZMod N, x (lb a) * ((if D (lb a) then 1 else 0) - (if U (lb a) then 1 else 0)) := by
    symm
    refine sum_bij (fun (a : ZMod N) _ => lb a) (fun a _ => lb_mem a) (fun a _ b _ h => lb_inj h) ?_ (fun _ _ => rfl)
    intro b hb
    have hb := mem_Icc.1 hb
    refine ⟨((b - 1 : ℕ) : ZMod N), mem_univ _, ?_⟩
    rw [lb, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]; omega
  rw [hbij]
  apply sum_congr rfl; intro a _
  have hA := lb_mem a
  have hA' := mem_Icc.1 hA
  have dD : Dn m a ⊆ Icc 1 N := win_sub _ _
  have dU : Up m a ⊆ Icc 1 N := win_sub _ _
  have cD : (Dn m a).card = m := win_card _ (by omega) _
  have cU : (Up m a).card = m := win_card _ (by omega) _
  have nD : lb a ∉ Dn m a := by rw [mem_Dn m hm]; omega
  have nU : lb a ∉ Up m a := by rw [mem_Up m hm]; omega
  have nD' : N + 1 ∉ Dn m a := fun h => by have := mem_Icc.1 (dD h); omega
  have nU' : N + 1 ∉ Up m a := fun h => by have := mem_Icc.1 (dU h); omega
  have key : ∀ (W : Finset ℕ) (c : ℕ), W ⊆ Icc 1 N → W.card = m → c ∉ W → c ∈ Icc 1 (N+1) →
      mn (N+1) (Nat.succ_pos N) J (insert c W) = Lf (N+1) 1 (ind (insert c W)) - Lf (N+1) 1 (ind J)
        - ((N+1 : ℕ) : ℤ) * hh (N+1) (Nat.succ_pos N) J (insert c W) := fun W c h1 h2 h3 h4 =>
    mn_eq _ _ _ _ hJ (insert_subset h4 (h1.trans hsub)) (by rw [card_insert_of_notMem h3, h2, hc])
  have top : N + 1 ∈ Icc 1 (N+1) := mem_Icc.2 ⟨by omega, le_rfl⟩
  have e1 := hh_diff J (Dn m a) (lb a) hA dD nD (D (lb a)) (hD a)
  have e2 := hh_diff J (Up m a) (lb a) hA dU nU (U (lb a)) (hU a)
  have e3 := Lf_insert (N+1) (Dn m a) (lb a) (N+1) nD nD' (Up m a) nU nU'
  have e4 : (mn (N+1) (Nat.succ_pos N) J (insert (N+1) (Dn m a)) - mn (N+1) (Nat.succ_pos N) J (insert (lb a) (Dn m a)))
      - (mn (N+1) (Nat.succ_pos N) J (insert (N+1) (Up m a)) - mn (N+1) (Nat.succ_pos N) J (insert (lb a) (Up m a)))
      = -((N+1 : ℕ) : ℤ) * ((if D (lb a) then 1 else 0) - (if U (lb a) then 1 else 0)) := by
    rw [key _ _ dD cD nD' top, key _ _ dD cD nD (hsub hA), key _ _ dU cU nU' top, key _ _ dU cU nU (hsub hA), ← e1, ← e2]
    linear_combination e3
  have e5 := congrArg (fun z : ℤ => (z : ℝ)) e4
  push_cast at e5
  rw [e5]; push_cast at hn ⊢; field_simp

lemma pr_zero_of (I : Finset ℕ) (j : ℕ) (h : ∀ i, 1 ≤ i → i ≤ j → i ∉ I) : pr I j = 0 := by
  rw [pr, sum_eq_zero]; intro i hi; have := mem_range.1 hi
  simp [ind, h (i+1) (by omega) (by omega)]

lemma fst_spec {n : ℕ} {J : Finset ℕ} (hJ : J ⊆ Icc 1 n) (h0 : J.Nonempty) (hf : ∃ i, 1 ≤ i ∧ i ≤ n ∧ i ∉ J) :
    (1 ≤ fst n J ∧ fst n J ∉ J ∧ (n ∈ J ∨ ∃ j ∈ J, j < fst n J)) ∧
      ∀ i, 1 ≤ i → i < fst n J → (n ∈ J ∨ ∃ j ∈ J, j < i) → i ∈ J := by
  have hne : {i | 1 ≤ i ∧ i ∉ J ∧ (n ∈ J ∨ ∃ j ∈ J, j < i)}.Nonempty := by
    obtain ⟨j, hj⟩ := h0
    have := mem_Icc.1 (hJ hj)
    exact ⟨n+1, by omega, fun h => by have := mem_Icc.1 (hJ h); omega, Or.inr ⟨j, hj, by omega⟩⟩
  refine ⟨Nat.sInf_mem hne, fun i h1 h2 h3 => ?_⟩
  by_contra h
  exact Nat.notMem_of_lt_sInf h2 ⟨h1, h, h3⟩

/-- the two sets, described by a cut-off: `I_a = [f, c)`, `I_b = {j ∈ J : j ≥ f, not in the last run}` -/
lemma main_aux (hm : m + 1 ≤ N) (hJ : J ⊆ Icc 1 (N+1)) (hc : J.card = m + 1) (x : ℕ → ℝ) :
    eta (N+1) (m+1) (Nat.succ_pos N) (sMK N (m+1) x) J = ∑ i ∈ Ia (N+1) J, x i - ∑ i ∈ Ib (N+1) J, x i
      ∧ Ia (N+1) J ⊆ Icc 1 N ∧ Ib (N+1) J ⊆ Icc 1 N ∧ ∀ j ∈ Ib (N+1) J, fst (N+1) J ≤ j := by
  classical
  have h0 : J.Nonempty := card_pos.1 (by omega)
  have hprT : pr J (N+1) = m + 1 := by rw [pr, card_ind (N+1) J hJ, hc]; push_cast; ring
  have hprS := pr_succ J N
  rw [hprT] at hprS
  have hgap : ∃ i, 1 ≤ i ∧ i ≤ N+1 ∧ i ∉ J := by
    by_contra h; push Not at h
    have : Icc 1 (N+1) ⊆ J := fun i hi => h i (mem_Icc.1 hi).1 (mem_Icc.1 hi).2
    have := card_le_card this
    rw [Nat.card_Icc] at this; omega
  obtain ⟨⟨f1, f2, f3⟩, f4⟩ := fst_spec hJ h0 hgap
  -- it is enough to describe the two indicator functions
  have fin : ∀ (D U : ℕ → Prop) [DecidablePred D] [DecidablePred U],
      eta (N+1) (m+1) (Nat.succ_pos N) (sMK N (m+1) x) J
        = ∑ i ∈ Icc 1 N, x i * ((if D i then 1 else 0) - (if U i then 1 else 0)) →
      Ia (N+1) J ⊆ Icc 1 N → Ib (N+1) J ⊆ Icc 1 N →
      (∀ i ∈ Icc 1 N, D i ↔ i < fst (N+1) J ∨ i ∈ Ia (N+1) J) →
      (∀ i ∈ Icc 1 N, U i ↔ i < fst (N+1) J ∨ i ∈ Ib (N+1) J) →
      (∀ j ∈ Ib (N+1) J, fst (N+1) J ≤ j) →
      eta (N+1) (m+1) (Nat.succ_pos N) (sMK N (m+1) x) J = ∑ i ∈ Ia (N+1) J, x i - ∑ i ∈ Ib (N+1) J, x i := by
    intro D U _ _ h1 h2 h3 h4 h5 h6
    rw [h1, ← inter_eq_right.2 h2, ← inter_eq_right.2 h3, ← sum_ite_mem, ← sum_ite_mem, ← sum_sub_distrib]
    apply sum_congr rfl; intro i hi
    have a1 := h4 i hi
    have a2 := h5 i hi
    have a3 : i ∈ Ia (N+1) J → fst (N+1) J ≤ i := fun h => (mem_Ico.1 h).1
    have a4 := h6 i
    by_cases b1 : i < fst (N+1) J
    · have b2 : i ∉ Ia (N+1) J := fun h => by have := a3 h; omega
      have b3 : i ∉ Ib (N+1) J := fun h => by have := a4 h; omega
      simp [a1, a2, b1, b2, b3]
    · by_cases b2 : i ∈ Ia (N+1) J <;> by_cases b3 : i ∈ Ib (N+1) J <;> simp [a1, a2, b1, b2, b3]
  by_cases hnJ : N + 1 ∈ J
  · -- the last label is in `J`
    rw [ite_eq_left hnJ] at hprS
    have hN : pr J N = m := by linarith
    set S := (Icc 1 (N+1)).filter (· ∉ J) with hS
    have hSne : S.Nonempty := by obtain ⟨i, h1, h2, h3⟩ := hgap; exact ⟨i, mem_filter.2 ⟨mem_Icc.2 ⟨h1, h2⟩, h3⟩⟩
    set q := S.max' hSne with hq
    have q0 := mem_filter.1 (S.max'_mem hSne)
    rw [← hq] at q0
    have q1 := mem_Icc.1 q0.1
    have qN : q ≤ N := by
      have : q ≠ N + 1 := fun h => q0.2 (h ▸ hnJ)
      omega
    have q2 : ∀ i, q < i → i ≤ N + 1 → i ∈ J := by
      intro i h1 h2; by_contra h
      have := S.le_max' i (mem_filter.2 ⟨mem_Icc.2 ⟨by omega, h2⟩, h⟩)
      omega
    have q3 : ∀ j, q ≤ j → j ≤ N → pr J j = m - (N - j) := by
      intro j h1 h2
      induction h2 using Nat.decreasingInduction with
      | self => rw [hN]; ring
      | of_succ j hj ih =>
        have := ih (by omega)
        rw [pr_succ, ite_eq_left (q2 (j+1) (by omega) (by omega))] at this
        push_cast at this; linarith
    have f5 : fst (N+1) J ≤ q := by
      by_contra h; exact q0.2 (f4 q q1.1 (by omega) (Or.inl hnJ))
    have hb : blk (N+1) J = Ico 1 (fst (N+1) J) ∪ Icc (q+1) (N+1) := by
      ext j; rw [blk, mem_filter, mem_union, mem_Ico, mem_Icc]
      constructor
      · rintro ⟨h1, h2 | h2⟩
        · exact Or.inl ⟨(mem_Icc.1 (hJ h1)).1, h2⟩
        · right; refine ⟨?_, (mem_Icc.1 (hJ h1)).2⟩
          by_contra h; exact q0.2 (h2 (mem_Icc.2 ⟨by omega, by omega⟩))
      · rintro (h | h)
        · exact ⟨f4 j h.1 h.2 (Or.inl hnJ), Or.inl h.2⟩
        · exact ⟨q2 j (by omega) h.2, Or.inr fun i hi => by have := mem_Icc.1 hi; exact q2 i (by omega) this.2⟩
    have hbc : (blk (N+1) J).card = (fst (N+1) J - 1) + (N + 1 - q) := by
      rw [hb, card_union_of_disjoint, Nat.card_Ico, Nat.card_Icc]
      · omega
      · rw [disjoint_left]; intro i h1 h2; have := mem_Ico.1 h1; have := mem_Icc.1 h2; omega
    have hle : (blk (N+1) J).card ≤ J.card := card_le_card (filter_subset _ _)
    have hIb : ∀ j, j ∈ Ib (N+1) J ↔ j ∈ J ∧ fst (N+1) J ≤ j ∧ j < q := by
      intro j; rw [Ib, mem_sdiff, hb, mem_union, mem_Ico, mem_Icc]
      constructor
      · rintro ⟨h1, h2⟩
        have := mem_Icc.1 (hJ h1)
        have : j ≠ q := fun h => q0.2 (h ▸ h1)
        exact ⟨h1, by omega, by omega⟩
      · rintro ⟨h1, h2, h3⟩; exact ⟨h1, by omega⟩
    have hIa : ∀ j, j ∈ Ia (N+1) J ↔ fst (N+1) J ≤ j ∧ j + (N - q) ≤ m := by
      intro j; rw [Ia, mem_Ico, hbc, hc]; rw [hbc, hc] at hle; omega
    have s1 : Ia (N+1) J ⊆ Icc 1 N := fun j hj => by have := (hIa j).1 hj; exact mem_Icc.2 ⟨by omega, by omega⟩
    have s2 : Ib (N+1) J ⊆ Icc 1 N := fun j hj => by have := (hIb j).1 hj; exact mem_Icc.2 ⟨by omega, by omega⟩
    have s3 : ∀ j ∈ Ib (N+1) J, fst (N+1) J ≤ j := fun j hj => ((hIb j).1 hj).2.1
    refine ⟨fin (fun i => i + (N - q) ≤ m) (fun i => i < q ∧ i ∈ J)
      (eta_eq hm hJ hc x _ _ (D_in hm hN q q1.1 qN q0.2 q3) (U_in hm hN q q1.1 qN q0.2 q3)) s1 s2 ?_ ?_ s3, s1, s2, s3⟩
    · intro i hi; rw [hIa]; rw [hbc, hc] at hle; omega
    · intro i hi; have := mem_Icc.1 hi; rw [hIb]
      constructor
      · rintro ⟨h1, h2⟩; by_cases h : i < fst (N+1) J
        · exact Or.inl h
        · exact Or.inr ⟨h2, by omega, h1⟩
      · rintro (h | h)
        · exact ⟨by omega, f4 i this.1 h (Or.inl hnJ)⟩
        · exact ⟨h.2.2, h.1⟩
  · -- the last label is not in `J`
    rw [ite_eq_right hnJ] at hprS
    have hN : pr J N = m + 1 := by linarith
    set p := J.min' h0 with hp
    have p0 : p ∈ J := J.min'_mem h0
    have p1 := mem_Icc.1 (hJ p0)
    have pN : p ≤ N := by
      have : p ≠ N + 1 := fun h => hnJ (h ▸ p0)
      omega
    have p2 : ∀ i ∈ J, p ≤ i := fun i hi => J.min'_le i hi
    have p3 : pr J (p-1) = 0 := pr_zero_of _ _ fun i h1 h2 h => by have := p2 i h; omega
    have f5 : p < fst (N+1) J := by
      obtain ⟨j, h1, h2⟩ := f3.resolve_left hnJ
      have := p2 j h1; omega
    have f6 : ∀ i, p ≤ i → i < fst (N+1) J → i ∈ J := by
      intro i h1 h2
      rcases h1.eq_or_lt with h | h
      · exact h ▸ p0
      · exact f4 i (by omega) h2 (Or.inr ⟨p, p0, h⟩)
    have hb : blk (N+1) J = Ico p (fst (N+1) J) := by
      ext j; rw [blk, mem_filter, mem_Ico]
      constructor
      · rintro ⟨h1, h2 | h2⟩
        · exact ⟨p2 j h1, h2⟩
        · exact absurd (h2 (mem_Icc.2 ⟨(mem_Icc.1 (hJ h1)).2, le_rfl⟩)) hnJ
      · rintro h; exact ⟨f6 j h.1 h.2, Or.inl h.2⟩
    have hbc : (blk (N+1) J).card = fst (N+1) J - p := by rw [hb, Nat.card_Ico]
    have hle : (blk (N+1) J).card ≤ J.card := card_le_card (filter_subset _ _)
    have hpk : p + (m + 1) ≤ N + 1 := by
      have : J ⊆ Ico p (N+1) := fun i hi => by
        have h1 := mem_Icc.1 (hJ hi)
        have h2 : i ≠ N + 1 := fun h => hnJ (h ▸ hi)
        exact mem_Ico.2 ⟨p2 i hi, by omega⟩
      have := card_le_card this
      rw [Nat.card_Ico] at this; omega
    have hIb : ∀ j, j ∈ Ib (N+1) J ↔ j ∈ J ∧ fst (N+1) J ≤ j := by
      intro j; rw [Ib, mem_sdiff, hb, mem_Ico]
      constructor
      · rintro ⟨h1, h2⟩; have := p2 j h1; exact ⟨h1, by omega⟩
      · rintro ⟨h1, h2⟩; exact ⟨h1, by omega⟩
    have hIa : ∀ j, j ∈ Ia (N+1) J ↔ fst (N+1) J ≤ j ∧ j < p + (m + 1) := by
      intro j; rw [Ia, mem_Ico, hbc, hc]; rw [hbc, hc] at hle; omega
    have s1 : Ia (N+1) J ⊆ Icc 1 N := fun j hj => by have := (hIa j).1 hj; exact mem_Icc.2 ⟨by omega, by omega⟩
    have s2 : Ib (N+1) J ⊆ Icc 1 N := fun j hj => by
      have h1 := ((hIb j).1 hj).1
      have h2 := mem_Icc.1 (hJ h1)
      have h3 : j ≠ N + 1 := fun h => hnJ (h ▸ h1)
      exact mem_Icc.2 ⟨by omega, by omega⟩
    have s3 : ∀ j ∈ Ib (N+1) J, fst (N+1) J ≤ j := fun j hj => ((hIb j).1 hj).2
    refine ⟨fin (fun i => i < p + (m+1)) (fun i => i < p ∨ i ∈ J)
      (eta_eq hm hJ hc x _ _ (D_out hm hN p p1.1 pN p0 p3) (U_out hm hN p p1.1 pN p0 p3)) s1 s2 ?_ ?_ s3, s1, s2, s3⟩
    · intro i hi; rw [hIa]; rw [hbc, hc] at hle; omega
    · intro i hi; rw [hIb]
      constructor
      · rintro (h | h)
        · left; omega
        · by_cases h' : i < fst (N+1) J
          · exact Or.inl h'
          · exact Or.inr ⟨h, by omega⟩
      · rintro (h | h)
        · by_cases h' : i < p
          · exact Or.inl h'
          · exact Or.inr (f6 i (by omega) h)
        · exact Or.inr h.1

/-! ### Main results -/

/-- **Conjecture 9.1 of Cachazo and Early.** For all `1 ≤ k ≤ n-1` (here `n = N+1`) and every `k`-element subset `J` of
`{1,…,n}`, the planar basis element `η_J` on the minimal kinematics is `∑_{i ∈ I_a} x_i - ∑_{i ∈ I_b} x_i`. -/
theorem planar_basis_MK (N k : ℕ) [NeZero N] (hk : 1 ≤ k) (hkN : k ≤ N) (J : Finset ℕ) (hJ : J ⊆ Icc 1 (N+1))
    (hc : J.card = k) (x : ℕ → ℝ) :
    eta (N+1) k (Nat.succ_pos N) (sMK N k x) J = ∑ i ∈ Ia (N+1) J, x i - ∑ i ∈ Ib (N+1) J, x i := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  exact (main_aux hkN hJ hc x).1

/-- both sets consist of labels in `1,…,n-1`, and they have the same size -/
theorem Ia_Ib_basic (N k : ℕ) [NeZero N] (hk : 1 ≤ k) (hkN : k ≤ N) (J : Finset ℕ) (hJ : J ⊆ Icc 1 (N+1)) (hc : J.card = k) :
    Ia (N+1) J ⊆ Icc 1 N ∧ Ib (N+1) J ⊆ Icc 1 N ∧ (Ia (N+1) J).card = (Ib (N+1) J).card := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  obtain ⟨-, h1, h2, -⟩ := main_aux hkN hJ hc 0
  refine ⟨h1, h2, ?_⟩
  rw [Ia, Ib, Nat.card_Ico, card_sdiff_of_subset (show blk (N+1) J ⊆ J from filter_subset _ _)]; omega

/-- **The second half of Conjecture 9.1**: `i < j` for all `i ∈ I_a \ I_b` and `j ∈ I_b \ I_a`. -/
theorem noncrossing (N k : ℕ) [NeZero N] (hk : 1 ≤ k) (hkN : k ≤ N) (J : Finset ℕ) (hJ : J ⊆ Icc 1 (N+1)) (hc : J.card = k)
    (i j : ℕ) (hi : i ∈ Ia (N+1) J \ Ib (N+1) J) (hj : j ∈ Ib (N+1) J \ Ia (N+1) J) : i < j := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  obtain ⟨-, -, -, h⟩ := main_aux hkN hJ hc 0
  have h1 := (mem_sdiff.1 hi).1
  have h2 := mem_sdiff.1 hj
  have h3 := h j h2.1
  have h4 := h2.2
  rw [Ia, mem_Ico] at h1 h4
  omega

/-- `η_J` vanishes on the minimal kinematics when `J` is a cyclic interval (the frozen case) -/
theorem frozen (N k : ℕ) [NeZero N] (hk : 1 ≤ k) (hkN : k ≤ N) (s : ℕ) (hs : s ≤ N) (x : ℕ → ℝ) :
    eta (N+1) k (Nat.succ_pos N) (sMK N k x) ((range k).image fun r => (s + r) % (N+1) + 1) = 0 := by
  set J := (range k).image fun r => (s + r) % (N+1) + 1 with hJd
  have hmod : ∀ r < k, (s + r) % (N+1) = if s + r ≤ N then s + r else s + r - (N+1) := by
    intro r hr; split_ifs with h
    · exact Nat.mod_eq_of_lt (by omega)
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  have hmem : ∀ i, i ∈ J ↔ (s < i ∧ i ≤ s + k ∧ i ≤ N + 1) ∨ (1 ≤ i ∧ i + (N + 1) ≤ s + k) := by
    intro i; rw [hJd, mem_image]
    constructor
    · rintro ⟨r, hr, rfl⟩; have hr := mem_range.1 hr
      rw [hmod r hr]; split_ifs <;> omega
    · rintro (h | h)
      · exact ⟨i - s - 1, mem_range.2 (by omega), by rw [hmod _ (by omega), ite_eq_left (by omega)]; omega⟩
      · exact ⟨i + N - s, mem_range.2 (by omega), by rw [hmod _ (by omega), ite_eq_right (by omega)]; omega⟩
  have hJ : J ⊆ Icc 1 (N+1) := fun i hi => by have := (hmem i).1 hi; exact mem_Icc.2 ⟨by omega, by omega⟩
  have hc : J.card = k := by
    rw [hJd, card_image_of_injOn, card_range]
    intro r hr t ht h
    have hr := mem_range.1 (mem_coe.1 hr); have ht := mem_range.1 (mem_coe.1 ht)
    simp only [hmod r hr, hmod t ht] at h
    split_ifs at h <;> omega
  have hIb : Ib (N+1) J = ∅ := by
    rw [Ib, sdiff_eq_empty_iff_subset]; intro j hj
    rw [blk, mem_filter]; refine ⟨hj, ?_⟩
    by_cases h : j < fst (N+1) J
    · exact Or.inl h
    · right
      have hgap : ∃ i, 1 ≤ i ∧ i ≤ N+1 ∧ i ∉ J := by
        by_contra h; push Not at h
        have := card_le_card (fun i hi => h i (mem_Icc.1 hi).1 (mem_Icc.1 hi).2 : Icc 1 (N+1) ⊆ J)
        rw [Nat.card_Icc] at this; omega
      obtain ⟨⟨f1, f2, f3⟩, -⟩ := fst_spec hJ ⟨j, hj⟩ hgap
      intro i hi
      have hi := mem_Icc.1 hi
      have hj' := (hmem j).1 hj
      rw [hmem] at f2 f3 ⊢
      rcases f3 with f3 | ⟨l, l1, l2⟩
      · omega
      · rw [hmem] at l1; omega
  have hcard := (Ia_Ib_basic N k hk hkN J hJ hc).2.2
  rw [hIb, card_empty, card_eq_zero] at hcard
  rw [planar_basis_MK N k hk hkN J hJ hc x, hcard, hIb]; simp

end PlanarBasis
#print axioms PlanarBasis.planar_basis_MK
#print axioms PlanarBasis.noncrossing
#print axioms PlanarBasis.frozen
