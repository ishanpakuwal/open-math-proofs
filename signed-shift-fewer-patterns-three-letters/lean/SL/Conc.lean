import SL.LemC
import SL.Main

/-!
Concrete definitions from Elizalde–Moore (arXiv 1711.05213), Section 3, and the link from
Definition 3.1 to Lemma C: the invalid σ-segmentations number at most
Θ′_k(n) = 2 Σ_{1 ≤ c ≤ (n-1)/2} k^{n-1-c}.
Permutations of 1..n are functions ℕ → ℕ (value 0 outside 1..n); σ t = true means σ_t = +.
-/
namespace SL
open Finset Classical
noncomputable section

/-- π is a permutation of 1..n. -/
structure IsPerm (n : ℕ) (π : ℕ → ℕ) : Prop where
  range : ∀ i, 1 ≤ i → i ≤ n → 1 ≤ π i ∧ π i ≤ n
  inj : ∀ i j, 1 ≤ i → i ≤ n → 1 ≤ j → j ≤ n → π i = π j → i = j
  zero : ∀ i, ¬ (1 ≤ i ∧ i ≤ n) → π i = 0

/-- the permutations of 1..n, as functions on ℕ -/
def permsF (n : ℕ) : Finset (ℕ → ℕ) :=
  univ.image (fun π : Equiv.Perm (Fin n) =>
    fun i => if h : 1 ≤ i ∧ i ≤ n then (π ⟨i - 1, by omega⟩ : ℕ) + 1 else 0)

lemma isPerm_of_mem {n : ℕ} {π : ℕ → ℕ} (h : π ∈ permsF n) : IsPerm n π := by
  simp only [permsF, mem_image, mem_univ, true_and] at h
  obtain ⟨p, rfl⟩ := h
  constructor
  · intro i h1 h2; rw [dif_pos ⟨h1, h2⟩]; have := (p ⟨i-1, by omega⟩).isLt; omega
  · intro i j h1 h2 h3 h4 e
    rw [dif_pos ⟨h1, h2⟩, dif_pos ⟨h3, h4⟩] at e
    have := p.injective (Fin.ext (by omega : ((p ⟨i-1, by omega⟩ : Fin n) : ℕ) = p ⟨j-1, by omega⟩) )
    simp [Fin.ext_iff] at this; omega
  · intro i h; rw [dif_neg h]

/-- sequences (e₀, …, e_k) with entries ≤ n, extended by 0 -/
def segsF (n k : ℕ) : Finset (ℕ → ℕ) :=
  univ.image (fun e : Fin (k+1) → Fin (n+1) => fun t => if h : t ≤ k then (e ⟨t, by omega⟩ : ℕ) else 0)

def rel' (s : Bool) (x y : ℕ) : Prop := if s then x < y else y < x

/-- Definition 3.1: E = (e₀, …, e_k) is a σ-segmentation of π̂⋆.  The position of ⋆ in π̂⋆ is
π n and the entry of π̂⋆ at position π i (i < n) is π (i+1), so (a) says: positions of block t
other than ⋆ carry increasing (σ t = +) or decreasing (σ t = −) entries.  (b)–(e) use the
equivalent forms given in the paper. -/
structure IsSeg (n k : ℕ) (σ : ℕ → Bool) (π E : ℕ → ℕ) : Prop where
  e0 : E 0 = 0
  ek : E k = n
  mono : ∀ t < k, E t ≤ E (t+1)
  out : ∀ t, k < t → E t = 0
  a : ∀ t < k, ∀ i j, 1 ≤ i → i < n → 1 ≤ j → j < n → E t < π i → π i < π j → π j ≤ E (t+1) →
    rel' (σ t) (π (i+1)) (π (j+1))
  b : σ 0 = true → π (n-1) = 2 → π n = 1 → E 1 = 0
  c : σ (k-1) = true → π (n-1) = n-1 → π n = n → E (k-1) = n-1
  d : σ 0 = false → σ (k-1) = false → π (n-2) = n-1 → π (n-1) = 1 → π n = n →
    E 1 = 0 ∨ E (k-1) = n-1
  e : σ 0 = false → σ (k-1) = false → π (n-2) = 2 → π (n-1) = n → π n = 1 →
    E 1 = 0 ∨ E (k-1) = n
  f : ∀ t, 1 ≤ t → t ≤ k-1 → E t ≠ π n

/-- the block of a position v: z = t when e_t < v ≤ e_{t+1}; the prefix is zᵢ = Z (π i) -/
def Z (k : ℕ) (E : ℕ → ℕ) (v : ℕ) : ℕ := Nat.findGreatest (fun t => E t < v) (k-1)

/-- z[a, n-1] = (z[b, n-1])² for the prefix of E -/
def PowSq (n k : ℕ) (π E : ℕ → ℕ) (a b : ℕ) : Prop :=
  n - a = 2 * (n - b) ∧ ∀ m < n - a, Z k E (π (a+m)) = Z k E (π (b + m % (n-b)))

/-- Definitions 3.4 and 3.5: the segmentation is invalid (π n ∉ {1, n} is forced by x, y) -/
def Invalid (n k : ℕ) (π E : ℕ → ℕ) : Prop :=
  ∃ x y, 1 ≤ x ∧ x < n ∧ 1 ≤ y ∧ y < n ∧ π x = π n + 1 ∧ π y + 1 = π n ∧
    (PowSq n k π E x y ∨ PowSq n k π E y x)

/-- Consequence of Elizalde–Moore Lemma 3.11 (cited): if p = q² then q is primitive, and if
q = p² then p is primitive. -/
def Lemma311 (n k : ℕ) (σ : ℕ → Bool) : Prop :=
  ∀ π E x y, π ∈ permsF n → IsSeg n k σ π E → 1 ≤ x → x < n → 1 ≤ y → y < n →
    π x = π n + 1 → π y + 1 = π n →
    (PowSq n k π E x y → Prim x (n-y) (fun i => Z k E (π i))) ∧
    (PowSq n k π E y x → Prim y (n-x) (fun i => Z k E (π i)))

def invPairs (n k : ℕ) (σ : ℕ → Bool) : Finset ((ℕ → ℕ) × (ℕ → ℕ)) :=
  (permsF n ×ˢ segsF n k).filter (fun pe => IsSeg n k σ pe.1 pe.2 ∧ Invalid n k pe.1 pe.2)

/-- Θ′_k(n) -/
def ThK (n k : ℕ) : ℕ := 2 * ∑ c ∈ Icc 1 ((n-1)/2), k^(n-1-c)

section
variable {n k : ℕ} {σ : ℕ → Bool} {π E : ℕ → ℕ}

lemma E_mono (h : IsSeg n k σ π E) : ∀ s t, s ≤ t → t ≤ k → E s ≤ E t := by
  intro s t hst htk
  induction t, hst using Nat.le_induction with
  | base => exact le_refl _
  | succ t hs ih => exact (ih (by omega)).trans (h.mono t (by omega))

lemma Z_le (v : ℕ) : Z k E v ≤ k - 1 := Nat.findGreatest_le _

lemma Z_spec (h : IsSeg n k σ π E) (hk : 1 ≤ k) {v : ℕ} (h1 : 1 ≤ v) (h2 : v ≤ n) :
    E (Z k E v) < v ∧ v ≤ E (Z k E v + 1) := by
  have p0 : E 0 < v := by rw [h.e0]; omega
  constructor
  · exact Nat.findGreatest_spec (P := fun t => E t < v) (Nat.zero_le _) p0
  · by_cases hz : Z k E v + 1 ≤ k - 1
    · have := Nat.findGreatest_is_greatest (P := fun t => E t < v) (by unfold Z at *; omega) hz
      simp only [not_lt] at this; exact this
    · have : Z k E v + 1 = k := by have := Z_le (k := k) (E := E) v; omega
      rw [this, h.ek]; exact h2

lemma Z_mono (v w : ℕ) (hvw : v ≤ w) : Z k E v ≤ Z k E w := by
  unfold Z; exact Nat.findGreatest_mono_left (fun t ht => lt_of_lt_of_le ht hvw) _

lemma Z_eq (h : IsSeg n k σ π E) {t v : ℕ} (ht : t ≤ k - 1) (h1 : E t < v) (h2 : v ≤ E (t+1)) :
    Z k E v = t := by
  unfold Z
  rw [Nat.findGreatest_eq_iff]
  refine ⟨ht, fun _ => h1, ?_⟩
  intro s hs hsk hlt
  have := E_mono h (t+1) s (by omega) (by omega)
  omega

/-- Lemma 3.10 from the definitions. -/
lemma L310_of_seg (h : IsSeg n k σ π E) (hk : 1 ≤ k) (hP : IsPerm n π) (b c : ℕ) (hn : b + 2*c = n) :
    L310 b c (fun i => Z k E (π i)) (fun t => σ t = false) (fun i => (π i : ℤ)) := by
  intro i j hi hin hj hjn hlt
  have hlt' : π i < π j := by simp only at hlt; exact_mod_cast hlt
  simp only
  have ri := hP.range i hi (by omega); have rj := hP.range j hj (by omega)
  rcases Nat.lt_or_ge (Z k E (π i)) (Z k E (π j)) with hz | hz
  · exact Or.inl hz
  · have he : Z k E (π i) = Z k E (π j) := le_antisymm (Z_mono _ _ hlt'.le) hz
    right
    refine ⟨he, ?_⟩
    have s1 := (Z_spec h hk ri.1 ri.2).1
    have s2 := (Z_spec h hk rj.1 rj.2).2
    rw [← he] at s2
    have := h.a (Z k E (π i)) (by have := Z_le (k := k) (E := E) (π i); omega) i j hi (by omega) hj (by omega) s1 hlt' s2
    unfold rel' at this
    constructor
    · intro hs; simp only [Bool.not_eq_false] at hs; rw [if_pos hs] at this; exact_mod_cast this
    · intro hs; rw [if_neg (by simp [hs])] at this; exact_mod_cast this

lemma perm_surj (hP : IsPerm n π) : ∀ v, 1 ≤ v → v ≤ n → ∃ j, 1 ≤ j ∧ j ≤ n ∧ π j = v := by
  intro v h1 h2
  have := Finset.surj_on_of_inj_on_of_card_le (s := Icc 1 n) (t := Icc 1 n) (fun j _ => π j)
    (fun a ha => by rw [mem_Icc] at ha ⊢; exact hP.range a ha.1 ha.2)
    (fun a b ha hb e => by rw [mem_Icc] at ha hb; exact hP.inj a b ha.1 ha.2 hb.1 hb.2 e) le_rfl
    v (by rw [mem_Icc]; omega)
  obtain ⟨j, hj, e⟩ := this
  rw [mem_Icc] at hj; exact ⟨j, hj.1, hj.2, e.symm⟩

lemma perm_cnt (hP : IsPerm n π) {i : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ n) :
    ((Icc 1 n).filter (fun j => π j ≤ π i)).card = π i := by
  have hr := hP.range i h1 h2
  have : ((Icc 1 n).filter (fun j => π j ≤ π i)).image π = Icc 1 (π i) := by
    ext v; simp only [mem_image, mem_filter, mem_Icc]
    constructor
    · rintro ⟨j, ⟨⟨a, b⟩, c⟩, rfl⟩; exact ⟨(hP.range j a b).1, c⟩
    · rintro ⟨a, b⟩
      obtain ⟨j, j1, j2, e⟩ := perm_surj hP v a (by omega)
      exact ⟨j, ⟨⟨j1, j2⟩, by omega⟩, e⟩
  rw [← card_image_of_injOn (f := π), this, Nat.card_Icc]; · omega
  intro a ha b hb e
  simp only [coe_filter, mem_Icc, Set.mem_setOf_eq] at ha hb
  exact hP.inj a b ha.1.1 ha.1.2 hb.1.1 hb.1.2 e

lemma perm_eq_of_order {π' : ℕ → ℕ} (hP : IsPerm n π) (hP' : IsPerm n π')
    (ho : ∀ i j, 1 ≤ i → i ≤ n → 1 ≤ j → j ≤ n → ((π i : ℤ) < π j ↔ (π' i : ℤ) < π' j)) : π = π' := by
  funext i
  by_cases hi : 1 ≤ i ∧ i ≤ n
  · rw [← perm_cnt hP hi.1 hi.2, ← perm_cnt hP' hi.1 hi.2]
    congr 1; apply filter_congr
    intro j hj; rw [mem_Icc] at hj
    have := ho i j hi.1 hi.2 hj.1 hj.2
    constructor
    · intro a; by_contra b; push Not at b
      have : (π i : ℤ) < π j := this.mpr (by exact_mod_cast b)
      omega
    · intro a; by_contra b; push Not at b
      have : (π' i : ℤ) < π' j := this.mp (by exact_mod_cast b)
      omega
  · rw [hP.zero i hi, hP'.zero i hi]

lemma E_le (hk : 1 ≤ k) (hP : IsPerm n π) {E' : ℕ → ℕ} (h : IsSeg n k σ π E) (h' : IsSeg n k σ π E')
    (hz : ∀ i, 1 ≤ i → i < n → Z k E (π i) = Z k E' (π i)) (t : ℕ) (ht1 : 1 ≤ t) (ht2 : t ≤ k - 1) :
    E t ≤ E' t := by
  by_contra hc; push Not at hc
  have hvn : E t ≤ n := by have := E_mono h t k (by omega) le_rfl; rw [h.ek] at this; exact this
  obtain ⟨j, j1, j2, e⟩ := perm_surj hP (E t) (by omega) hvn
  have hjn : j ≠ n := by intro hj; subst hj; exact h.f t ht1 ht2 e.symm
  have a1 : Z k E (E t) < t := by
    by_contra hh; push Not at hh
    have := (Z_spec h hk (v := E t) (by omega) hvn).1
    have := E_mono h t (Z k E (E t)) hh (by have := Z_le (k := k) (E := E) (E t); omega)
    omega
  have a2 : t ≤ Z k E' (E t) := Nat.le_findGreatest ht2 hc
  have := hz j j1 (by omega); rw [e] at this; omega

lemma E_eq (hk : 1 ≤ k) (hP : IsPerm n π) {E' : ℕ → ℕ} (h : IsSeg n k σ π E) (h' : IsSeg n k σ π E')
    (hz : ∀ i, 1 ≤ i → i < n → Z k E (π i) = Z k E' (π i)) : E = E' := by
  funext t
  rcases Nat.eq_zero_or_pos t with h0 | h0
  · rw [h0, h.e0, h'.e0]
  rcases Nat.lt_or_ge t k with hk' | hk'
  · exact le_antisymm (E_le hk hP h h' hz t h0 (by omega))
      (E_le hk hP h' h (fun i a b => (hz i a b).symm) t h0 (by omega))
  rcases Nat.eq_or_lt_of_le hk' with e | e
  · rw [← e, h.ek, h'.ek]
  · rw [h.out t e, h'.out t e]

end

/-- Lemma 3.10 is preserved by complementing values and letters. -/
lemma L310_compl {b c K : ℕ} {z : ℕ → ℕ} {neg : ℕ → Prop} {π : ℕ → ℤ} (C : ℤ)
    (h : L310 b c z neg π) (hz : ∀ i, 1 ≤ i → i < b + 2*c → z i ≤ K) :
    L310 b c (fun i => K - z i) (fun t => neg (K - t)) (fun i => C - π i) := by
  intro i j hi hin hj hjn hlt
  simp only at hlt ⊢
  have := h j i hj hjn hi hin (by linarith)
  have zi := hz i hi hin; have zj := hz j hj hjn
  rcases this with a | ⟨e, a1, a2⟩
  · left; omega
  · right
    refine ⟨by omega, ?_, ?_⟩
    · intro hn; rw [show K - (K - z i) = z j by omega] at hn; have := a1 hn; linarith
    · intro hn; rw [show K - (K - z i) = z j by omega] at hn; have := a2 hn; linarith


lemma L310_congr {b c : ℕ} {z z' : ℕ → ℕ} {neg : ℕ → Prop} {π : ℕ → ℤ}
    (hz : ∀ i, 1 ≤ i → i < b + 2*c → z i = z' i) (h : L310 b c z neg π) : L310 b c z' neg π := by
  intro i j hi hin hj hjn hlt
  have := h i j hi hin hj hjn hlt
  rw [hz i hi hin, hz j hj hjn] at this; exact this

lemma Prim_compl {b c K : ℕ} {z : ℕ → ℕ} (hz : ∀ i, 1 ≤ i → i < b + 2*c → z i ≤ K) (hb : 1 ≤ b)
    (h : Prim b c z) : Prim b c (fun i => K - z i) := by
  intro r h1 h2
  obtain ⟨t, ht, hne⟩ := h r h1 h2
  refine ⟨t, ht, ?_⟩
  have a := hz (b + c + (t + r) % c) (by omega) (by have := Nat.mod_lt (t+r) (show c > 0 by omega); omega)
  have b' := hz (b + c + t) (by omega) (by omega)
  simp only; omega

section
variable {n k : ℕ} {σ : ℕ → Bool}

/-- an invalid segmentation with the shorter word of length c; ty = true: p = q², false: q = p² -/
def GoodT (n k : ℕ) (π E : ℕ → ℕ) (c : ℕ) (ty : Bool) : Prop :=
  1 ≤ c ∧ 2*c < n ∧ PowSq n k π E (n-2*c) (n-c) ∧
  (ty = true → π (n-2*c) = π n + 1 ∧ π (n-c) + 1 = π n) ∧
  (ty = false → π (n-c) = π n + 1 ∧ π (n-2*c) + 1 = π n)

lemma good_of_inv {π E : ℕ → ℕ} (h : Invalid n k π E) : ∃ c ty, GoodT n k π E c ty := by
  obtain ⟨x, y, x1, xn, y1, yn, ex, ey, hp | hp⟩ := h
  · have h1 := hp.1
    refine ⟨n - y, true, by omega, by omega, ?_, ?_, by simp⟩
    · rw [show n - 2*(n-y) = x by omega, show n - (n-y) = y by omega]; exact hp
    · intro _; rw [show n - 2*(n-y) = x by omega, show n - (n-y) = y by omega]; exact ⟨ex, ey⟩
  · have h1 := hp.1
    refine ⟨n - x, false, by omega, by omega, ?_, by simp, ?_⟩
    · rw [show n - 2*(n-x) = y by omega, show n - (n-x) = x by omega]; exact hp
    · intro _; rw [show n - 2*(n-x) = y by omega, show n - (n-x) = x by omega]; exact ⟨ex, ey⟩

lemma rep {π E : ℕ → ℕ} {c : ℕ} (hc : 1 ≤ c) (h2 : 2*c < n) (hp : PowSq n k π E (n-2*c) (n-c)) :
    ∀ i, n - c ≤ i → i < n → Z k E (π i) = Z k E (π (i - c)) := by
  intro i h1 h3
  have a := hp.2 (i - (n-2*c)) (by omega)
  have b := hp.2 (i - c - (n-2*c)) (by omega)
  rw [show n - (n-c) = c by omega] at a b
  rw [show n - 2*c + (i - (n-2*c)) = i by omega] at a
  rw [show n - 2*c + (i - c - (n-2*c)) = i - c by omega] at b
  rw [a, b]
  congr 3
  rw [show i - (n - 2*c) = (i - c - (n-2*c)) + c by omega, Nat.add_mod_right]

def keyW (n c : ℕ) (f : ℕ → ℕ) : ℕ → ℕ := fun i => if 1 ≤ i ∧ i ≤ n - 1 - c then f i else 0

def cOf (n k : ℕ) (pe : (ℕ → ℕ) × (ℕ → ℕ)) : ℕ :=
  if h : ∃ c ty, GoodT n k pe.1 pe.2 c ty then h.choose else 0
def tyOf (n k : ℕ) (pe : (ℕ → ℕ) × (ℕ → ℕ)) : Bool :=
  if h : ∃ ty, GoodT n k pe.1 pe.2 (cOf n k pe) ty then h.choose else false
def key (n k : ℕ) (pe : (ℕ → ℕ) × (ℕ → ℕ)) : ℕ × Bool × (ℕ → ℕ) :=
  (cOf n k pe, tyOf n k pe, keyW n (cOf n k pe) (fun i => Z k pe.2 (pe.1 i)))

lemma good_key {pe : (ℕ → ℕ) × (ℕ → ℕ)} (h : Invalid n k pe.1 pe.2) :
    GoodT n k pe.1 pe.2 (cOf n k pe) (tyOf n k pe) := by
  have hex := good_of_inv h
  have h1 : ∃ ty, GoodT n k pe.1 pe.2 (cOf n k pe) ty := by
    unfold cOf; rw [dif_pos hex]; exact hex.choose_spec
  unfold tyOf; rw [dif_pos h1]; exact h1.choose_spec

def Wset (n k c : ℕ) : Finset (ℕ → ℕ) :=
  univ.image (fun u : Fin (n-1-c) → Fin k =>
    fun i => if h : 1 ≤ i ∧ i ≤ n-1-c then (u ⟨i-1, by omega⟩ : ℕ) else 0)

def Tset (n k : ℕ) : Finset (ℕ × Bool × (ℕ → ℕ)) :=
  (Icc 1 ((n-1)/2)).biUnion (fun c => ((univ : Finset Bool) ×ˢ Wset n k c).image (fun bw => (c, bw.1, bw.2)))

lemma card_Tset : (Tset n k).card ≤ ThK n k := by
  unfold Tset ThK
  refine card_biUnion_le.trans ?_
  rw [mul_sum]
  apply sum_le_sum; intro c _
  refine card_image_le.trans ?_
  rw [card_product, card_univ, Fintype.card_bool]
  gcongr
  unfold Wset; refine card_image_le.trans ?_
  rw [card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]

lemma core (hk : 1 ≤ k) (h311 : Lemma311 n k σ) {π1 E1 π2 E2 : ℕ → ℕ} {c : ℕ} {ty : Bool}
    (hp1 : π1 ∈ permsF n) (hp2 : π2 ∈ permsF n) (hs1 : IsSeg n k σ π1 E1) (hs2 : IsSeg n k σ π2 E2)
    (g1 : GoodT n k π1 E1 c ty) (g2 : GoodT n k π2 E2 c ty)
    (hw : keyW n c (fun i => Z k E1 (π1 i)) = keyW n c (fun i => Z k E2 (π2 i))) :
    π1 = π2 ∧ E1 = E2 := by
  have P1 := isPerm_of_mem hp1; have P2 := isPerm_of_mem hp2
  obtain ⟨c1, c2, pw1, t1, f1⟩ := g1
  obtain ⟨-, -, pw2, t2, f2⟩ := g2
  have hz : ∀ i, 1 ≤ i → i < n → Z k E1 (π1 i) = Z k E2 (π2 i) := by
    have low : ∀ i, 1 ≤ i → i ≤ n - 1 - c → Z k E1 (π1 i) = Z k E2 (π2 i) := by
      intro i a b; have := congrFun hw i; unfold keyW at this
      rw [if_pos ⟨a, b⟩, if_pos ⟨a, b⟩] at this; exact this
    intro i a b
    by_cases hi : i ≤ n - 1 - c
    · exact low i a hi
    · rw [rep c1 c2 pw1 i (by omega) b, rep c1 c2 pw2 i (by omega) b]; exact low _ (by omega) (by omega)
  set b := n - 2*c with hb
  have hbn : b + 2*c = n := by omega
  have hb1 : 1 ≤ b := by omega
  set z := fun i => Z k E1 (π1 i) with hzdef
  have L1 := L310_of_seg hs1 hk P1 b c hbn
  have L2 : L310 b c z (fun t => σ t = false) (fun i => (π2 i : ℤ)) :=
    L310_congr (fun i a h => (hz i a (by omega)).symm) (L310_of_seg hs2 hk P2 b c hbn)
  have zle : ∀ i, 1 ≤ i → i < b + 2*c → z i ≤ k - 1 := fun i _ _ => Z_le _
  have inj1 : ∀ i j, 1 ≤ i → i ≤ b + 2*c → 1 ≤ j → j ≤ b + 2*c → (π1 i : ℤ) = π1 j → i = j :=
    fun i j a b' c' d e => P1.inj i j a (by omega) c' (by omega) (by exact_mod_cast e)
  have inj2 : ∀ i j, 1 ≤ i → i ≤ b + 2*c → 1 ≤ j → j ≤ b + 2*c → (π2 i : ℤ) = π2 j → i = j :=
    fun i j a b' c' d e => P2.inj i j a (by omega) c' (by omega) (by exact_mod_cast e)
  have hbc : b + c = n - c := by omega
  have hπ : π1 = π2 := by
    apply perm_eq_of_order P1 P2
    cases ty with
    | true =>
      obtain ⟨a1, a2⟩ := t1 rfl; obtain ⟨b1, b2⟩ := t2 rfl
      have A1 : Adj b c (fun i => (π1 i : ℤ)) := by
        refine ⟨?_, ?_, inj1⟩
        · simp only; rw [hbc, hbn]; push_cast; omega
        · simp only; rw [hbn]; push_cast; omega
      have A2 : Adj b c (fun i => (π2 i : ℤ)) := by
        refine ⟨?_, ?_, inj2⟩
        · simp only; rw [hbc, hbn]; push_cast; omega
        · simp only; rw [hbn]; push_cast; omega
      have Pr := (h311 π1 E1 b (n-c) hp1 hs1 hb1 (by omega) (by omega) (by omega) a1 a2).1
        pw1
      rw [show n - (n - c) = c by omega] at Pr
      intro i j hi hin hj hjn
      exact lemmaC c1 hb1 L1 L2 A1 A2 Pr i j hi (by omega) hj (by omega)
    | false =>
      obtain ⟨a1, a2⟩ := f1 rfl; obtain ⟨b1, b2⟩ := f2 rfl
      have L1c := L310_compl ((n:ℤ)+1) L1 zle
      have L2c := L310_compl ((n:ℤ)+1) L2 zle
      have A1 : Adj b c (fun i => ((n:ℤ)+1) - (π1 i : ℤ)) := by
        refine ⟨?_, ?_, ?_⟩
        · simp only; rw [hbc, hbn]; push_cast; omega
        · simp only; rw [hbn]; push_cast; omega
        · intro i j a b' c' d e; exact inj1 i j a b' c' d (by linarith)
      have A2 : Adj b c (fun i => ((n:ℤ)+1) - (π2 i : ℤ)) := by
        refine ⟨?_, ?_, ?_⟩
        · simp only; rw [hbc, hbn]; push_cast; omega
        · simp only; rw [hbn]; push_cast; omega
        · intro i j a b' c' d e; exact inj2 i j a b' c' d (by linarith)
      have Pr := (h311 π1 E1 (n-c) b hp1 hs1 (by omega) (by omega) hb1 (by omega) a1 a2).2
        pw1
      rw [show n - (n - c) = c by omega] at Pr
      have Prc := Prim_compl zle hb1 Pr
      intro i j hi hin hj hjn
      have := lemmaC c1 hb1 L1c L2c A1 A2 Prc j i hj (by omega) hi (by omega)
      constructor
      · intro h; have := this.mp (by linarith); linarith
      · intro h; have := this.mpr (by linarith); linarith
  subst hπ
  exact ⟨rfl, E_eq hk P1 hs1 hs2 hz⟩

/-- The link from Definition 3.1 to Lemma C: at most Θ′_k(n) invalid pairs (π, E). -/
theorem inv_le (hk : 1 ≤ k) (h311 : Lemma311 n k σ) : (invPairs n k σ).card ≤ ThK n k := by
  refine le_trans ?_ card_Tset
  apply card_le_card_of_injOn (key n k)
  · intro pe hpe
    rw [mem_coe] at hpe ⊢
    simp only [invPairs, mem_filter, mem_product] at hpe
    obtain ⟨⟨hπ, _⟩, hS, hI⟩ := hpe
    obtain ⟨c1, c2, -, -, -⟩ := good_key hI
    simp only [Tset, mem_biUnion, mem_image, mem_product, mem_univ, true_and, mem_Icc]
    refine ⟨cOf n k pe, ⟨c1, by omega⟩, (tyOf n k pe, keyW n (cOf n k pe) (fun i => Z k pe.2 (pe.1 i))), ?_, rfl⟩
    simp only [Wset, mem_image, mem_univ, true_and]
    refine ⟨fun j => ⟨Z k pe.2 (pe.1 (j+1)), by have := Z_le (k := k) (E := pe.2) (pe.1 (j+1)); omega⟩, ?_⟩
    funext i; unfold keyW
    by_cases h : 1 ≤ i ∧ i ≤ n - 1 - cOf n k pe
    · simp only [dif_pos h, if_pos h]; rw [show i - 1 + 1 = i by omega]
    · simp only [dif_neg h, if_neg h]
  · intro p1 hp1 p2 hp2 heq
    rw [mem_coe] at hp1 hp2
    simp only [invPairs, mem_filter, mem_product] at hp1 hp2
    obtain ⟨⟨hπ1, _⟩, hS1, hI1⟩ := hp1
    obtain ⟨⟨hπ2, _⟩, hS2, hI2⟩ := hp2
    have g1 := good_key hI1; have g2 := good_key hI2
    simp only [key, Prod.mk.injEq] at heq
    obtain ⟨ec, et, ew⟩ := heq
    rw [et, ec] at g1
    rw [ec] at ew
    obtain ⟨a, b⟩ := core hk h311 hπ1 hπ2 hS1 hS2 g1 g2 ew
    exact Prod.ext a b

end
end
end SL
