import Mathlib

open SimpleGraph Finset

namespace PackC

variable {V : Type*}

/-- A packing colouring with colours `1, …, k`: two distinct vertices of colour `i`
are at distance more than `i`. -/
def IsPacking (G : SimpleGraph V) (k : ℕ) (c : V → ℕ) : Prop :=
  (∀ v, 1 ≤ c v ∧ c v ≤ k) ∧ ∀ u v, u ≠ v → c u = c v → c u < G.dist u v

/-- The packing chromatic number. -/
noncomputable def packChrom (G : SimpleGraph V) : ℕ := sInf {k | ∃ c, IsPacking G k c}

/-- Subdivide the edge `xy`: the new vertex is `none`. -/
def subdivide (H : SimpleGraph V) (x y : V) : SimpleGraph (Option V) where
  Adj a b := match a, b with
    | some u, some v => H.Adj u v ∧ ¬((u = x ∧ v = y) ∨ (u = y ∧ v = x))
    | none, some v => v = x ∨ v = y
    | some u, none => u = x ∨ u = y
    | none, none => False
  symm := ⟨by
    intro a b h
    cases a <;> cases b <;> simp_all
    exact ⟨h.1.symm, by tauto⟩⟩
  loopless := ⟨by
    intro a h; cases a <;> simp_all⟩

/-- Contract the edge `uv` of `G`: `v` is merged into `u`. -/
def contract [DecidableEq V] (G : SimpleGraph V) (u v : V) : SimpleGraph {w : V // w ≠ v} where
  Adj a b := a ≠ b ∧ ∃ p q, G.Adj p q ∧ (if p = v then u else p) = a.1 ∧
    (if q = v then u else q) = b.1
  symm := ⟨by
    intro a b ⟨h1, p, q, h, hp, hq⟩
    exact ⟨Ne.symm h1, q, p, h.symm, hq, hp⟩⟩
  loopless := ⟨by intro a h; exact h.1 rfl⟩

theorem packChrom_le {G : SimpleGraph V} {k : ℕ} {c : V → ℕ} (h : IsPacking G k c) :
    packChrom G ≤ k := Nat.sInf_le ⟨c, h⟩

theorem exists_opt [Fintype V] (G : SimpleGraph V) :
    ∃ c, IsPacking G (packChrom G) c := by
  have hne : {k | ∃ c, IsPacking G k c}.Nonempty := by
    classical
    refine ⟨Fintype.card V, fun v => (Fintype.equivFin V v).val + 1, ?_, ?_⟩
    · intro v; have := (Fintype.equivFin V v).isLt; constructor <;> simp only <;> omega
    · intro u v huv h
      simp only [Nat.add_right_cancel_iff] at h
      exact absurd ((Fintype.equivFin V).injective (Fin.ext h)) huv
  exact Nat.sInf_mem hne

theorem packChrom_iso {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H) :
    packChrom G = packChrom H := by
  have key : ∀ k, (∃ c, IsPacking G k c) ↔ (∃ c, IsPacking H k c) := by
    intro k; constructor
    · rintro ⟨c, h1, h2⟩
      refine ⟨fun w => c (f.symm w), fun w => h1 _, fun u v huv he => ?_⟩
      have := h2 _ _ (fun h => huv (f.symm.injective h)) he
      have e2 := f.symm.dist_eq u v
      simp only at this ⊢; rw [← e2]; exact this
    · rintro ⟨c, h1, h2⟩
      refine ⟨fun w => c (f w), fun w => h1 _, fun u v huv he => ?_⟩
      have := h2 _ _ (fun h => huv (f.injective h)) he
      have e2 := f.dist_eq u v
      simp only at this ⊢; rw [← e2]; exact this
  unfold packChrom; simp_rw [key]

/-- Lower bound on distance from a function that grows by at most one along edges. -/
theorem dist_ge_of_lip (G : SimpleGraph V) (g : V → ℤ) (hg : ∀ a b, G.Adj a b → g b ≤ g a + 1)
    {u v : V} (hr : G.Reachable u v) : g v - g u ≤ G.dist u v := by
  obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_dist
  have key : ∀ (a b : V) (q : G.Walk a b), g b - g a ≤ q.length := by
    intro a b q
    induction q with
    | nil => simp
    | cons h q ih =>
      rw [Walk.length_cons]; have := hg _ _ h; push_cast; linarith
  have := key _ _ p; rw [hp] at this; exact this

/-- Walk of length at most `k`. -/
def WL (G : SimpleGraph V) (k : ℕ) (a b : V) : Prop := ∃ p : G.Walk a b, p.length ≤ k

theorem WL.refl (G : SimpleGraph V) (a : V) : WL G 0 a a := ⟨Walk.nil, le_refl _⟩
theorem WL.adj {G : SimpleGraph V} {a b : V} (h : G.Adj a b) : WL G 1 a b :=
  ⟨Walk.cons h Walk.nil, by simp⟩
theorem WL.trans {G : SimpleGraph V} {a b c : V} {k l : ℕ} (h1 : WL G k a b) (h2 : WL G l b c) :
    WL G (k + l) a c := by
  obtain ⟨p, hp⟩ := h1; obtain ⟨q, hq⟩ := h2
  exact ⟨p.append q, by rw [Walk.length_append]; omega⟩
theorem WL.symm {G : SimpleGraph V} {a b : V} {k : ℕ} (h : WL G k a b) : WL G k b a := by
  obtain ⟨p, hp⟩ := h; exact ⟨p.reverse, by rw [Walk.length_reverse]; exact hp⟩
theorem WL.mono {G : SimpleGraph V} {a b : V} {k l : ℕ} (h : WL G k a b) (hkl : k ≤ l) :
    WL G l a b := by obtain ⟨p, hp⟩ := h; exact ⟨p, by omega⟩
theorem WL.dist_le {G : SimpleGraph V} {a b : V} {k : ℕ} (h : WL G k a b) : G.dist a b ≤ k := by
  obtain ⟨p, hp⟩ := h; exact (SimpleGraph.dist_le p).trans hp
theorem WL.reach {G : SimpleGraph V} {a b : V} {k : ℕ} (h : WL G k a b) : G.Reachable a b := by
  obtain ⟨p, _⟩ := h; exact ⟨p⟩


/-! ## The chain of cliques -/

/-- Vertices: `pr j t` is private vertex `t` of clique `C_j` (`0 ≤ j ≤ P`, `P + 2` per
clique); `cu k` is the cut vertex `s_{k+2}` shared by `C_{k+1}` and `C_{k+2}`; `x ∈ C_0`,
`y ∈ C_1` are the ends of the link edge. -/
inductive HV (P : ℕ)
  | pr (j : Fin (P + 1)) (t : Fin (P + 2))
  | cu (k : Fin (P - 1))
  | x
  | y
  deriving DecidableEq, Fintype

variable {P : ℕ}

/-- Membership of a vertex in the clique `C_c`. -/
def inC (c : ℕ) : HV P → Prop
  | .pr j _ => j.val = c
  | .cu k => c = k.val + 1 ∨ c = k.val + 2
  | .x => c = 0
  | .y => c = 1

/-- The graph `H`: cliques `C_0, …, C_P` plus the edge `xy`. -/
def Hg (P : ℕ) : SimpleGraph (HV P) where
  Adj u v := u ≠ v ∧ ((∃ c, inC c u ∧ inC c v) ∨ (u = .x ∧ v = .y) ∨ (u = .y ∧ v = .x))
  symm := ⟨by
    rintro u v ⟨h1, ⟨c, h2, h3⟩ | h | h⟩
    · exact ⟨Ne.symm h1, Or.inl ⟨c, h3, h2⟩⟩
    · exact ⟨Ne.symm h1, Or.inr (Or.inr ⟨h.2, h.1⟩)⟩
    · exact ⟨Ne.symm h1, Or.inr (Or.inl ⟨h.2, h.1⟩)⟩⟩
  loopless := ⟨fun u h => h.1 rfl⟩

/-- `G = S_e(H)`, the link `xy` subdivided. -/
abbrev Gg (P : ℕ) : SimpleGraph (Option (HV P)) := subdivide (Hg P) .x .y

theorem H_adj_of_clique {u v : HV P} {c : ℕ} (h : u ≠ v) (hu : inC c u) (hv : inC c v) :
    (Hg P).Adj u v := ⟨h, Or.inl ⟨c, hu, hv⟩⟩

theorem not_xy_of_clique {u v : HV P} {c : ℕ} (hu : inC c u) (hv : inC c v) :
    ¬((u = .x ∧ v = .y) ∨ (u = .y ∧ v = .x)) := by
  rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp [inC] at hu hv <;> omega

theorem G_adj_of_clique {u v : HV P} {c : ℕ} (h : u ≠ v) (hu : inC c u) (hv : inC c v) :
    (Gg P).Adj (some u) (some v) := ⟨H_adj_of_clique h hu hv, not_xy_of_clique hu hv⟩

/-- Spine vertices: `spv 1 = y`, `spv m = s_m` for `2 ≤ m ≤ P`. -/
def spv (P : ℕ) (m : ℕ) : HV P :=
  if h : 2 ≤ m ∧ m ≤ P then .cu ⟨m - 2, by omega⟩ else .y

theorem spv_in (m : ℕ) (h1 : 1 ≤ m) (h2 : m < P) :
    inC m (spv P m) ∧ inC m (spv P (m + 1)) ∧ spv P m ≠ spv P (m + 1) := by
  unfold spv
  refine ⟨?_, ?_, ?_⟩
  · split_ifs with h <;> simp [inC] <;> omega
  · split_ifs with h <;> simp [inC] <;> omega
  · split_ifs with h h' h' <;> simp <;> omega

theorem spine {W : Type*} (Γ : SimpleGraph W) (ι : HV P → W)
    (hΓ : ∀ a b c, a ≠ b → inC c a → inC c b → Γ.Adj (ι a) (ι b)) :
    ∀ k l, 1 ≤ k → k ≤ l → l ≤ P → WL Γ (l - k) (ι (spv P k)) (ι (spv P l)) := by
  intro k l hk hkl hl
  induction l, hkl using Nat.le_induction with
  | base => simpa using WL.refl Γ _
  | succ l hkl ih =>
    have h := spv_in (P := P) l (by omega) (by omega)
    have := (ih (by omega)).trans (WL.adj (hΓ _ _ _ h.2.2 h.1 h.2.1))
    exact this.mono (by omega)


/-! ## Distances in `H` from above -/

def eH : HV P → ℕ
  | .pr j _ => if j.val = 0 then 0 else j.val + 1
  | .cu k => k.val + 2
  | .x => 1
  | .y => 1

def sR (P : ℕ) : HV P → ℕ
  | .pr j _ => if j.val = 0 then 1 else if j.val < P then j.val + 1 else P
  | .cu k => k.val + 2
  | .x => 1
  | .y => 1

def sL : HV P → ℕ
  | .pr j _ => if j.val ≤ 1 then 1 else j.val
  | .cu k => k.val + 2
  | .x => 1
  | .y => 1

def wt : HV P → ℕ
  | .pr j _ => if j.val = 0 then 2 else 1
  | .cu _ => 0
  | .x => 1
  | .y => 0

theorem hspine (_hP : 2 ≤ P) : ∀ k l, 1 ≤ k → k ≤ l → l ≤ P →
    WL (Hg P) (l - k) (spv P k) (spv P l) :=
  spine (Hg P) id (fun _ _ _ h ha hb => H_adj_of_clique h ha hb)

theorem spv_cu (k : Fin (P - 1)) : spv P (k.val + 2) = .cu k := by
  unfold spv; rw [dif_pos (by omega)]; simp

theorem spv_one : spv P 1 = .y := by unfold spv; rw [dif_neg (by omega)]

theorem anchorR (hP : 2 ≤ P) (a : HV P) : WL (Hg P) (wt a) a (spv P (sR P a)) ∧
    1 ≤ sR P a ∧ sR P a ≤ P := by
  cases a with
  | pr j t =>
    simp only [wt, sR]
    by_cases h0 : j.val = 0
    · simp only [h0, ↓reduceIte, spv_one]
      refine ⟨?_, by omega, by omega⟩
      have h1 : (Hg P).Adj (.pr j t) .x := H_adj_of_clique (c := 0) (by simp) (by simp [inC, h0]) (by simp [inC])
      have h2 : (Hg P).Adj (.x : HV P) .y := ⟨by simp, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
      exact (WL.adj h1).trans (WL.adj h2)
    · simp only [h0, ↓reduceIte]
      by_cases h1 : j.val < P
      · simp only [h1, ↓reduceIte]
        refine ⟨?_, by omega, by omega⟩
        have : spv P (j.val + 1) = .cu ⟨j.val - 1, by omega⟩ := by
          have := spv_cu (P := P) ⟨j.val - 1, by omega⟩; simp only at this
          rw [show j.val - 1 + 2 = j.val + 1 by omega] at this; exact this
        rw [this]
        exact WL.adj (H_adj_of_clique (c := j.val) (by simp) (by simp [inC]) (by simp [inC]; omega))
      · simp only [h1, ↓reduceIte]
        refine ⟨?_, by omega, le_refl _⟩
        have : spv P P = .cu ⟨P - 2, by omega⟩ := by
          have := spv_cu (P := P) ⟨P - 2, by omega⟩; simp only at this
          rw [show P - 2 + 2 = P by omega] at this; exact this
        rw [this]
        exact WL.adj (H_adj_of_clique (c := j.val) (by simp) (by simp [inC]) (by simp [inC]; omega))
  | cu k =>
    simp only [wt, sR, spv_cu]; exact ⟨WL.refl _ _, by omega, by omega⟩
  | x =>
    simp only [wt, sR, spv_one]
    exact ⟨WL.adj ⟨by simp, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩, le_refl _, by omega⟩
  | y => simp only [wt, sR, spv_one]; exact ⟨WL.refl _ _, le_refl _, by omega⟩

theorem anchorL (hP : 2 ≤ P) (a : HV P) : WL (Hg P) (wt a) a (spv P (sL a)) ∧
    1 ≤ sL a ∧ sL a ≤ P := by
  cases a with
  | pr j t =>
    simp only [wt, sL]
    by_cases h0 : j.val = 0
    · have := anchorR hP (.pr j t)
      simp only [wt, sR, h0, ↓reduceIte] at this
      simp only [h0, ↓reduceIte, show (0:ℕ) ≤ 1 by omega]; exact this
    · simp only [h0, ↓reduceIte]
      by_cases h1 : j.val ≤ 1
      · simp only [h1, ↓reduceIte, spv_one]
        refine ⟨?_, le_refl _, by omega⟩
        exact WL.adj (H_adj_of_clique (c := 1) (by simp) (by simp [inC]; omega) (by simp [inC]))
      · simp only [h1, ↓reduceIte]
        refine ⟨?_, by omega, by omega⟩
        have : spv P j.val = .cu ⟨j.val - 2, by omega⟩ := by
          have := spv_cu (P := P) ⟨j.val - 2, by omega⟩; simp only at this
          rw [show j.val - 2 + 2 = j.val by omega] at this; exact this
        rw [this]
        exact WL.adj (H_adj_of_clique (c := j.val) (by simp) (by simp [inC]) (by simp [inC]; omega))
  | cu k => simp only [wt, sL, spv_cu]; exact ⟨WL.refl _ _, by omega, by omega⟩
  | x =>
    simp only [wt, sL, spv_one]
    exact ⟨WL.adj ⟨by simp, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩, le_refl _, by omega⟩
  | y => simp only [wt, sL, spv_one]; exact ⟨WL.refl _ _, le_refl _, by omega⟩

theorem dist_anchor (hP : 2 ≤ P) (a b : HV P) (h : sR P a ≤ sL b) :
    (Hg P).dist a b ≤ wt a + (sL b - sR P a) + wt b := by
  have ha := anchorR hP a; have hb := anchorL hP b
  exact ((ha.1.trans (hspine hP _ _ ha.2.1 h hb.2.2)).trans hb.1.symm).dist_le

theorem dist_C0 (a b : HV P) (ha : inC 0 a) (hb : inC 0 b) : (Hg P).dist a b ≤ 1 := by
  by_cases h : a = b
  · subst h; simp
  · exact (WL.adj (H_adj_of_clique h ha hb)).dist_le


def kap : HV P → ℕ
  | .pr j _ => j.val
  | .cu k => k.val + 1
  | .x => 0
  | .y => 1

theorem inC_kap (a : HV P) : inC (kap a) a := by cases a <;> simp [inC, kap]

theorem dist_clique (a b : HV P) {c : ℕ} (ha : inC c a) (hb : inC c b) : (Hg P).dist a b ≤ 1 := by
  by_cases h : a = b
  · subst h; simp
  · exact (WL.adj (H_adj_of_clique h ha hb)).dist_le

theorem far (hP : 2 ≤ P) (a b : HV P) (i : ℕ) (hi : 2 ≤ i) (hd : i < (Hg P).dist a b) :
    i + eH a ≤ eH b ∨ i + eH b ≤ eH a := by
  have h1 := dist_anchor hP a b
  have h2 := dist_anchor hP b a
  rw [dist_comm] at h2
  have h3 : ¬ inC (kap a) b ∨ (Hg P).dist a b ≤ 1 := by
    by_cases hb : inC (kap a) b
    · exact Or.inr (dist_clique a b (inC_kap a) hb)
    · exact Or.inl hb
  cases a with
  | pr j t =>
    obtain ⟨j, hj⟩ := j
    cases b with
    | pr j' t' =>
      obtain ⟨j', hj'⟩ := j'
      simp only [eH, sR, sL, wt, inC, kap] at *
      split_ifs at * <;> omega
    | cu k' =>
      obtain ⟨k', hk'⟩ := k'
      simp only [eH, sR, sL, wt, inC, kap] at *
      split_ifs at * <;> omega
    | x => simp only [eH, sR, sL, wt, inC, kap] at *; split_ifs at * <;> omega
    | y => simp only [eH, sR, sL, wt, inC, kap] at *; split_ifs at * <;> omega
  | cu k =>
    obtain ⟨k, hk⟩ := k
    cases b with
    | pr j' t' =>
      obtain ⟨j', hj'⟩ := j'
      simp only [eH, sR, sL, wt, inC, kap] at *
      split_ifs at * <;> omega
    | cu k' =>
      obtain ⟨k', hk'⟩ := k'
      simp only [eH, sR, sL, wt, inC, kap] at *
      omega
    | x => simp only [eH, sR, sL, wt, inC, kap] at *; omega
    | y => simp only [eH, sR, sL, wt, inC, kap] at *; omega
  | x =>
    cases b with
    | pr j' t' =>
      obtain ⟨j', hj'⟩ := j'
      simp only [eH, sR, sL, wt, inC, kap] at *; split_ifs at * <;> omega
    | cu k' => obtain ⟨k', hk'⟩ := k'; simp only [eH, sR, sL, wt, inC, kap] at *; omega
    | x => simp only [eH, sR, sL, wt, inC, kap] at *; omega
    | y => simp only [eH, sR, sL, wt, inC, kap] at *; omega
  | y =>
    cases b with
    | pr j' t' =>
      obtain ⟨j', hj'⟩ := j'
      simp only [eH, sR, sL, wt, inC, kap] at *; split_ifs at * <;> omega
    | cu k' => obtain ⟨k', hk'⟩ := k'; simp only [eH, sR, sL, wt, inC, kap] at *; omega
    | x => simp only [eH, sR, sL, wt, inC, kap] at *; omega
    | y => simp only [eH, sR, sL, wt, inC, kap] at *; omega


/-! ## Packing numbers of `H` and the lower bound -/

theorem eH_le (a : HV P) : eH a ≤ P + 1 := by
  cases a with
  | pr j t => have := j.isLt; simp only [eH]; split_ifs <;> omega
  | cu k => have := k.isLt; simp only [eH]; omega
  | x => simp [eH]
  | y => simp [eH]

theorem kap_le (hP : 2 ≤ P) (a : HV P) : kap a ≤ P := by
  cases a with
  | pr j t => have := j.isLt; simp only [kap]; omega
  | cu k => have := k.isLt; simp only [kap]; omega
  | x => simp [kap]
  | y => simp [kap]; omega

theorem class_le (hP : 2 ≤ P) (S : Finset (HV P)) (i : ℕ) (hi : 2 ≤ i)
    (hS : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → i < (Hg P).dist a b) : S.card ≤ (P + 1) / i + 1 := by
  have := Finset.card_le_card_of_injOn (fun v => eH v / i) (t := Finset.range ((P + 1) / i + 1))
    (s := S) ?_ ?_
  · simpa using this
  · intro v _
    simp only [Finset.coe_range, Set.mem_Iio]
    have := Nat.div_le_div_right (c := i) (eH_le v); omega
  · intro a ha b hb hab
    by_contra hne
    have h := far hP a b i hi (hS a ha b hb hne)
    simp only at hab
    have e1 := Nat.div_add_mod (eH a) i
    have e2 := Nat.div_add_mod (eH b) i
    have m1 := Nat.mod_lt (eH a) (by omega : i > 0)
    have m2 := Nat.mod_lt (eH b) (by omega : i > 0)
    rw [hab] at e1
    omega

theorem class_one (hP : 2 ≤ P) (S : Finset (HV P))
    (hS : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → 1 < (Hg P).dist a b) : S.card ≤ P + 1 := by
  have := Finset.card_le_card_of_injOn (fun v => kap v) (t := Finset.range (P + 1))
    (s := S) ?_ ?_
  · simpa using this
  · intro v _
    simp only [Finset.coe_range, Set.mem_Iio]
    have := kap_le hP v; omega
  · intro a ha b hb hab
    by_contra hne
    have h := hS a ha b hb hne
    simp only at hab
    have hb' : inC (kap a) b := by rw [hab]; exact inC_kap b
    have := dist_clique a b (inC_kap a) hb'
    omega

/-- `f i + 1` bounds the size of colour class `i` in `H`. -/
def fH (P i : ℕ) : ℕ := if i = 1 then P else (P + 1) / i

theorem H_lower (hP : 2 ≤ P) :
    Fintype.card (HV P) ≤ packChrom (Hg P) + ∑ i ∈ Finset.Icc 1 (P + 1), fH P i := by
  classical
  obtain ⟨c, hc1, hc2⟩ := exists_opt (Hg P)
  set K := packChrom (Hg P)
  have hcard : Fintype.card (HV P) =
      ∑ i ∈ Finset.Icc 1 K, (Finset.univ.filter (fun v => c v = i)).card := by
    rw [← Finset.card_univ]
    exact Finset.card_eq_sum_card_fiberwise (fun v _ => Finset.mem_Icc.mpr (hc1 v))
  have hcls : ∀ i ∈ Finset.Icc 1 K,
      (Finset.univ.filter (fun v => c v = i)).card ≤ fH P i + 1 := by
    intro i hi
    simp only [Finset.mem_Icc] at hi
    have hS : ∀ a ∈ Finset.univ.filter (fun v => c v = i),
        ∀ b ∈ Finset.univ.filter (fun v => c v = i), a ≠ b → i < (Hg P).dist a b := by
      intro a ha b hb hab
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      have := hc2 a b hab (by rw [ha, hb]); rw [ha] at this; exact this
    unfold fH
    split_ifs with h1
    · subst h1; exact class_one hP _ hS
    · exact class_le hP _ i (by omega) hS
  have h1 : ∑ i ∈ Finset.Icc 1 K, (Finset.univ.filter (fun v => c v = i)).card ≤
      ∑ i ∈ Finset.Icc 1 K, (fH P i + 1) := Finset.sum_le_sum hcls
  rw [Finset.sum_add_distrib] at h1
  simp only [Finset.sum_const, Nat.card_Icc, smul_eq_mul, mul_one] at h1
  have h2 : ∑ i ∈ Finset.Icc 1 K, fH P i ≤ ∑ i ∈ Finset.Icc 1 (P + 1), fH P i := by
    apply Finset.sum_le_sum_of_ne_zero
    intro i hi hne
    simp only [Finset.mem_Icc] at hi ⊢
    refine ⟨hi.1, ?_⟩
    by_contra hlt
    apply hne
    unfold fH
    rw [if_neg (by omega)]
    exact Nat.div_eq_of_lt (by omega)
  omega


/-! ## Distances in `G = S_e(H)` from below -/

/-- Position of clique `C_j` in `G`. -/
def pos (j : ℕ) : ℕ := if j = 0 then 0 else j + 2

def Lg : Option (HV P) → ℤ
  | none => 2
  | some .x => 1
  | some .y => 3
  | some (.pr j _) => (pos j.val : ℤ) + 1
  | some (.cu k) => (k.val : ℤ) + 4

theorem G_adj_cases {a b : Option (HV P)} (h : (Gg P).Adj a b) :
    (∃ u v c, a = some u ∧ b = some v ∧ inC c u ∧ inC c v) ∨
    (a = none ∧ (b = some .x ∨ b = some .y)) ∨ (b = none ∧ (a = some .x ∨ a = some .y)) := by
  cases a with
  | none =>
    cases b with
    | none => exact absurd h (by simp [subdivide])
    | some v => right; left; exact ⟨rfl, by simpa [subdivide] using h⟩
  | some u =>
    cases b with
    | none => right; right; exact ⟨rfl, by simpa [subdivide] using h⟩
    | some v =>
      left
      obtain ⟨⟨_, hc | hxy⟩, hn⟩ := (show (Hg P).Adj u v ∧ _ from h)
      · obtain ⟨c, hu, hv⟩ := hc; exact ⟨u, v, c, rfl, rfl, hu, hv⟩
      · exact absurd hxy hn

theorem Lg_lip {a b : Option (HV P)} (h : (Gg P).Adj a b) : Lg b ≤ Lg a + 1 := by
  rcases G_adj_cases h with ⟨u, v, c, rfl, rfl, hu, hv⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩
  · cases u with
    | pr j t =>
      cases v with
      | pr j' t' => simp only [inC, Lg, pos] at *; split_ifs <;> omega
      | cu k' => simp only [inC, Lg, pos] at *; split_ifs <;> omega
      | x => simp only [inC, Lg, pos] at *; split_ifs <;> omega
      | y => simp only [inC, Lg, pos] at *; split_ifs <;> omega
    | cu k =>
      cases v with
      | pr j' t' => simp only [inC, Lg, pos] at *; split_ifs <;> omega
      | cu k' => simp only [inC, Lg, pos] at *; omega
      | x => simp only [inC, Lg, pos] at *; omega
      | y => simp only [inC, Lg, pos] at *; omega
    | x =>
      cases v with
      | pr j' t' => simp only [inC, Lg, pos] at *; split_ifs <;> omega
      | cu k' => simp only [inC, Lg, pos] at *; omega
      | x => simp only [inC, Lg, pos] at *; omega
      | y => simp only [inC, Lg, pos] at *; omega
    | y =>
      cases v with
      | pr j' t' => simp only [inC, Lg, pos] at *; split_ifs <;> omega
      | cu k' => simp only [inC, Lg, pos] at *; omega
      | x => simp only [inC, Lg, pos] at *; omega
      | y => simp only [inC, Lg, pos] at *; omega
  all_goals simp [Lg]

theorem Lg_nbr {j : Fin (P + 1)} {t : Fin (P + 2)} {b : Option (HV P)}
    (h : (Gg P).Adj (some (.pr j t)) b) : Lg b ≤ (pos j.val : ℤ) + 1 := by
  rcases G_adj_cases h with ⟨u, v, c, hu', rfl, hu, hv⟩ | ⟨h1, _⟩ | ⟨_, h2 | h2⟩
  · cases hu'
    cases v with
    | pr j' t' => simp only [inC, Lg, pos] at *; split_ifs <;> omega
    | cu k' => simp only [inC, Lg, pos] at *; split_ifs <;> omega
    | x => simp only [inC, Lg, pos] at *; split_ifs <;> omega
    | y => simp only [inC, Lg, pos] at *; split_ifs <;> omega
  · cases h1
  · cases h2
  · cases h2

theorem G_reach (hP : 2 ≤ P) (v : Option (HV P)) : (Gg P).Reachable (some .y) v := by
  have hsp := spine (Gg P) some (fun _ _ _ h ha hb => G_adj_of_clique h ha hb)
  have r1 : ∀ m, 1 ≤ m → m ≤ P → (Gg P).Reachable (some .y) (some (spv P m)) := by
    intro m h1 h2
    have := (hsp 1 m (le_refl _) h1 h2).reach
    rwa [spv_one] at this
  have hxn : (Gg P).Adj (some .x) none := by simp [subdivide]
  have hny : (Gg P).Adj none (some .y) := by simp [subdivide]
  have rx : (Gg P).Reachable (some .y) (some .x) := (hxn.reachable.trans hny.reachable).symm
  cases v with
  | none => exact hny.reachable.symm
  | some u =>
    cases u with
    | pr j t =>
      by_cases h0 : j.val = 0
      · exact rx.trans (G_adj_of_clique (c := 0) (by simp) (by simp [inC]) (by simp [inC, h0])).reachable
      · by_cases h1 : j.val = 1
        · exact (G_adj_of_clique (c := 1) (by simp) (by simp [inC]) (by simp [inC, h1])).reachable
        · have hj := j.isLt
          have r := r1 j.val (by omega) (by omega)
          have hs : spv P j.val = .cu ⟨j.val - 2, by omega⟩ := by
            have := spv_cu (P := P) ⟨j.val - 2, by omega⟩; simp only at this
            rw [show j.val - 2 + 2 = j.val by omega] at this; exact this
          rw [hs] at r
          exact r.trans (G_adj_of_clique (c := j.val) (by simp) (by simp [inC]; omega)
            (by simp [inC])).reachable
    | cu k =>
      have := r1 (k.val + 2) (by omega) (by have := k.isLt; omega)
      rwa [spv_cu] at this
    | x => exact rx
    | y => exact Reachable.refl _

theorem G_dist (hP : 2 ≤ P) (j j' : Fin (P + 1)) (t t' : Fin (P + 2)) (hlt : j.val < j'.val) :
    (pos j'.val : ℤ) - pos j.val + 1 ≤ (Gg P).dist (some (.pr j t)) (some (.pr j' t')) := by
  classical
  set s : Option (HV P) := some (.pr j t)
  let g : Option (HV P) → ℤ := fun w => if w = s then 0 else max 0 (Lg w - pos j.val)
  have hr : (Gg P).Reachable s (some (.pr j' t')) := (G_reach hP s).symm.trans (G_reach hP _)
  have hg : ∀ a b, (Gg P).Adj a b → g b ≤ g a + 1 := by
    intro a b h
    have hl := Lg_lip h
    by_cases ha : a = s
    · have hb : b ≠ s := by rintro rfl; exact (Gg P).loopless.irrefl _ (ha ▸ h)
      subst ha
      have := Lg_nbr h
      simp only [g, if_neg hb, if_pos rfl]; omega
    · by_cases hb : b = s
      · simp only [g, if_pos hb]; split_ifs <;> omega
      · simp only [g, if_neg ha, if_neg hb]; omega
  have := dist_ge_of_lip (Gg P) g hg hr
  have hne : some (HV.pr j' t') ≠ s := by
    intro h; simp [s] at h; omega
  simp only [g, if_neg hne, if_pos rfl, Lg] at this
  omega


/-! ## The colouring of `G` -/

def isA : Option (HV P) → Bool
  | none => true
  | some (.pr j t) => decide ((t.val + 1) ∣ pos j.val)
  | some _ => false

def colA : Option (HV P) → ℕ
  | none => 1
  | some (.pr _ t) => t.val + 1
  | some _ => 0

theorem colA_le (v : Option (HV P)) (h : isA v = true) : 1 ≤ colA v ∧ colA v ≤ P + 2 := by
  rcases v with _ | (⟨j, t⟩ | k | _ | _)
  · simp [colA]
  · have := t.isLt; simp [colA]; omega
  all_goals simp [isA] at h

theorem pos_inj {j j' : ℕ} (h : pos j = pos j') : j = j' := by
  unfold pos at h; split_ifs at h <;> omega

theorem G_upper (hP : 2 ≤ P) :
    packChrom (Gg P) ≤ P + 2 + (Finset.univ.filter (fun v : Option (HV P) => isA v = false)).card := by
  classical
  set B := Finset.univ.filter (fun v : Option (HV P) => isA v = false)
  let c : Option (HV P) → ℕ := fun v =>
    if h : isA v = true then colA v
    else P + 3 + (B.equivFin ⟨v, by simp [B]; simpa using h⟩).val
  apply packChrom_le (c := c)
  constructor
  · intro v
    by_cases h : isA v = true
    · have := colA_le v h; simp only [c, dif_pos h]; omega
    · simp only [c, dif_neg h]
      have := (B.equivFin ⟨v, by simp [B]; simpa using h⟩).isLt; omega
  · intro u v huv hcv
    by_cases hu : isA u = true <;> by_cases hv : isA v = true
    · simp only [c, dif_pos hu, dif_pos hv] at hcv ⊢
      rcases u with _ | (⟨j, t⟩ | k | _ | _) <;> rcases v with _ | (⟨j', t'⟩ | k' | _ | _) <;>
        simp [isA] at hu hv
      · exact absurd rfl huv
      · -- none and a private vertex of colour 1
        simp only [colA] at hcv ⊢
        have hr := (G_reach hP none).symm.trans (G_reach hP (some (.pr j' t')))
        have h0 := hr.pos_dist_of_ne huv
        have h1 : (Gg P).dist none (some (.pr j' t')) ≠ 1 := by
          intro h; rw [SimpleGraph.dist_eq_one_iff_adj] at h; simp [subdivide] at h
        omega
      · simp only [colA] at hcv ⊢
        have hr := (G_reach hP (some (.pr j t))).symm.trans (G_reach hP none)
        have h0 := hr.pos_dist_of_ne huv
        have h1 : (Gg P).dist (some (.pr j t)) none ≠ 1 := by
          intro h; rw [SimpleGraph.dist_eq_one_iff_adj] at h; simp [subdivide] at h
        omega
      · simp only [colA] at hcv ⊢
        have htt : t = t' := Fin.ext (by omega)
        subst htt
        have hjj : j.val ≠ j'.val := by
          intro h; exact huv (by rw [Fin.ext h])
        obtain ⟨q, hq⟩ := hu; obtain ⟨q', hq'⟩ := hv
        rcases Nat.lt_or_gt_of_ne hjj with hlt | hlt
        · have := G_dist hP j j' t t hlt
          have hp : pos j.val < pos j'.val := by unfold pos; split_ifs <;> omega
          have : q < q' := by
            by_contra hh; push_neg at hh
            have := Nat.mul_le_mul_left (t.val + 1) hh; omega
          have : (t.val + 1) * q + (t.val + 1) ≤ (t.val + 1) * q' := by
            have := Nat.mul_le_mul_left (t.val + 1) (show q + 1 ≤ q' by omega); linarith
          omega
        · have := G_dist hP j' j t t hlt
          rw [SimpleGraph.dist_comm] at this
          have hp : pos j'.val < pos j.val := by unfold pos; split_ifs <;> omega
          have : q' < q := by
            by_contra hh; push_neg at hh
            have := Nat.mul_le_mul_left (t.val + 1) hh; omega
          have : (t.val + 1) * q' + (t.val + 1) ≤ (t.val + 1) * q := by
            have := Nat.mul_le_mul_left (t.val + 1) (show q' + 1 ≤ q by omega); linarith
          omega
    · have := colA_le u hu
      simp only [c, dif_pos hu, dif_neg hv] at hcv; omega
    · have := colA_le v hv
      simp only [c, dif_neg hu, dif_pos hv] at hcv; omega
    · simp only [c, dif_neg hu, dif_neg hv] at hcv
      have := (B.equivFin).injective (Fin.ext (by omega : (B.equivFin ⟨u, by simp [B]; simpa using hu⟩).val
        = (B.equivFin ⟨v, by simp [B]; simpa using hv⟩).val))
      exact absurd (congrArg Subtype.val this) huv


/-! ## Counting -/

def low (P i : ℕ) : ℕ := if i = 1 then P + 1 else if i = 2 then (P + 2) / 2 else (P + 2) / i + 1

def Jt (P t : ℕ) : Finset (Fin (P + 1)) :=
  Finset.univ.filter (fun j : Fin (P + 1) => (t + 1) ∣ pos j.val)

theorem mem_Jt (t : ℕ) (j : Fin (P + 1)) : j ∈ Jt P t ↔ (t + 1) ∣ pos j.val := by
  simp [Jt]

theorem card_Jt (hP : 2 ≤ P) (t : ℕ) : low P (t + 1) ≤ (Jt P t).card := by
  unfold low
  split_ifs with h1 h2
  · have : Jt P t = Finset.univ := by
      ext j; simp [Jt, show t = 0 by omega]
    rw [this, Finset.card_univ, Fintype.card_fin]
  · have := Finset.card_le_card_of_injOn
      (fun m : ℕ => (⟨min (if m = 0 then 0 else 2 * m) P, by omega⟩ : Fin (P + 1)))
      (s := Finset.range ((P + 2) / 2)) (t := Jt P t) ?_ ?_
    · simpa using this
    · intro m hm
      simp only [Finset.coe_range, Set.mem_Iio] at hm
      have hb := Nat.div_mul_le_self (P + 2) 2
      have : m * 2 + 2 ≤ (P + 2) / 2 * 2 := by nlinarith
      rw [Finset.mem_coe, mem_Jt]
      show (t + 1) ∣ pos (min (if m = 0 then 0 else 2 * m) P)
      rw [show t + 1 = 2 by omega]
      by_cases hm0 : m = 0
      · simp [hm0, pos]
      · rw [if_neg hm0, min_eq_left (by omega)]
        unfold pos; rw [if_neg (by omega)]
        exact ⟨m + 1, by ring⟩
    · intro m hm m' hm' he
      simp only [Finset.coe_range, Set.mem_Iio] at hm hm'
      have hb := Nat.div_mul_le_self (P + 2) 2
      have : m * 2 + 2 ≤ (P + 2) / 2 * 2 := by nlinarith
      have : m' * 2 + 2 ≤ (P + 2) / 2 * 2 := by nlinarith
      simp only [Fin.mk.injEq] at he
      split_ifs at he <;> omega
  · set i := t + 1 with hi
    have hi3 : 3 ≤ i := by omega
    have := Finset.card_le_card_of_injOn
      (fun m : ℕ => (⟨min (if m = 0 then 0 else m * i - 2) P, by omega⟩ : Fin (P + 1)))
      (s := Finset.range ((P + 2) / i + 1)) (t := Jt P t) ?_ ?_
    · simpa using this
    · intro m hm
      simp only [Finset.coe_range, Set.mem_Iio] at hm
      have hb := Nat.div_mul_le_self (P + 2) i
      have hm2 : m * i ≤ (P + 2) / i * i := Nat.mul_le_mul_right i (by omega)
      have hmi : m ≠ 0 → i ≤ m * i := fun h => Nat.le_mul_of_pos_left i (by omega)
      rw [Finset.mem_coe, mem_Jt]
      show (t + 1) ∣ pos (min (if m = 0 then 0 else m * i - 2) P)
      rw [← hi]
      by_cases hm0 : m = 0
      · simp [hm0, pos]
      · have := hmi hm0
        rw [if_neg hm0, min_eq_left (by omega)]
        unfold pos
        rw [if_neg (by omega), show m * i - 2 + 2 = m * i by omega]
        exact Dvd.intro_left m rfl
    · intro m hm m' hm' he
      simp only [Finset.coe_range, Set.mem_Iio] at hm hm'
      have hb := Nat.div_mul_le_self (P + 2) i
      have h1 : m * i ≤ (P + 2) / i * i := Nat.mul_le_mul_right i (by omega)
      have h2 : m' * i ≤ (P + 2) / i * i := Nat.mul_le_mul_right i (by omega)
      have hmi : m ≠ 0 → i ≤ m * i := fun h => Nat.le_mul_of_pos_left i (by omega)
      have hmi' : m' ≠ 0 → i ≤ m' * i := fun h => Nat.le_mul_of_pos_left i (by omega)
      simp only [Fin.mk.injEq] at he
      by_cases hm0 : m = 0 <;> by_cases hm0' : m' = 0
      · omega
      · have := hmi' hm0'; simp only [hm0, hm0', ↓reduceIte] at he; omega
      · have := hmi hm0; simp only [hm0, hm0', ↓reduceIte] at he; omega
      · have := hmi hm0; have := hmi' hm0'
        simp only [hm0, hm0', ↓reduceIte] at he
        have : m * i = m' * i := by omega
        exact Nat.eq_of_mul_eq_mul_right (by omega) this

theorem A_card (hP : 2 ≤ P) :
    1 + ∑ t ∈ Finset.range (P + 2), low P (t + 1) ≤
      (Finset.univ.filter (fun v : Option (HV P) => isA v = true)).card := by
  classical
  set S := (Finset.univ.sigma (fun t : Fin (P + 2) => Jt P t.val)).image
    (fun p => some (HV.pr p.2 p.1))
  have hS : S.card = ∑ t : Fin (P + 2), (Jt P t.val).card := by
    rw [Finset.card_image_of_injective, Finset.card_sigma]
    rintro ⟨t, j⟩ ⟨t', j'⟩ h
    simp only [Option.some.injEq, HV.pr.injEq] at h
    obtain ⟨rfl, rfl⟩ := h; rfl
  have hsub : insert none S ⊆ Finset.univ.filter (fun v : Option (HV P) => isA v = true) := by
    intro v hv
    simp only [Finset.mem_insert, S, Finset.mem_image, Finset.mem_sigma, Finset.mem_univ,
      true_and] at hv
    rcases hv with rfl | ⟨⟨t, j⟩, hj, rfl⟩
    · rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, rfl⟩
    · rw [mem_Jt] at hj
      rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
      show decide ((t.val + 1) ∣ pos j.val) = true
      simpa using hj
  have hnone : none ∉ S := by simp [S]
  have := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hnone, hS] at this
  have h2 : ∑ t ∈ Finset.range (P + 2), low P (t + 1) ≤ ∑ t : Fin (P + 2), (Jt P t.val).card := by
    rw [Fin.sum_univ_eq_sum_range (fun t => (Jt P t).card)]
    exact Finset.sum_le_sum (fun t _ => card_Jt hP t)
  omega

theorem sum_Icc_shift (f : ℕ → ℕ) (n : ℕ) :
    ∑ i ∈ Finset.Icc 1 n, f i = ∑ t ∈ Finset.range n, f (t + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih, Finset.sum_Icc_succ_top (by omega)]

/-- The arithmetic: the gain counts the divisors `i ≥ 3` of `P + 2 = 2^(M+2)`. -/
theorem key_sum (M : ℕ) (P : ℕ) (hPdef : P + 2 = 2 ^ (M + 2)) :
    ∑ t ∈ Finset.range (P + 1), fH P (t + 1) + (P + 2 + M) ≤
      ∑ t ∈ Finset.range (P + 2), low P (t + 1) := by
  classical
  let w : ℕ → ℕ := fun i => (if i = 2 then 0 else 1) + (if 3 ≤ i ∧ i ∣ P + 2 then 1 else 0)
  have term : ∀ t ∈ Finset.range (P + 2), fH P (t + 1) + w (t + 1) ≤ low P (t + 1) := by
    intro t _
    simp only [fH, low, w]
    by_cases h1 : t + 1 = 1
    · simp [h1]
    · by_cases h2 : t + 1 = 2
      · simp only [h2, ↓reduceIte, show ¬ (2:ℕ) = 1 by omega, show ¬ (3 ≤ 2) by omega,
          false_and]
        have := Nat.div_le_div_right (c := 2) (show P + 1 ≤ P + 2 by omega); omega
      · simp only [h1, h2, ↓reduceIte]
        by_cases h3 : 3 ≤ t + 1 ∧ (t + 1) ∣ P + 2
        · rw [if_pos h3, show P + 2 = (P + 1) + 1 by omega, Nat.succ_div_of_dvd h3.2]
        · rw [if_neg h3]
          have := Nat.div_le_div_right (c := t + 1) (show P + 1 ≤ P + 2 by omega); omega
  have hsum := Finset.sum_le_sum term
  rw [Finset.sum_add_distrib] at hsum
  have hlast : ∑ t ∈ Finset.range (P + 2), fH P (t + 1) = ∑ t ∈ Finset.range (P + 1), fH P (t + 1) := by
    rw [Finset.sum_range_succ]
    simp [fH, show P + 1 + 1 ≠ 1 by omega, Nat.div_eq_of_lt (show P + 1 < P + 1 + 1 by omega)]
  rw [hlast] at hsum
  have hw : P + 2 + M ≤ ∑ t ∈ Finset.range (P + 2), w (t + 1) := by
    simp only [w, Finset.sum_add_distrib]
    have e1 : ∑ t ∈ Finset.range (P + 2), (if t + 1 = 2 then 0 else 1) = P + 1 := by
      rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, smul_eq_mul, mul_one]
      have : (Finset.range (P + 2)).filter (fun t => ¬ t + 1 = 2) = (Finset.range (P + 2)).erase 1 := by
        ext t; simp; omega
      rw [this, Finset.card_erase_of_mem (by simp)]; simp
    have e2 : M + 1 ≤ ∑ t ∈ Finset.range (P + 2), (if 3 ≤ t + 1 ∧ t + 1 ∣ P + 2 then 1 else 0) := by
      rw [Finset.sum_boole]
      have := Finset.card_le_card_of_injOn (fun b : ℕ => 2 ^ (b + 2) - 1)
        (s := Finset.range (M + 1))
        (t := (Finset.range (P + 2)).filter (fun t => 3 ≤ t + 1 ∧ t + 1 ∣ P + 2)) ?_ ?_
      · simpa using this
      · intro b hb
        simp only [Finset.coe_range, Set.mem_Iio] at hb
        have h4 : 4 ≤ 2 ^ (b + 2) := by
          calc 4 = 2 ^ 2 := by norm_num
            _ ≤ 2 ^ (b + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
        have hle : 2 ^ (b + 2) ≤ 2 ^ (M + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
        simp only [Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq]
        refine ⟨by omega, by omega, ?_⟩
        rw [show 2 ^ (b + 2) - 1 + 1 = 2 ^ (b + 2) by omega, hPdef]
        exact Nat.pow_dvd_pow 2 (by omega)
      · intro b _ b' _ h
        simp only at h
        have h4 : 1 ≤ 2 ^ (b + 2) := Nat.one_le_two_pow
        have h4' : 1 ≤ 2 ^ (b' + 2) := Nat.one_le_two_pow
        have : 2 ^ (b + 2) = 2 ^ (b' + 2) := by omega
        have := Nat.pow_right_injective (le_refl 2) this
        omega
    omega
  omega


/-! ## Main results -/

theorem main_ineq (M : ℕ) :
    packChrom (Gg (2 ^ (M + 2) - 2)) + M ≤ packChrom (Hg (2 ^ (M + 2) - 2)) := by
  classical
  set P := 2 ^ (M + 2) - 2 with hPd
  have h4 : 4 ≤ 2 ^ (M + 2) := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (M + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hP : 2 ≤ P := by omega
  have hP2 : P + 2 = 2 ^ (M + 2) := by omega
  have hU := G_upper hP
  have hL := H_lower hP
  rw [sum_Icc_shift] at hL
  have hA := A_card hP
  have hK := key_sum M P hP2
  have hAB := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Option (HV P))))
    (fun v => isA v = true)
  simp only [Finset.card_univ, Fintype.card_option, Bool.not_eq_true] at hAB
  omega

theorem H_reach (hP : 2 ≤ P) (v : HV P) : (Hg P).Reachable .y v := by
  have hsp := hspine hP
  have r1 : ∀ m, 1 ≤ m → m ≤ P → (Hg P).Reachable .y (spv P m) := by
    intro m h1 h2
    have := (hsp 1 m (le_refl _) h1 h2).reach
    rwa [spv_one] at this
  have hxy : (Hg P).Adj .x .y := ⟨by simp, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
  cases v with
  | pr j t =>
    by_cases h0 : j.val = 0
    · exact hxy.reachable.symm.trans
        (H_adj_of_clique (c := 0) (by simp) (by simp [inC]) (by simp [inC, h0])).reachable
    · by_cases h1 : j.val = 1
      · exact (H_adj_of_clique (c := 1) (by simp) (by simp [inC]) (by simp [inC, h1])).reachable
      · have hj := j.isLt
        have r := r1 j.val (by omega) (by omega)
        have hs : spv P j.val = .cu ⟨j.val - 2, by omega⟩ := by
          have := spv_cu (P := P) ⟨j.val - 2, by omega⟩; simp only at this
          rw [show j.val - 2 + 2 = j.val by omega] at this; exact this
        rw [hs] at r
        exact r.trans (H_adj_of_clique (c := j.val) (by simp) (by simp [inC]; omega)
          (by simp [inC])).reachable
  | cu k =>
    have := r1 (k.val + 2) (by omega) (by have := k.isLt; omega)
    rwa [spv_cu] at this
  | x => exact hxy.reachable.symm
  | y => exact Reachable.refl _

/-- Contracting `x` and the subdivision vertex gives back `H`. -/
def contractIso (P : ℕ) : contract (Gg P) (some .x) none ≃g Hg P where
  toFun w := w.1.get (Option.isSome_iff_ne_none.mpr w.2)
  invFun a := ⟨some a, by simp⟩
  left_inv := by
    rintro ⟨_ | a, h⟩
    · exact absurd rfl h
    · rfl
  right_inv := fun a => rfl
  map_rel_iff' := by
    rintro ⟨_ | a, ha⟩ ⟨_ | b, hb⟩
    · exact absurd rfl ha
    · exact absurd rfl ha
    · exact absurd rfl hb
    simp only [Equiv.coe_fn_mk, Option.get_some]
    constructor
    · intro h
      by_cases hxy : (a = .x ∧ b = .y) ∨ (a = .y ∧ b = .x)
      · refine ⟨fun e => h.ne (by simpa using congrArg Subtype.val e), ?_⟩
        rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨none, some .y, by simp [subdivide], by simp, by simp⟩
        · exact ⟨some .y, none, by simp [subdivide], by simp, by simp⟩
      · refine ⟨fun e => h.ne (by simpa using congrArg Subtype.val e), some a, some b,
          ⟨h, hxy⟩, by simp, by simp⟩
    · rintro ⟨hne, p, q, hpq, hp, hq⟩
      have hab : a ≠ b := fun e => hne (by subst e; rfl)
      rcases p with _ | p <;> rcases q with _ | q
      · exact absurd hpq (by simp [subdivide])
      · simp at hp hq
        subst hp hq
        have : q = HV.x ∨ q = HV.y := by simpa [subdivide] using hpq
        rcases this with rfl | rfl
        · exact absurd rfl hab
        · exact ⟨by simp, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
      · simp at hp hq
        subst hp hq
        have : p = HV.x ∨ p = HV.y := by simpa [subdivide] using hpq
        rcases this with rfl | rfl
        · exact absurd rfl hab
        · exact ⟨by simp, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩
      · simp at hp hq
        subst hp hq
        exact hpq.1

/-- **Subdivision.** For every `M` there is a connected graph `H` with an edge `xy` such that
subdividing `xy` lowers the packing chromatic number by at least `M`. -/
theorem subdivision_unbounded (M : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (H : SimpleGraph V) (x y : V),
      H.Connected ∧ H.Adj x y ∧ packChrom (subdivide H x y) + M ≤ packChrom H := by
  set P := 2 ^ (M + 2) - 2
  have h4 : 4 ≤ 2 ^ (M + 2) := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (M + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hP : 2 ≤ P := by omega
  refine ⟨HV P, inferInstance, inferInstance, Hg P, .x, .y, ?_, ⟨by simp, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩,
    main_ineq M⟩
  haveI : Nonempty (HV P) := ⟨.x⟩
  exact ⟨fun u v => (H_reach hP u).symm.trans (H_reach hP v)⟩

/-- **Contraction** (answers the remark after Theorem 3.2 of Brešar–Klavžar–Rall–Wash):
for every `M` there is a connected graph `G` with an edge `uv` whose contraction raises the
packing chromatic number by at least `M`. -/
theorem contraction_unbounded (M : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V) (u v : V),
      G.Connected ∧ G.Adj u v ∧ packChrom G + M ≤ packChrom (contract G u v) := by
  set P := 2 ^ (M + 2) - 2
  have h4 : 4 ≤ 2 ^ (M + 2) := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (M + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hP : 2 ≤ P := by omega
  refine ⟨Option (HV P), inferInstance, inferInstance, Gg P, some .x, none, ?_,
    by simp [subdivide], ?_⟩
  · exact ⟨fun u v => (G_reach hP u).symm.trans (G_reach hP v)⟩
  · rw [packChrom_iso (contractIso P)]; exact main_ineq M

end PackC

#print axioms PackC.subdivision_unbounded
#print axioms PackC.contraction_unbounded
