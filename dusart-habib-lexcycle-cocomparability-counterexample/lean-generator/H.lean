import LCU

namespace CocompLex

open LexFam

/-! ## Basic adjacency facts -/

lemma adj_symm (E : List (ℕ × ℕ)) (u v : ℕ) : adj E u v = adj E v u := by
  unfold adj; congr 1; funext e; exact Bool.or_comm _ _

lemma adj_append (E1 E2 : List (ℕ × ℕ)) (u v : ℕ) :
    adj (E1 ++ E2) u v = (adj E1 u v || adj E2 u v) := by
  simp [adj, List.any_append]

def shE (b : ℕ) (E : List (ℕ × ℕ)) : List (ℕ × ℕ) := E.map (fun e => (e.1 + b, e.2 + b))

lemma adj_shE (b : ℕ) (E : List (ℕ × ℕ)) (u v : ℕ) :
    adj (shE b E) u v = true ↔ b ≤ u ∧ b ≤ v ∧ adj E (u - b) (v - b) = true := by
  simp only [adj, shE, List.any_map, List.any_eq_true, Function.comp, Bool.or_eq_true,
    Bool.and_eq_true, beq_iff_eq, Prod.exists]
  constructor
  · rintro ⟨a, c, h, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩
    · exact ⟨by omega, by omega, a, c, h, Or.inl ⟨by omega, by omega⟩⟩
    · exact ⟨by omega, by omega, a, c, h, Or.inr ⟨by omega, by omega⟩⟩
  · rintro ⟨hu, hv, a, c, h, (⟨h1, h2⟩ | ⟨h1, h2⟩)⟩
    · exact ⟨a, c, h, Or.inl ⟨by omega, by omega⟩⟩
    · exact ⟨a, c, h, Or.inr ⟨by omega, by omega⟩⟩

lemma adj_shE_add (b : ℕ) (E : List (ℕ × ℕ)) (u v : ℕ) :
    adj (shE b E) (u + b) (v + b) = adj E u v := by
  rw [Bool.eq_iff_iff, adj_shE]; simp

lemma adj_shE_lt (b : ℕ) (E : List (ℕ × ℕ)) (u v : ℕ) (h : u < b) : adj (shE b E) u v = false := by
  cases hh : adj (shE b E) u v
  · rfl
  · have := (adj_shE b E u v).mp hh; omega

lemma adj_Ek_lt (k u v : ℕ) (h : adj (Ek k) u v = true) : u < nV k ∧ v < nV k := by
  simp only [adj, Ek, List.any_eq_true, List.mem_filter, List.mem_product, List.mem_range,
    Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, Prod.exists] at h
  obtain ⟨a, c, ⟨⟨ha, hc⟩, _⟩, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩ := h
  · exact ⟨ha, hc⟩
  · exact ⟨hc, ha⟩

lemma adj_Ek_ge (k u v : ℕ) (h : nV k ≤ u ∨ nV k ≤ v) : adj (Ek k) u v = false := by
  cases hh : adj (Ek k) u v
  · rfl
  · have := adj_Ek_lt k u v hh; omega

/-! ## The disjoint union of copies of `G_k` and the graph `H` -/

def DE : List ℕ → List (ℕ × ℕ)
  | [] => []
  | k :: ks => Ek k ++ shE (nV k) (DE ks)

def ND : List ℕ → ℕ
  | [] => 0
  | k :: ks => nV k + ND ks

noncomputable def LD : List ℕ → List ℕ
  | [] => []
  | k :: ks => Lt k 0 ++ (LD ks).map (· + nV k)

lemma adj_DE_lt : ∀ (ks : List ℕ) (u v : ℕ), adj (DE ks) u v = true → u < ND ks ∧ v < ND ks
  | [], u, v, h => by simp [DE, adj] at h
  | k :: ks, u, v, h => by
    simp only [DE, ND, adj_append, Bool.or_eq_true] at h ⊢
    rcases h with h | h
    · have := adj_Ek_lt k u v h; omega
    · obtain ⟨hu, hv, h⟩ := (adj_shE _ _ u v).mp h
      have := adj_DE_lt ks _ _ h; omega

lemma perm_LD (hks : ∀ k ∈ ks, 3 ≤ k) : (LD ks).Perm (List.range (ND ks)) := by
  induction ks with
  | nil => simp [LD, ND]
  | cons k ks ih =>
    simp only [LD, ND]
    have h1 := perm_L0 k (hks k (by simp))
    have h2 := ih (fun k' hk' => hks k' (by simp [hk']))
    rw [List.range_add]
    apply List.Perm.append h1
    have := h2.map (· + nV k)
    refine this.trans ?_
    apply List.Perm.of_eq
    congr 1; funext x; omega

lemma comp_DE (ks : List ℕ) (hks : ∀ k ∈ ks, 3 ≤ k) : ∀ k ∈ ks, ∃ b, b + nV k ≤ ND ks ∧
    (∀ v < nV k, ∀ w < nV k, adj (DE ks) (v + b) (w + b) = adj (Ek k) v w) ∧
    (∀ d a, ¬ (b ≤ d ∧ d < b + nV k) → b ≤ a → a < b + nV k → adj (DE ks) d a = false) ∧
    (LD ks).filter (fun v => decide (b ≤ v ∧ v < b + nV k)) = (Lt k 0).map (· + b) := by
  induction ks with
  | nil => intro k hk; simp at hk
  | cons k1 ks ih =>
    intro k hk
    have hL1 : ∀ x ∈ Lt k1 0, x < nV k1 := fun x hx => by
      simpa using (perm_L0 k1 (hks k1 (by simp))).subset hx
    have hLD : ∀ x ∈ LD ks, x < ND ks := fun x hx => by
      simpa using (perm_LD (fun k' hk' => hks k' (by simp [hk']))).subset hx
    by_cases hk1 : k = k1
    · subst hk1
      refine ⟨0, by simp [ND], ?_, ?_, ?_⟩
      · intro v hv w hw
        simp only [DE, adj_append, Nat.add_zero, adj_shE_lt _ _ _ _ hv, Bool.or_false]
      · intro d a hd ha1 ha2
        simp only [DE, adj_append, adj_shE_lt _ _ _ _ (show a < nV k by omega),
          adj_symm _ d a, Bool.or_false]
        exact adj_Ek_ge k a d (Or.inr (by omega))
      · simp only [LD, List.filter_append, Nat.zero_add, zero_le, true_and, List.map_id']
        rw [List.filter_eq_self.mpr (fun x hx => by simpa using hL1 x hx),
          List.filter_eq_nil_iff.mpr (fun x hx => by
            obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx; simp)]
        simp
    · obtain ⟨b, hb, hadj, hno, hfil⟩ := ih (fun k' hk' => hks k' (by simp [hk'])) k
        (by simpa [hk1] using hk)
      refine ⟨b + nV k1, by simp [ND]; omega, ?_, ?_, ?_⟩
      · intro v hv w hw
        simp only [DE, adj_append, adj_Ek_ge k1 (v + (b + nV k1)) _ (Or.inl (by omega)),
          Bool.false_or]
        rw [show v + (b + nV k1) = (v + b) + nV k1 by omega,
          show w + (b + nV k1) = (w + b) + nV k1 by omega, adj_shE_add]
        exact hadj v hv w hw
      · intro d a hd ha1 ha2
        simp only [DE, adj_append, adj_Ek_ge k1 d a (Or.inr (by omega)), Bool.false_or]
        cases hh : adj (shE (nV k1) (DE ks)) d a
        · rfl
        · obtain ⟨h1, h2, h3⟩ := (adj_shE _ _ d a).mp hh
          rw [hno (d - nV k1) (a - nV k1) (by omega) (by omega) (by omega)] at h3
          exact absurd h3 (by simp)
      · simp only [LD, List.filter_append]
        rw [List.filter_eq_nil_iff.mpr (fun x hx => by have := hL1 x hx; simp; omega),
          List.nil_append, List.filter_map]
        have : ((fun v => decide (b + nV k1 ≤ v ∧ v < b + nV k1 + nV k)) ∘ (· + nV k1)) =
            (fun v => decide (b ≤ v ∧ v < b + nV k)) := by
          funext v; simp only [Function.comp, decide_eq_decide]; omega
        rw [this, hfil, List.map_map]
        congr 1; funext x; simp; omega

/-- `H`: a universal vertex `0` joined to the disjoint union of the `G_k`, `k ∈ ks`
(shifted by one). -/
def HE (ks : List ℕ) : List (ℕ × ℕ) := (List.range (ND ks)).map (fun v => (0, v + 1)) ++ shE 1 (DE ks)

def nH (ks : List ℕ) : ℕ := ND ks + 1

noncomputable def LH (ks : List ℕ) : List ℕ := 0 :: (LD ks).map (· + 1)

lemma adj_HE_succ (ks : List ℕ) (v w : ℕ) : adj (HE ks) (v + 1) (w + 1) = adj (DE ks) v w := by
  have : adj ((List.range (ND ks)).map (fun v => (0, v + 1))) (v + 1) (w + 1) = false := by
    simp [adj]
  simp only [HE, adj_append, this, Bool.false_or, adj_shE_add]

lemma adj_HE_zero (ks : List ℕ) (v : ℕ) (hv : v < ND ks) : adj (HE ks) 0 (v + 1) = true := by
  simp only [HE, adj_append, Bool.or_eq_true]
  left
  simp only [adj, List.any_map, List.any_eq_true, List.mem_range, Function.comp]
  exact ⟨v, hv, by simp⟩

lemma perm_LH (ks : List ℕ) (hks : ∀ k ∈ ks, 3 ≤ k) : (LH ks).Perm (List.range (nH ks)) := by
  unfold LH nH
  rw [List.range_succ_eq_map]
  exact ((perm_LD hks).map _).cons 0

/-! ## Cocomparability -/

lemma cocomp_congr (E E' : List (ℕ × ℕ)) (σ : List ℕ)
    (h : ∀ x ∈ σ, ∀ y ∈ σ, adj E x y = adj E' x y) (hc : Cocomp E σ) : Cocomp E' σ := by
  intro i j k hij hjk hik
  simp only [Fin.getElem_fin] at hik ⊢
  rw [← h _ (List.getElem_mem _) _ (List.getElem_mem _)] at hik
  rw [← h _ (List.getElem_mem _) _ (List.getElem_mem _), ← h _ (List.getElem_mem _) _ (List.getElem_mem _)]
  exact hc i j k hij hjk hik

lemma cocomp_map (b : ℕ) (E : List (ℕ × ℕ)) (l : List ℕ) (hc : Cocomp E l) :
    Cocomp (shE b E) (l.map (· + b)) := by
  intro i j k hij hjk hik
  have := hc ⟨i, by simpa using i.2⟩ ⟨j, by simpa using j.2⟩ ⟨k, by simpa using k.2⟩ hij hjk
  simp only [Fin.getElem_fin, List.getElem_map, adj_shE_add] at hik ⊢ this
  exact this hik

lemma cocomp_append (E : List (ℕ × ℕ)) (A B : List ℕ) (hA : Cocomp E A) (hB : Cocomp E B)
    (hx : ∀ a ∈ A, ∀ c ∈ B, adj E a c = false) : Cocomp E (A ++ B) := by
  intro i j k hij hjk hik
  have hij' : i.val < j.val := hij
  have hjk' : j.val < k.val := hjk
  by_cases hkA : k.val < A.length
  · have := hA ⟨i, by omega⟩ ⟨j, by omega⟩ ⟨k, hkA⟩ (by show i.val < j.val; omega) (by show j.val < k.val; omega)
    simp only [Fin.getElem_fin] at hik ⊢ this
    rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega)] at hik ⊢
    rw [List.getElem_append_left (by omega)]
    exact this hik
  · by_cases hiA : i.val < A.length
    · exfalso
      simp only [Fin.getElem_fin] at hik
      rw [List.getElem_append_left hiA, List.getElem_append_right (by omega)] at hik
      rw [hx _ (List.getElem_mem _) _ (List.getElem_mem _)] at hik
      exact absurd hik (by simp)
    · have hk2 : k.val - A.length < B.length := by have := k.2; simp at this; omega
      have := hB ⟨i - A.length, by omega⟩ ⟨j - A.length, by omega⟩ ⟨k - A.length, hk2⟩
        (by show i.val - A.length < j.val - A.length; omega)
        (by show j.val - A.length < k.val - A.length; omega)
      simp only [Fin.getElem_fin] at hik ⊢ this
      rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)] at hik ⊢
      rw [List.getElem_append_right (by omega)]
      exact this hik

lemma cocomp_cons_univ (E : List (ℕ × ℕ)) (u : ℕ) (l : List ℕ) (hl : Cocomp E l)
    (hu : ∀ x ∈ l, adj E u x = true) : Cocomp E (u :: l) := by
  intro i j k hij hjk hik
  have hij' : i.val < j.val := hij
  have hjk' : j.val < k.val := hjk
  have hk2 : k.val - 1 < l.length := by have := k.2; simp at this; omega
  obtain ⟨j', hj'⟩ : ∃ j', j.val = j' + 1 := ⟨j.val - 1, by omega⟩
  obtain ⟨k', hk'⟩ : ∃ k', k.val = k' + 1 := ⟨k.val - 1, by omega⟩
  simp only [Fin.getElem_fin, hj', hk', List.getElem_cons_succ] at hik ⊢
  by_cases hi : i.val = 0
  · left
    have : (u :: l)[i.val] = u := by simp [hi]
    rw [this]
    exact hu _ (List.getElem_mem _)
  · obtain ⟨i', hi'⟩ : ∃ i', i.val = i' + 1 := ⟨i.val - 1, by omega⟩
    simp only [hi', List.getElem_cons_succ] at hik ⊢
    exact hl ⟨i', by omega⟩ ⟨j', by omega⟩ ⟨k', by omega⟩
      (by show i' < j'; omega) (by show j' < k'; omega) hik

lemma cocomp_LD (ks : List ℕ) (hks : ∀ k ∈ ks, 3 ≤ k) : Cocomp (DE ks) (LD ks) := by
  induction ks with
  | nil => intro i; exact absurd i.2 (by simp [LD])
  | cons k ks ih =>
    have hL1 : ∀ x ∈ Lt k 0, x < nV k := fun x hx => by
      simpa using (perm_L0 k (hks k (by simp))).subset hx
    simp only [DE, LD]
    apply cocomp_append
    · apply cocomp_congr (Ek k) _ _ _ (cocomp_L0 k (hks k (by simp)))
      intro x hx y _
      rw [adj_append, adj_shE_lt _ _ _ _ (hL1 x hx)]; simp
    · apply cocomp_congr (shE (nV k) (DE ks)) _ _ _
        (cocomp_map _ _ _ (ih (fun k' hk' => hks k' (by simp [hk']))))
      intro x hx y _
      obtain ⟨x0, _, rfl⟩ := List.mem_map.mp hx
      rw [adj_append, adj_Ek_ge k _ _ (Or.inl (by omega))]; simp
    · intro a ha c hc
      obtain ⟨c0, _, rfl⟩ := List.mem_map.mp hc
      rw [adj_append, adj_Ek_ge k _ _ (Or.inr (by omega)), adj_shE_lt _ _ _ _ (hL1 a ha)]; rfl

lemma cocomp_LH (ks : List ℕ) (hks : ∀ k ∈ ks, 3 ≤ k) : Cocomp (HE ks) (LH ks) := by
  have hLD : ∀ x ∈ LD ks, x < ND ks := fun x hx => by simpa using (perm_LD hks).subset hx
  apply cocomp_cons_univ
  · apply cocomp_congr (shE 1 (DE ks)) _ _ _ (cocomp_map _ _ _ (cocomp_LD ks hks))
    intro x hx y hy
    obtain ⟨x0, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨y0, _, rfl⟩ := List.mem_map.mp hy
    rw [adj_HE_succ, adj_shE_add]
  · intro x hx
    obtain ⟨x0, hx0, rfl⟩ := List.mem_map.mp hx
    exact adj_HE_zero ks x0 (hLD x0 hx0)

/-! ## Connectedness -/

theorem connected_H (ks : List ℕ) : (G (HE ks) (nH ks)).Connected := by
  let z : Fin (nH ks) := ⟨0, by simp [nH]⟩
  have reach : ∀ v : Fin (nH ks), (G (HE ks) (nH ks)).Reachable v z := by
    intro v
    by_cases hv : v.val = 0
    · have : v = z := Fin.ext hv
      rw [this]
    · apply SimpleGraph.Adj.reachable
      simp only [G, SimpleGraph.fromRel_adj]
      refine ⟨fun h => hv (by rw [h]), Or.inr ?_⟩
      obtain ⟨w, hw⟩ : ∃ w, v.val = w + 1 := ⟨v.val - 1, by omega⟩
      have := v.2; simp only [nH] at this
      show adj (HE ks) 0 v.val = true
      rw [hw]; exact adj_HE_zero ks w (by omega)
  haveI : Nonempty (Fin (nH ks)) := ⟨z⟩
  exact SimpleGraph.Connected.mk fun u v => (reach u).trans (reach v).symm

/-! ## Periods -/

lemma period_dvd (k : ℕ) (hk : 3 ≤ k) (j P : ℕ)
    (h : (lexPlus (Ek k) (nV k))^[j + P] (Lt k 0) = (lexPlus (Ek k) (nV k))^[j] (Lt k 0)) :
    4 * k ∣ P := by
  obtain ⟨_, _, h4, hd⟩ := lexcycle_family k hk
  set f := lexPlus (Ek k) (nV k)
  set x := Lt k 0
  have hx : Function.IsPeriodicPt f (4 * k) x := h4
  have hmem : x ∈ Function.periodicPts f := Function.mk_mem_periodicPts (by omega) hx
  have hm : Function.minimalPeriod f x = 4 * k := by
    have hle := hx.minimalPeriod_le (by omega)
    have hpos := Function.minimalPeriod_pos_of_mem_periodicPts hmem
    by_contra hne
    exact hd _ hpos (by omega) (Function.iterate_minimalPeriod)
  have hP : Function.IsPeriodicPt f P (f^[j] x) := by
    unfold Function.IsPeriodicPt Function.IsFixedPt
    rw [← Function.iterate_add_apply, Nat.add_comm]; exact h
  have := hP.minimalPeriod_dvd
  rwa [Function.minimalPeriod_apply_iterate hmem, hm] at this

theorem H_period_dvd (ks : List ℕ) (hks : ∀ k ∈ ks, 3 ≤ k) (j P : ℕ)
    (h : (lexPlus (HE ks) (nH ks))^[j + P] (LH ks) = (lexPlus (HE ks) (nH ks))^[j] (LH ks)) :
    ∀ k ∈ ks, 4 * k ∣ P := by
  intro k hk
  obtain ⟨b, hb, hadj, hno, hfil⟩ := comp_DE ks hks k hk
  have hLD : ∀ x ∈ LD ks, x < ND ks := fun x hx => by simpa using (perm_LD hks).subset hx
  have T := transfer_iter (HE ks) (Ek k) (nH ks) (nV k) (b + 1) (LH ks) (Lt k 0)
    (by simp [nH]; omega) (perm_LH ks hks) (perm_L0 k (hks k hk))
    (by
      intro v hv w hw
      rw [show v + (b + 1) = (v + b) + 1 by omega, show w + (b + 1) = (w + b) + 1 by omega,
        adj_HE_succ]
      exact hadj v hv w hw)
    (by
      intro d hd a c ha1 ha2 hc1 hc2
      obtain ⟨a0, rfl⟩ : ∃ a0, a = a0 + 1 := ⟨a - 1, by omega⟩
      obtain ⟨c0, rfl⟩ : ∃ c0, c = c0 + 1 := ⟨c - 1, by omega⟩
      rcases d with _ | d0
      · rw [adj_HE_zero ks a0 (by omega), adj_HE_zero ks c0 (by omega)]
      · rw [adj_HE_succ, adj_HE_succ, hno d0 a0 (by omega) (by omega) (by omega),
          hno d0 c0 (by omega) (by omega) (by omega)])
    (by
      unfold LH
      rw [List.filter_cons_of_neg (by simp), List.filter_map]
      have : ((fun v => decide (b + 1 ≤ v ∧ v < b + 1 + nV k)) ∘ (· + 1)) =
          (fun v => decide (b ≤ v ∧ v < b + nV k)) := by
        funext v; simp only [Function.comp, decide_eq_decide]; omega
      rw [this, hfil, List.map_map]
      rfl)
  have e := (T (j + P)).1
  rw [h, (T j).1] at e
  have hinj : Function.Injective (List.map (· + (b + 1))) :=
    List.map_injective_iff.mpr (fun x y hxy => by simpa using hxy)
  exact period_dvd k (hks k hk) j P (hinj e).symm

lemma ND_eq (ks : List ℕ) : ND ks = (ks.map (fun k => 4 * k + 2)).sum := by
  induction ks with
  | nil => rfl
  | cons k ks ih => simp [ND, ih, nV]

/-- The sweep sequence from any ordering of `{0,…,n-1}` is eventually periodic. -/
theorem eventually_periodic (E : List (ℕ × ℕ)) (n : ℕ) (σ : List ℕ) (hσ : σ.Perm (List.range n)) :
    ∃ j P, 0 < P ∧ (lexPlus E n)^[j + P] σ = (lexPlus E n)^[j] σ := by
  have hperm : ∀ j, ((lexPlus E n)^[j] σ).Perm (List.range n) := by
    intro j
    induction j with
    | zero => exact hσ
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact (lexPlus_crit E n _ (ih.nodup_iff.mpr List.nodup_range)
        (fun x hx => ih.symm.subset (by simpa using hx))).1
  let S := (List.range n).permutations.toFinset
  let g : ℕ → S := fun j => ⟨(lexPlus E n)^[j] σ, by
    simp only [S, List.mem_toFinset, List.mem_permutations]; exact hperm j⟩
  obtain ⟨a, c, hac, hg⟩ := Finite.exists_ne_map_eq_of_infinite g
  have hg' : (lexPlus E n)^[a] σ = (lexPlus E n)^[c] σ := congrArg Subtype.val hg
  rcases Nat.lt_or_gt_of_ne hac with h | h
  · exact ⟨a, c - a, by omega, by rw [Nat.add_sub_cancel' h.le]; exact hg'.symm⟩
  · exact ⟨c, a - c, by omega, by rw [Nat.add_sub_cancel' h.le]; exact hg'⟩

/-- Main theorem for a list `ks` of parameters `≥ 3`: `H` is a connected cocomparability graph on
`1 + Σ (4k+2)` vertices; its LexBFS⁺ sweep sequence from the cocomparability ordering `LH` is
eventually periodic, and every eventual period is divisible by `4k` for every `k ∈ ks`. -/
theorem lexcycle_H (ks : List ℕ) (hks : ∀ k ∈ ks, 3 ≤ k) :
    (G (HE ks) (nH ks)).Connected ∧ Cocomp (HE ks) (LH ks) ∧ (LH ks).Perm (List.range (nH ks)) ∧
    nH ks = 1 + (ks.map (fun k => 4 * k + 2)).sum ∧
    (∃ j P, 0 < P ∧ (lexPlus (HE ks) (nH ks))^[j + P] (LH ks) = (lexPlus (HE ks) (nH ks))^[j] (LH ks)) ∧
    ∀ j P, (lexPlus (HE ks) (nH ks))^[j + P] (LH ks) = (lexPlus (HE ks) (nH ks))^[j] (LH ks) →
      ∀ k ∈ ks, 4 * k ∣ P :=
  ⟨connected_H ks, cocomp_LH ks hks, perm_LH ks hks, by rw [nH, ND_eq]; omega,
    eventually_periodic _ _ _ (perm_LH ks hks), H_period_dvd ks hks⟩

/-! ## The superpolynomial corollary (finite form) -/

/-- The odd primes `3 ≤ p ≤ m`. -/
def oddPrimes (m : ℕ) : List ℕ := (List.range (m + 1)).filter (fun p => decide (Nat.Prime p ∧ 3 ≤ p))

lemma prod_primes_dvd (P : ℕ) : ∀ l : List ℕ, l.Nodup → (∀ p ∈ l, p.Prime) → (∀ p ∈ l, p ∣ P) →
    l.prod ∣ P
  | [], _, _, _ => by simp
  | p :: l, hnd, hpr, hdv => by
    have hnd' := List.nodup_cons.mp hnd
    have ih := prod_primes_dvd P l hnd'.2 (fun q hq => hpr q (by simp [hq])) (fun q hq => hdv q (by simp [hq]))
    have hcop : Nat.Coprime p l.prod := by
      rw [Nat.coprime_list_prod_right_iff]
      intro q hq
      exact (Nat.coprime_primes (hpr p (by simp)) (hpr q (by simp [hq]))).mpr
        (fun e => hnd'.1 (e ▸ hq))
    rw [List.prod_cons]
    exact hcop.mul_dvd_of_dvd_of_dvd (hdv p (by simp)) ih

/-- For every `m ≥ 3` there is a connected cocomparability graph on
`n = 1 + Σ_{3 ≤ p ≤ m, p prime} (4p+2)` vertices, with a cocomparability ordering `σ` of all its
vertices, whose LexBFS⁺ sweep sequence from `σ` is eventually periodic, and every eventual period
is divisible by `4 · ∏_{3 ≤ p ≤ m, p prime} p`. (By the prime number theorem this gives
LexCycle ≥ exp((1/2 - o(1)) √(n ln n)); that estimate is not formalised here.) -/
theorem lexcycle_superpoly (m : ℕ) (hm : 3 ≤ m) :
    ∃ (n : ℕ) (E : List (ℕ × ℕ)) (σ : List ℕ),
      (G E n).Connected ∧ Cocomp E σ ∧ σ.Perm (List.range n) ∧
      n = 1 + ((oddPrimes m).map (fun p => 4 * p + 2)).sum ∧
      (∃ j P, 0 < P ∧ (lexPlus E n)^[j + P] σ = (lexPlus E n)^[j] σ) ∧
      ∀ j P, (lexPlus E n)^[j + P] σ = (lexPlus E n)^[j] σ → 4 * (oddPrimes m).prod ∣ P := by
  have hks : ∀ k ∈ oddPrimes m, 3 ≤ k := fun k hk => by
    simp only [oddPrimes, List.mem_filter, decide_eq_true_eq] at hk; exact hk.2.2
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := lexcycle_H (oddPrimes m) hks
  refine ⟨_, _, _, h1, h2, h3, h4, h5, ?_⟩
  intro j P hP
  have hd := h6 j P hP
  have h3m : 3 ∈ oddPrimes m := by
    simp only [oddPrimes, List.mem_filter, List.mem_range, decide_eq_true_eq]
    exact ⟨by omega, Nat.prime_three, le_refl _⟩
  have h4P : 4 ∣ P := Nat.dvd_trans ⟨3, rfl⟩ (hd 3 h3m)
  have hprod : (oddPrimes m).prod ∣ P := by
    apply prod_primes_dvd P _ ((List.nodup_range).filter _)
    · intro p hp
      simp only [oddPrimes, List.mem_filter, decide_eq_true_eq] at hp; exact hp.2.1
    · intro p hp
      exact Nat.dvd_trans (Dvd.intro_left 4 rfl) (hd p hp)
  have hcop : Nat.Coprime 4 (oddPrimes m).prod := by
    rw [Nat.coprime_list_prod_right_iff]
    intro p hp
    simp only [oddPrimes, List.mem_filter, decide_eq_true_eq] at hp
    have h2p : Nat.Coprime 2 p :=
      (Nat.coprime_primes Nat.prime_two hp.2.1).mpr (by omega)
    simpa using Nat.Coprime.pow_left 2 h2p
  exact hcop.mul_dvd_of_dvd_of_dvd h4P hprod

/-! ## No polynomial bound (fully formal) -/

lemma centralBinom_dvd_of_all_dvd (r P : ℕ) (hr : 0 < r) (hP : P ≠ 0)
    (h : ∀ i, 1 ≤ i → i ≤ 2 * r → i ∣ P) : r.centralBinom ∣ P := by
  rw [← Nat.factorization_prime_le_iff_dvd (Nat.centralBinom_pos r).ne' hP]
  intro p hp
  rw [← hp.pow_dvd_iff_le_factorization hP]
  apply h
  · exact Nat.one_le_pow _ _ hp.pos
  · rw [Nat.centralBinom_eq_two_mul_choose]
    exact Nat.pow_factorization_choose_le (by omega)

/-- `ks = 3, 4, …, 2r`. -/
def upTo (r : ℕ) : List ℕ := List.range' 3 (2 * r - 2)

lemma nH_upTo_le (r : ℕ) (hr : 2 ≤ r) : nH (upTo r) ≤ 32 * r ^ 2 := by
  rw [nH, ND_eq]
  have hb : ((upTo r).map (fun k => 4 * k + 2)).sum ≤ ((upTo r).map (fun k => 4 * k + 2)).length • (8 * r + 2) := by
    apply List.sum_le_card_nsmul
    intro x hx
    simp only [upTo, List.mem_map, List.mem_range'_1] at hx
    obtain ⟨k, hk, rfl⟩ := hx
    omega
  simp only [List.length_map, upTo, List.length_range', smul_eq_mul] at hb
  have : (2 * r - 2) * (8 * r + 2) ≤ 2 * r * (8 * r + 2) := Nat.mul_le_mul_right _ (by omega)
  unfold upTo
  generalize ((List.range' 3 (2 * r - 2)).map (fun k => 4 * k + 2)).sum = S at hb ⊢
  nlinarith

/-- For every `r ≥ 2` there is a connected cocomparability graph on `2 ≤ n ≤ 32 r²` vertices, with a
cocomparability ordering `σ`, whose sweep sequence from `σ` is eventually periodic, and every
eventual period `P > 0` is a multiple of the central binomial coefficient `C(2r, r)`, so that
`4^r ≤ 2r · P`. -/
theorem lexcycle_centralBinom (r : ℕ) (hr : 2 ≤ r) :
    ∃ (n : ℕ) (E : List (ℕ × ℕ)) (σ : List ℕ),
      2 ≤ n ∧ n ≤ 32 * r ^ 2 ∧
      (G E n).Connected ∧ Cocomp E σ ∧ σ.Perm (List.range n) ∧
      (∃ j P, 0 < P ∧ (lexPlus E n)^[j + P] σ = (lexPlus E n)^[j] σ) ∧
      ∀ j P, 0 < P → (lexPlus E n)^[j + P] σ = (lexPlus E n)^[j] σ →
        r.centralBinom ∣ P ∧ 4 ^ r ≤ 2 * r * P := by
  have hks : ∀ k ∈ upTo r, 3 ≤ k := fun k hk => by
    simp only [upTo, List.mem_range'_1] at hk; omega
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := lexcycle_H (upTo r) hks
  have h3m : 3 ∈ upTo r := by simp only [upTo, List.mem_range'_1]; omega
  refine ⟨_, _, _, ?_, nH_upTo_le r hr, h1, h2, h3, h5, ?_⟩
  · rw [h4]
    have : 4 * 3 + 2 ≤ ((upTo r).map (fun k => 4 * k + 2)).sum :=
      List.le_sum_of_mem (List.mem_map_of_mem (f := fun k => 4 * k + 2) h3m)
    omega
  · intro j P hP0 hP
    have hd := h6 j P hP
    have hdiv : r.centralBinom ∣ P := by
      apply centralBinom_dvd_of_all_dvd r P (by omega) (by omega)
      intro i hi1 hi2
      by_cases hi3 : 3 ≤ i
      · exact Nat.dvd_trans (Dvd.intro_left 4 rfl) (hd i (by simp only [upTo, List.mem_range'_1]; omega))
      · have h4 : 4 ∣ P := Nat.dvd_trans ⟨3, rfl⟩ (hd 3 h3m)
        exact Nat.dvd_trans (by interval_cases i <;> norm_num) h4
    refine ⟨hdiv, ?_⟩
    have := Nat.four_pow_le_two_mul_self_mul_centralBinom r (by omega)
    have := Nat.le_of_dvd hP0 hdiv
    calc 4 ^ r ≤ 2 * r * r.centralBinom := by assumption
      _ ≤ 2 * r * P := Nat.mul_le_mul_left _ this

lemma exists_pow_lt_four_pow (K : ℕ) : ∃ r, 2 ≤ r ∧ r ^ K < 4 ^ r := by
  have ht := tendsto_pow_const_div_const_pow_of_one_lt K (show (1 : ℝ) < 4 by norm_num)
  have hev := (ht.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))).and
    (Filter.eventually_ge_atTop 2)
  obtain ⟨r, hr, hr2⟩ := hev.exists
  refine ⟨r, hr2, ?_⟩
  have h4 : (0 : ℝ) < 4 ^ r := by positivity
  rw [div_lt_one h4] at hr
  exact_mod_cast hr

/-- LexCycle is not bounded by any polynomial on connected cocomparability graphs: for every `d`
there is a connected cocomparability graph on `n ≥ 2` vertices and a cocomparability ordering `σ`
of it whose sweep sequence is eventually periodic, with every eventual period larger than `n ^ d`. -/
theorem lexcycle_not_polynomial (d : ℕ) :
    ∃ (n : ℕ) (E : List (ℕ × ℕ)) (σ : List ℕ),
      2 ≤ n ∧ (G E n).Connected ∧ Cocomp E σ ∧ σ.Perm (List.range n) ∧
      (∃ j P, 0 < P ∧ (lexPlus E n)^[j + P] σ = (lexPlus E n)^[j] σ) ∧
      ∀ j P, 0 < P → (lexPlus E n)^[j + P] σ = (lexPlus E n)^[j] σ → n ^ d < P := by
  obtain ⟨r, hr, hlt⟩ := exists_pow_lt_four_pow (7 * d + 2)
  obtain ⟨n, E, σ, hn2, hn, h1, h2, h3, h5, h6⟩ := lexcycle_centralBinom r hr
  refine ⟨n, E, σ, hn2, h1, h2, h3, h5, ?_⟩
  intro j P hP0 hP
  have hb := (h6 j P hP0 hP).2
  -- n ≤ 32 r² ≤ r⁷, so n^d ≤ r^(7d); and 2r ≤ r², so 4^r ≤ r² P.
  have h32 : 32 ≤ r ^ 5 := by
    calc 32 = 2 ^ 5 := by norm_num
      _ ≤ r ^ 5 := Nat.pow_le_pow_left hr 5
  have hn7 : n ≤ r ^ 7 := by
    calc n ≤ 32 * r ^ 2 := hn
      _ ≤ r ^ 5 * r ^ 2 := Nat.mul_le_mul_right _ h32
      _ = r ^ 7 := by ring
  have hnd : n ^ d ≤ r ^ (7 * d) := by
    calc n ^ d ≤ (r ^ 7) ^ d := Nat.pow_le_pow_left hn7 d
      _ = r ^ (7 * d) := by ring
  have h2r : 2 * r ≤ r ^ 2 := by nlinarith
  have hP2 : 4 ^ r ≤ r ^ 2 * P := le_trans hb (Nat.mul_le_mul_right _ h2r)
  by_contra hcon
  push_neg at hcon
  have : r ^ (7 * d + 2) ≥ 4 ^ r := by
    calc 4 ^ r ≤ r ^ 2 * P := hP2
      _ ≤ r ^ 2 * r ^ (7 * d) := Nat.mul_le_mul_left _ (le_trans hcon hnd)
      _ = r ^ (7 * d + 2) := by ring
  omega

end CocompLex

#print axioms CocompLex.lexcycle_H
#print axioms CocompLex.lexcycle_superpoly
#print axioms CocompLex.lexcycle_centralBinom
#print axioms CocompLex.lexcycle_not_polynomial
