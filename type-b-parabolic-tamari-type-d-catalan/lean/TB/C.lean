import TB.B

namespace TB

theorem idxOf_mid {a : ℤ} : ∀ {A : List ℤ} (B : List ℤ), a ∉ A → (A ++ a :: B).idxOf a = A.length
  | [], B, _ => by simp
  | x :: A, B, h => by
      simp only [List.mem_cons, not_or] at h
      rw [List.cons_append, List.idxOf_cons_ne _ (Ne.symm h.1), idxOf_mid B h.2]; rfl

theorem lt_succ_self' (z : ℤ) : z < succ z := by unfold succ; split_ifs <;> omega

/-- a nonempty upward-closed list must contain the top value -/
theorem UC_top {M : ℕ} {D : List ℤ} (hD : D ≠ []) (hle : ∀ x ∈ D, x ≤ M) (h : UC M D) :
    (M:ℤ) ∈ D := by
  by_contra hM
  obtain ⟨z, hz, hmax⟩ : ∃ z ∈ D, ∀ x ∈ D, x ≤ z := by
    obtain ⟨a, l, rfl⟩ := List.exists_cons_of_ne_nil hD
    exact ⟨(a :: l).maximum_of_length_pos (by simp), List.maximum_of_length_pos_mem _,
      fun x hx => List.le_maximum_of_length_pos_of_mem hx _⟩
  have hzM : z ≠ M := fun e => hM (e ▸ hz)
  have := hmax _ (h z hz hzM)
  have := lt_succ_self' z
  omega

theorem UC_ins {m : ℕ} (hm : 1 ≤ m) {X Y : List ℤ} (hX : ∀ x ∈ X, x.natAbs ≤ m)
    (hY : ∀ x ∈ Y, x.natAbs ≤ m) : UC (m+1) (X ++ ((m:ℤ)+1) :: Y) ↔ UC m (X ++ Y) := by
  have hXY : ∀ x ∈ X ++ Y, x.natAbs ≤ m := by
    intro x hx; rcases List.mem_append.mp hx with h | h
    · exact hX x h
    · exact hY x h
  constructor
  · intro H z hz hzm
    have hz' : z ∈ X ++ ((m:ℤ)+1) :: Y := by
      rcases List.mem_append.mp hz with h | h <;> simp [h]
    have hzN : z ≠ ((m+1 : ℕ) : ℤ) := by have := hXY z hz; push_cast; omega
    have := H z hz' hzN
    have hne : succ z ≠ (m:ℤ) + 1 := fun e => hzm (succ_eq_N hm (hXY z hz) e)
    simp only [List.mem_append, List.mem_cons] at this
    rcases this with h | h | h
    · exact List.mem_append_left _ h
    · exact absurd h hne
    · exact List.mem_append_right _ h
  · intro H z hz hzN
    have hz' : z ∈ X ++ Y := by
      simp only [List.mem_append, List.mem_cons] at hz
      rcases hz with h | h | h
      · exact List.mem_append_left _ h
      · exact absurd h (by push_cast; omega)
      · exact List.mem_append_right _ h
    by_cases hzm : z = m
    · subst hzm; rw [succ_nat]; simp
    · have := H z hz' hzm
      rcases List.mem_append.mp this with h | h <;> simp [h]

/-- rank of `j` in a finite set of naturals -/
def rank (S : Finset ℕ) (j : ℕ) : ℕ := (S.filter (· ≤ j)).card

theorem card_rank_eq (S : Finset ℕ) (k : ℕ) :
    (S.filter (fun j => rank S j = k)).card = if 1 ≤ k ∧ k ≤ S.card then 1 else 0 := by
  induction S using Finset.induction_on_max with
  | empty => simp; omega
  | insert M S hlt ih =>
    have hM : M ∉ S := fun h => lt_irrefl _ (hlt M h)
    have hr : ∀ j ∈ S, rank (insert M S) j = rank S j := by
      intro j hj
      unfold rank; rw [Finset.filter_insert, if_neg (by have := hlt j hj; omega)]
    have hrM : rank (insert M S) M = S.card + 1 := by
      unfold rank
      rw [Finset.filter_insert, if_pos le_rfl, Finset.card_insert_of_notMem (by simp [hM]),
        Finset.filter_true_of_mem (fun x hx => le_of_lt (hlt x hx))]
    rw [Finset.filter_insert, Finset.card_insert_of_notMem hM]
    rw [hrM]
    have : (S.filter (fun j => rank (insert M S) j = k)) = S.filter (fun j => rank S j = k) :=
      Finset.filter_congr (fun j hj => by rw [hr j hj])
    rw [this]
    split_ifs with h1 h2 h2 <;> simp_all <;> omega

/-! data attached to an element: type, label, cover count -/

open Classical in
noncomputable def UCset (m : ℕ) (r : List ℤ) : Finset ℕ :=
  (Finset.range (r.length + 1)).filter (fun j => UC m (r.drop j))

noncomputable def lab (m t : ℕ) (σ : List ℤ) : ℕ :=
  if (m:ℤ) ∈ σ.drop t then (UCset m (σ.drop t)).card
  else if (-(m:ℤ)) ∈ σ.drop t then (σ.drop t).idxOf (-(m:ℤ)) + 2 else 1

noncomputable def D (m t : ℕ) (σ : List ℤ) : Bool × ℕ × ℕ :=
  (decide ((m:ℤ) ∈ σ.drop t), lab m t σ, cov σ)

theorem drop_split {r : List ℤ} {i j : ℕ} (hij : i ≤ j) :
    (r.take j).drop i ++ r.drop j = r.drop i := by
  by_cases h : i ≤ (r.take j).length
  · conv_rhs => rw [← List.take_append_drop j r]
    rw [List.drop_append_of_le_length h]
  · simp at h
    rw [List.drop_of_length_le (by simp; omega), List.drop_of_length_le (by omega),
      List.drop_of_length_le (by omega)]; rfl

theorem UCset_child {m : ℕ} (hm : 1 ≤ m) {r : List ℤ} (hr : ∀ x ∈ r, x.natAbs ≤ m) {j : ℕ}
    (hj : j ≤ r.length) :
    (UCset (m+1) (r.take j ++ ((m:ℤ)+1) :: r.drop j)).card = rank (UCset m r) j + 1 := by
  have hlen : (r.take j ++ ((m:ℤ)+1) :: r.drop j).length = r.length + 1 := by simp; omega
  have key : UCset (m+1) (r.take j ++ ((m:ℤ)+1) :: r.drop j) =
      insert (r.length + 1) ((UCset m r).filter (· ≤ j)) := by
    ext i
    simp only [UCset, hlen, Finset.mem_filter, Finset.mem_range, Finset.mem_insert]
    constructor
    · rintro ⟨hi, huc⟩
      by_cases hij : i ≤ j
      · right
        have hlt : i ≤ (r.take j).length := by simp; omega
        rw [List.drop_append_of_le_length hlt] at huc
        rw [UC_ins hm (fun x hx => hr x (List.mem_of_mem_take (List.mem_of_mem_drop hx)))
          (fun x hx => hr x (List.mem_of_mem_drop hx)), drop_split hij] at huc
        exact ⟨⟨by omega, huc⟩, hij⟩
      · left
        by_contra hne
        have hD : (r.take j ++ ((m:ℤ)+1) :: r.drop j).drop i ≠ [] := by
          intro h; have := congrArg List.length h; simp at this; omega
        have hmem := UC_top hD (fun x hx => by
          have : x ∈ r.drop j := by
            have hlt : (r.take j ++ [((m:ℤ)+1)]).length ≤ i := by simp; omega
            have e : r.take j ++ ((m:ℤ)+1) :: r.drop j = (r.take j ++ [((m:ℤ)+1)]) ++ r.drop j := by simp
            rw [e, List.drop_append, List.drop_of_length_le hlt, List.nil_append] at hx
            exact List.mem_of_mem_drop hx
          have := hr x (List.mem_of_mem_drop this); push_cast; omega) huc
        have hlt : (r.take j ++ [((m:ℤ)+1)]).length ≤ i := by simp; omega
        have e : r.take j ++ ((m:ℤ)+1) :: r.drop j = (r.take j ++ [((m:ℤ)+1)]) ++ r.drop j := by simp
        rw [e, List.drop_append, List.drop_of_length_le hlt, List.nil_append] at hmem
        have := hr _ (List.mem_of_mem_drop (List.mem_of_mem_drop hmem)); push_cast at this; omega
    · rintro (rfl | ⟨⟨hi, huc⟩, hij⟩)
      · refine ⟨by omega, ?_⟩
        rw [List.drop_of_length_le (by simp; omega)]; intro z hz; simp at hz
      · refine ⟨by omega, ?_⟩
        have hlt : i ≤ (r.take j).length := by simp; omega
        rw [List.drop_append_of_le_length hlt,
          UC_ins hm (fun x hx => hr x (List.mem_of_mem_take (List.mem_of_mem_drop hx)))
          (fun x hx => hr x (List.mem_of_mem_drop hx)), drop_split hij]
        exact huc
  rw [key, Finset.card_insert_of_notMem]
  · rfl
  · simp [UCset]

theorem InH.absr {m t : ℕ} {σ : List ℤ} (h : InH m t σ) : ∀ x ∈ σ.drop t, x.natAbs ≤ m :=
  fun x hx => (h.1.abs (List.mem_of_mem_drop hx)).2
theorem InH.absb {m t : ℕ} {σ : List ℤ} (h : InH m t σ) : ∀ x ∈ σ.take t, x.natAbs ≤ m :=
  fun x hx => (h.1.abs (List.mem_of_mem_take hx)).2
theorem InH.lenb {m t : ℕ} {σ : List ℤ} (h : InH m t σ) : (σ.take t).length = t := by
  simp [h.len, h.tle]

theorem D_plus {m t : ℕ} (hm : 1 ≤ m) {σ : List ℤ} (hσ : InH m t σ) {j : ℕ}
    (hj : j ≤ (σ.drop t).length) :
    D (m+1) t (child (σ.take t) (σ.drop t) j ((m:ℤ)+1)) =
      (true, rank (UCset m (σ.drop t)) j + 1, cov σ + ((σ.drop t).drop j).count (m:ℤ)) := by
  have hb := hσ.lenb
  have hmem : (((m+1 : ℕ) : ℤ)) ∈ (σ.drop t).take j ++ ((m:ℤ)+1) :: (σ.drop t).drop j := by
    push_cast; simp
  unfold D lab child
  rw [drop_app hb]
  simp only [hmem, decide_true, if_true]
  rw [UCset_child hm hσ.absr hj]
  congr 2
  have e : σ.take t ++ ((σ.drop t).take j ++ ((m:ℤ)+1) :: (σ.drop t).drop j) =
      (σ.take t ++ (σ.drop t).take j) ++ ((m:ℤ)+1) :: (σ.drop t).drop j := by simp
  rw [e, cov_plus hm]
  · congr 2; simp
  · intro x hx; rcases List.mem_append.mp hx with h | h
    · exact hσ.absb x h
    · exact hσ.absr x (List.mem_of_mem_take h)
  · intro x hx; exact hσ.absr x (List.mem_of_mem_drop hx)

theorem D_minus {m t : ℕ} (hm : 1 ≤ m) {σ : List ℤ} (hσ : InH m t σ) {j : ℕ}
    (hj : j ≤ (σ.drop t).length) :
    D (m+1) t (child (σ.take t) (σ.drop t) j (-((m:ℤ)+1))) =
      (false, j + 2, cov σ + (σ.take t ++ (σ.drop t).take j).count (-(m:ℤ)) +
        (σ.take t ++ (σ.drop t).take j).count (m:ℤ) + ((σ.drop t).drop j).count (m:ℤ)) := by
  have hb := hσ.lenb
  have hr := hσ.absr
  have hnot : (((m+1 : ℕ) : ℤ)) ∉ (σ.drop t).take j ++ (-((m:ℤ)+1)) :: (σ.drop t).drop j := by
    intro h
    simp only [List.mem_append, List.mem_cons] at h
    rcases h with h | h | h
    · have := hr _ (List.mem_of_mem_take h); push_cast at this; omega
    · push_cast at h; omega
    · have := hr _ (List.mem_of_mem_drop h); push_cast at this; omega
  have hin : (-(((m+1 : ℕ) : ℤ))) ∈ (σ.drop t).take j ++ (-((m:ℤ)+1)) :: (σ.drop t).drop j := by
    push_cast; simp
  have hnt : (-((m:ℤ)+1)) ∉ (σ.drop t).take j := by
    intro h; have := hr _ (List.mem_of_mem_take h); omega
  unfold D lab child
  rw [drop_app hb]
  simp only [hnot, decide_false, if_false, hin, if_true]
  rw [show (-(((m+1 : ℕ) : ℤ))) = -((m:ℤ)+1) by push_cast; rfl, idxOf_mid _ hnt]
  simp only [List.length_take, Prod.mk.injEq, true_and]
  refine ⟨by omega, ?_⟩
  have e : σ.take t ++ ((σ.drop t).take j ++ (-((m:ℤ)+1)) :: (σ.drop t).drop j) =
      (σ.take t ++ (σ.drop t).take j) ++ (-((m:ℤ)+1)) :: (σ.drop t).drop j := by simp
  rw [e, cov_minus hm]
  · congr 3; simp
  · intro x hx; rcases List.mem_append.mp hx with h | h
    · exact hσ.absb x h
    · exact hσ.absr x (List.mem_of_mem_take h)
  · intro x hx; exact hσ.absr x (List.mem_of_mem_drop hx)

/-! the sites of a parent -/

open Classical in
theorem plus_sites {m t : ℕ} (hm : 1 ≤ m) {σ : List ℤ} (hσ : InH m t σ) :
    (Finset.range ((σ.drop t).length + 1)).filter
      (fun j => InH (m+1) t (child (σ.take t) (σ.drop t) j ((m:ℤ)+1))) = UCset m (σ.drop t) := by
  ext j
  simp only [UCset, Finset.mem_filter, Finset.mem_range]
  unfold child
  rw [InH_plus hm hσ.lenb, List.take_append_drop, List.take_append_drop]
  simp [hσ]

open Classical in
theorem minus_sites {m t : ℕ} (hm : 1 ≤ m) {σ : List ℤ} (hσ : InH m t σ) :
    (Finset.range ((σ.drop t).length + 1)).filter
      (fun j => InH (m+1) t (child (σ.take t) (σ.drop t) j (-((m:ℤ)+1)))) =
    (Finset.range ((σ.drop t).length + 1)).filter
      (fun j => MinusOK m (σ.take t) ((σ.drop t).take j) ((σ.drop t).drop j)) := by
  ext j
  simp only [Finset.mem_filter, Finset.mem_range]
  unfold child
  rw [InH_minus hm hσ.lenb, List.take_append_drop, List.take_append_drop]
  simp [hσ]

theorem InH.nd {m t : ℕ} {σ : List ℤ} (h : InH m t σ) :
    ((σ.take t ++ σ.drop t).map Int.natAbs).Nodup := by
  rw [List.take_append_drop]; exact h.1.nodup

theorem InH.nz {m t : ℕ} {σ : List ℤ} (h : InH m t σ) {x : ℤ} (hx : x ∈ σ) : x ≠ 0 := by
  have := h.1.abs hx; omega

/-- nonempty upward-closed suffix contains `m` exactly once -/
theorem count_suffix {m t : ℕ} {σ : List ℤ} (hσ : InH m t σ) {j : ℕ}
    (hj : j < (σ.drop t).length) (huc : UC m ((σ.drop t).drop j)) :
    ((σ.drop t).drop j).count (m:ℤ) = 1 := by
  have hne : (σ.drop t).drop j ≠ [] := by
    intro h; have := congrArg List.length h; simp only [List.length_drop, List.length_nil] at this hj; omega
  have hmem := UC_top hne (fun x hx => by
    have := hσ.absr x (List.mem_of_mem_drop hx); omega) huc
  have hnd : (((σ.drop t).drop j)).Nodup := by
    have := hσ.1.nodup
    have h2 : (((σ.drop t).drop j).map Int.natAbs).Nodup :=
      (((List.drop_sublist _ _).trans (List.drop_sublist _ _)).map _).nodup this
    exact List.Nodup.of_map _ h2
  exact List.count_eq_one_of_mem hnd hmem

/-! the child table -/

/-- number of children with data `d'` of a parent with data `d` -/
def R (t : ℕ) : Bool × ℕ × ℕ → Bool × ℕ × ℕ → ℕ
  | (true, l, c), (y', l', c') =>
      (if y' = true ∧ l' = l + 1 ∧ c' = c then 1 else 0) +
      (if y' = true ∧ 2 ≤ l' ∧ l' ≤ l ∧ c' = c + 1 then 1 else 0) +
      (if t = 0 ∧ y' = false ∧ l' = 2 ∧ c' = c + 1 then 1 else 0)
  | (false, l, c), (y', l', c') =>
      (if y' = true ∧ l' = 2 ∧ c' = c then 1 else 0) +
      (if y' = false ∧ 2 ≤ l' ∧ l' ≤ l ∧ c' = c then 1 else 0) +
      (if y' = false ∧ l' = l + 1 ∧ c' = c + 1 then 1 else 0)

theorem card_filter_pair {s : Finset ℕ} {a b : ℤ} (hab : a ≠ b) (P : ℕ × ℤ → Prop) [DecidablePred P] :
    ((s ×ˢ ({a, b} : Finset ℤ)).filter P).card =
      (s.filter (fun j => P (j, a))).card + (s.filter (fun j => P (j, b))).card := by
  rw [Finset.card_filter, Finset.sum_product, Finset.card_filter, Finset.card_filter,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro j _
  rw [Finset.sum_pair hab]

theorem card_filter_ite {s : Finset ℕ} {j0 : ℕ} (hj0 : j0 ∈ s) (P : ℕ → Prop) [DecidablePred P] :
    (s.filter P).card = (if P j0 then 1 else 0) + ((s.filter (· ≠ j0)).filter P).card := by
  have : s = insert j0 (s.filter (· ≠ j0)) := by
    ext x; simp only [Finset.mem_insert, Finset.mem_filter]; constructor
    · intro hx; by_cases h : x = j0
      · exact Or.inl h
      · exact Or.inr ⟨hx, h⟩
    · rintro (rfl | ⟨hx, _⟩)
      · exact hj0
      · exact hx
  conv_lhs => rw [this]
  rw [Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp)]; ring
  · simp

theorem mem_UCset_len (m : ℕ) (r : List ℤ) : r.length ∈ UCset m r := by
  classical
  simp only [UCset, Finset.mem_filter, Finset.mem_range]
  refine ⟨by omega, ?_⟩
  rw [List.drop_length]; intro z hz; simp at hz

theorem rank_max {S : Finset ℕ} {M : ℕ} (h : ∀ x ∈ S, x ≤ M) : rank S M = S.card := by
  unfold rank; rw [Finset.filter_true_of_mem h]

theorem UCset_le (m : ℕ) (r : List ℤ) : ∀ x ∈ UCset m r, x ≤ r.length := by
  classical
  intro x hx; simp only [UCset, Finset.mem_filter, Finset.mem_range] at hx; omega

theorem card_rank_ne {S : Finset ℕ} {M : ℕ} (hM : M ∈ S) (h : ∀ x ∈ S, x ≤ M) (k : ℕ) :
    ((S.filter (· ≠ M)).filter (fun j => rank S j = k)).card =
      if 1 ≤ k ∧ k + 1 ≤ S.card then 1 else 0 := by
  have h1 := card_filter_ite hM (fun j => rank S j = k)
  rw [card_rank_eq, rank_max h] at h1
  split_ifs at h1 ⊢ <;> omega

theorem plus_card_Y {m t : ℕ} {σ : List ℤ} (hσ : InH m t σ) (y' : Bool) (l' c' : ℕ) :
    ((UCset m (σ.drop t)).filter (fun j => (true, rank (UCset m (σ.drop t)) j + 1,
        cov σ + ((σ.drop t).drop j).count (m:ℤ)) = (y', l', c'))).card =
      (if y' = true ∧ l' = (UCset m (σ.drop t)).card + 1 ∧ c' = cov σ then 1 else 0) +
      (if y' = true ∧ 2 ≤ l' ∧ l' ≤ (UCset m (σ.drop t)).card ∧ c' = cov σ + 1 then 1 else 0) := by
  classical
  rw [card_filter_ite (mem_UCset_len m (σ.drop t))]
  have hmax := UCset_le m (σ.drop t)
  rw [rank_max hmax, List.drop_length]
  simp only [List.count_nil, add_zero, Prod.mk.injEq]
  congr 1
  · by_cases h : y' = true ∧ l' = (UCset m (σ.drop t)).card + 1 ∧ c' = cov σ
    · rw [if_pos ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩, if_pos h]
    · rw [if_neg (fun h' => h ⟨h'.1.symm, h'.2.1.symm, h'.2.2.symm⟩), if_neg h]
  · have hcnt : ∀ j ∈ (UCset m (σ.drop t)).filter (· ≠ (σ.drop t).length),
        ((σ.drop t).drop j).count (m:ℤ) = 1 := by
      intro j hj
      simp only [Finset.mem_filter] at hj
      have hjl : j < (σ.drop t).length := lt_of_le_of_ne (hmax j hj.1) hj.2
      have huc : UC m ((σ.drop t).drop j) := by
        simp only [UCset, Finset.mem_filter] at hj; exact hj.1.2
      exact count_suffix hσ hjl huc
    cases y' with
    | false =>
      rw [Finset.filter_false_of_mem (fun j _ => by simp)]
      simp
    | true =>
      by_cases hc : c' = cov σ + 1 ∧ 1 ≤ l'
      · have : ((UCset m (σ.drop t)).filter (· ≠ (σ.drop t).length)).filter
            (fun j => true = true ∧ rank (UCset m (σ.drop t)) j + 1 = l' ∧
              cov σ + ((σ.drop t).drop j).count (m:ℤ) = c') =
            ((UCset m (σ.drop t)).filter (· ≠ (σ.drop t).length)).filter
              (fun j => rank (UCset m (σ.drop t)) j = l' - 1) := by
          apply Finset.filter_congr
          intro j hj
          rw [hcnt j hj]; simp only [true_and]; obtain ⟨h1, h2⟩ := hc
          constructor
          · rintro ⟨h3, h4⟩; omega
          · intro h3; exact ⟨by omega, by omega⟩
        rw [this, card_rank_ne (mem_UCset_len m (σ.drop t)) hmax]
        split_ifs <;> simp_all <;> omega
      · have : ((UCset m (σ.drop t)).filter (· ≠ (σ.drop t).length)).filter
            (fun j => true = true ∧ rank (UCset m (σ.drop t)) j + 1 = l' ∧
              cov σ + ((σ.drop t).drop j).count (m:ℤ) = c') = ∅ := by
          apply Finset.filter_false_of_mem
          intro j hj
          rw [hcnt j hj]; simp only [true_and, not_and]; intro h3 h4; apply hc; omega
        rw [this, Finset.card_empty]
        split_ifs <;> simp_all <;> omega

theorem UCset_X {m t : ℕ} {σ : List ℤ} (hσ : InH m t σ) (hX : (m:ℤ) ∉ σ.drop t) :
    UCset m (σ.drop t) = {(σ.drop t).length} := by
  classical
  ext j
  simp only [UCset, Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
  constructor
  · rintro ⟨hj, huc⟩
    by_contra hne
    have hne' : (σ.drop t).drop j ≠ [] := by
      intro h; have := congrArg List.length h; simp only [List.length_drop, List.length_nil] at this hj
      simp only [List.length_drop] at hne; omega
    have := UC_top hne' (fun x hx => by have := hσ.absr x (List.mem_of_mem_drop hx); omega) huc
    exact hX (List.mem_of_mem_drop this)
  · rintro rfl; exact ⟨by omega, by rw [List.drop_length]; intro z hz; simp at hz⟩

theorem InH.bpos {m t : ℕ} {σ : List ℤ} (h : InH m t σ) : ∀ x ∈ σ.take t, 0 < x := h.2.1.2.2

theorem InH.disj {m t : ℕ} {σ : List ℤ} (h : InH m t σ) {a c : ℤ} (ha : a ∈ σ.take t)
    (hc : c ∈ σ.drop t) : a.natAbs ≠ c.natAbs := nodupAbs_disj h.nd ha hc

theorem InH.rnd {m t : ℕ} {σ : List ℤ} (h : InH m t σ) : ((σ.drop t).map Int.natAbs).Nodup :=
  ((List.drop_sublist _ _).map _).nodup h.1.nodup

theorem minus_Y_pos {m t : ℕ} {σ : List ℤ} (hσ : InH m t σ) (ht : 1 ≤ t) (hY : (m:ℤ) ∈ σ.drop t)
    (j : ℕ) : ¬ MinusOK m (σ.take t) ((σ.drop t).take j) ((σ.drop t).drop j) := by
  rintro ⟨-, -, -, h4⟩
  rcases h4 with h4 | ⟨h5, h6⟩
  · have := hσ.lenb; rw [h4] at this; simp at this; omega
  · rw [← List.take_append_drop j (σ.drop t)] at hY
    rcases List.mem_append.mp hY with h | h
    · exact h5 h
    · exact h6 h

theorem minus_Y_zero {m : ℕ} {σ : List ℤ} (hY : (m:ℤ) ∈ σ.drop 0) (j : ℕ) :
    MinusOK m (σ.take 0) ((σ.drop 0).take j) ((σ.drop 0).drop j) ↔ j = 0 := by
  constructor
  · rintro ⟨h1, h2, -, -⟩
    by_contra hj
    rw [← List.take_append_drop j (σ.drop 0)] at hY
    rcases List.mem_append.mp hY with h | h
    · exact h2 h
    · have := h1 (Or.inl h)
      rw [List.take_eq_nil_iff] at this
      rcases this with h' | h'
      · exact hj h'
      · rw [h'] at h; simp at h
  · rintro rfl
    refine ⟨fun _ => by simp, by simp, by simp, Or.inl (by simp)⟩

theorem minus_X_b {m t : ℕ} {σ : List ℤ} (hσ : InH m t σ) (hb : (m:ℤ) ∈ σ.take t) (j : ℕ) :
    MinusOK m (σ.take t) ((σ.drop t).take j) ((σ.drop t).drop j) ↔ (σ.drop t).take j = [] := by
  have hmr : (m:ℤ) ∉ σ.drop t := fun h => hσ.disj hb h rfl
  constructor
  · rintro ⟨h1, -, -, -⟩; exact h1 (Or.inr hb)
  · intro h
    refine ⟨fun _ => h, by rw [h]; simp, by rw [h]; simp, Or.inr ⟨?_, ?_⟩⟩
    · rw [h]; simp
    · exact fun h' => hmr (List.mem_of_mem_drop h')

theorem last_cond {x : ℤ} {A B : List ℤ} (hA : x ∉ A) (hB : x ∉ B) {j : ℕ}
    (hj : j ≤ (A ++ x :: B).length) :
    (x ∈ (A ++ x :: B).take j → ∃ u, (A ++ x :: B).take j = u ++ [x]) ↔ j ≤ A.length + 1 := by
  constructor
  · intro h
    by_contra hj'
    have e : (A ++ x :: B).take j = A ++ x :: B.take (j - A.length - 1) := by
      rw [List.take_append, List.take_of_length_le (by omega)]
      congr 1
      obtain ⟨k, hk⟩ : ∃ k, j - A.length = k + 1 := ⟨j - A.length - 1, by omega⟩
      rw [hk, List.take_succ_cons]; congr 2
    have hne : B.take (j - A.length - 1) ≠ [] := by
      intro h'; rw [List.take_eq_nil_iff] at h'
      rcases h' with h' | h'
      · omega
      · subst h'; simp at hj; omega
    obtain ⟨u, hu⟩ := h (by rw [e]; simp)
    rw [e] at hu
    have := congrArg List.reverse hu
    simp only [List.reverse_append, List.reverse_cons, List.reverse_singleton, List.singleton_append,
      List.append_assoc] at this
    obtain ⟨c, cs, hc⟩ := List.exists_cons_of_ne_nil (by simpa using hne : (B.take (j - A.length - 1)).reverse ≠ [])
    rw [hc] at this
    simp at this
    have hcB : c ∈ B := by
      have : c ∈ (B.take (j - A.length - 1)).reverse := by rw [hc]; simp
      exact List.mem_of_mem_take (List.mem_reverse.mp this)
    exact hB (this.1 ▸ hcB)
  · intro hj' hx
    rcases Nat.lt_or_ge j (A.length + 1) with h | h
    · exfalso
      rw [List.take_append_of_le_length (by omega)] at hx
      exact hA (List.mem_of_mem_take hx)
    · have : j = A.length + 1 := by omega
      subst this
      exact ⟨A, by rw [List.take_append]; simp⟩

theorem card_run (a c : ℕ) (y' : Bool) (l' c' : ℕ) :
    ((Finset.range a).filter (fun j => ((false, j + 2, c) : Bool × ℕ × ℕ) = (y', l', c'))).card =
      if y' = false ∧ 2 ≤ l' ∧ l' ≤ a + 1 ∧ c' = c then 1 else 0 := by
  split_ifs with h
  · rw [Finset.card_eq_one]; refine ⟨l' - 2, ?_⟩
    ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨-, -, h2, -⟩; omega
    · rintro rfl; exact ⟨by omega, h.1.symm, by omega, h.2.2.2.symm⟩
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro j hj; simp only [Finset.mem_range, Prod.mk.injEq] at hj ⊢
    rintro ⟨h1, h2, h3⟩; exact h ⟨h1.symm, by omega, by omega, h3.symm⟩

theorem card_run_last (p c : ℕ) (y' : Bool) (l' c' : ℕ) :
    ((Finset.range (p + 2)).filter (fun j =>
        ((false, j + 2, c + if p < j then 1 else 0) : Bool × ℕ × ℕ) = (y', l', c'))).card =
      (if y' = false ∧ 2 ≤ l' ∧ l' ≤ p + 2 ∧ c' = c then 1 else 0) +
      (if y' = false ∧ l' = p + 3 ∧ c' = c + 1 then 1 else 0) := by
  rw [Finset.range_add_one, Finset.filter_insert]
  have e : (Finset.range (p + 1)).filter (fun j =>
        ((false, j + 2, c + if p < j then 1 else 0) : Bool × ℕ × ℕ) = (y', l', c')) =
      (Finset.range (p + 1)).filter (fun j => ((false, j + 2, c) : Bool × ℕ × ℕ) = (y', l', c')) := by
    apply Finset.filter_congr; intro j hj; simp only [Finset.mem_range] at hj
    rw [if_neg (by omega), add_zero]
  rw [e]
  have hn : p + 1 ∉ (Finset.range (p + 1)).filter
      (fun j => ((false, j + 2, c) : Bool × ℕ × ℕ) = (y', l', c')) := by simp
  rw [if_pos (show p < p + 1 by omega)]
  by_cases h1 : ((false, p + 1 + 2, c + 1) : Bool × ℕ × ℕ) = (y', l', c')
  · rw [if_pos h1, Finset.card_insert_of_notMem hn, card_run]
    simp only [Prod.mk.injEq] at h1
    rw [if_neg (by omega), if_pos ⟨h1.1.symm, by omega⟩]
  · rw [if_neg h1, card_run]
    simp only [Prod.mk.injEq] at h1
    have h2 : ¬ (y' = false ∧ l' = p + 3 ∧ c' = c + 1) := fun h => h1 ⟨h.1.symm, by omega, by omega⟩
    rw [if_neg h2, add_zero]

def Pv : Bool × ℕ × ℕ → Bool × ℕ × ℕ → ℕ
  | (true, l, c), (y', l', c') =>
      (if y' = true ∧ l' = l + 1 ∧ c' = c then 1 else 0) +
      (if y' = true ∧ 2 ≤ l' ∧ l' ≤ l ∧ c' = c + 1 then 1 else 0)
  | (false, _, c), (y', l', c') =>
      (if y' = true ∧ l' = 2 ∧ c' = c then 1 else 0) +
      (if y' = true ∧ 2 ≤ l' ∧ l' ≤ 1 ∧ c' = c + 1 then 1 else 0)

def Mv (t : ℕ) : Bool × ℕ × ℕ → Bool × ℕ × ℕ → ℕ
  | (true, _, c), (y', l', c') => if t = 0 ∧ y' = false ∧ l' = 2 ∧ c' = c + 1 then 1 else 0
  | (false, l, c), (y', l', c') =>
      (if y' = false ∧ 2 ≤ l' ∧ l' ≤ l ∧ c' = c then 1 else 0) +
      (if y' = false ∧ l' = l + 1 ∧ c' = c + 1 then 1 else 0)

theorem R_split (t : ℕ) (d e : Bool × ℕ × ℕ) : R t d e = Pv d e + Mv t d e := by
  obtain ⟨y, l, c⟩ := d; obtain ⟨y', l', c'⟩ := e
  cases y <;> simp only [R, Pv, Mv]
  · have : ¬ (y' = true ∧ 2 ≤ l' ∧ l' ≤ 1 ∧ c' = c + 1) := by omega
    rw [if_neg this]; ring

theorem card_zero_only {s : Finset ℕ} (h0 : 0 ∈ s) (P : ℕ → Prop) [DecidablePred P]
    (hP : ∀ j ∈ s, P j ↔ j = 0) (f : ℕ → Bool × ℕ × ℕ) (e : Bool × ℕ × ℕ) :
    (s.filter (fun j => P j ∧ f j = e)).card = if f 0 = e then 1 else 0 := by
  split_ifs with h
  · rw [Finset.card_eq_one]; refine ⟨0, ?_⟩
    ext j; simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨hj, hp, -⟩; exact (hP j hj).mp hp
    · rintro rfl; exact ⟨h0, (hP 0 h0).mpr rfl, h⟩
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro j hj ⟨hp, hf⟩; rw [(hP j hj).mp hp] at hf; exact h hf

theorem InH.rnodup {m t : ℕ} {σ : List ℤ} (h : InH m t σ) : (σ.drop t).Nodup :=
  List.Nodup.of_map _ h.rnd

theorem InH.bnodup {m t : ℕ} {σ : List ℤ} (h : InH m t σ) : (σ.take t).Nodup :=
  List.Nodup.of_map _ (((List.take_sublist _ _).map _).nodup h.1.nodup)

open Classical in
theorem minus_part {m t : ℕ} (hm : 1 ≤ m) {σ : List ℤ} (hσ : InH m t σ) (e : Bool × ℕ × ℕ) :
    ((Finset.range ((σ.drop t).length + 1)).filter (fun j =>
      MinusOK m (σ.take t) ((σ.drop t).take j) ((σ.drop t).drop j) ∧
      ((false, j + 2, cov σ + (σ.take t ++ (σ.drop t).take j).count (-(m:ℤ)) +
        (σ.take t ++ (σ.drop t).take j).count (m:ℤ) + ((σ.drop t).drop j).count (m:ℤ)) :
          Bool × ℕ × ℕ) = e)).card = Mv t (D m t σ) e := by
  obtain ⟨y', l', c'⟩ := e
  have hbneg : (-(m:ℤ)) ∉ σ.take t := fun h => by have := hσ.bpos _ h; omega
  by_cases hY : (m:ℤ) ∈ σ.drop t
  · have hD : D m t σ = (true, lab m t σ, cov σ) := by simp [D, hY]
    rw [hD]; simp only [Mv]
    rcases Nat.eq_zero_or_pos t with ht | ht
    · subst ht
      rw [card_zero_only (by simp) _ (fun j _ => minus_Y_zero hY j)]
      have h1 : ((σ.drop 0).drop 0).count (m:ℤ) = 1 := List.count_eq_one_of_mem hσ.rnodup hY
      simp only [List.take_zero, List.append_nil, List.count_nil, add_zero, List.drop_zero] at h1 ⊢
      rw [h1]
      by_cases h : (y' = false ∧ l' = 2 ∧ c' = cov σ + 1)
      · rw [if_pos (by simp only [Prod.mk.injEq]; exact ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩),
          if_pos (by first | exact ⟨rfl, h⟩ | exact ⟨trivial, h⟩)]
      · rw [if_neg (by simp only [Prod.mk.injEq]; exact fun h' => h ⟨h'.1.symm, h'.2.1.symm, h'.2.2.symm⟩),
          if_neg (fun h' => h h'.2)]
    · rw [if_neg (by omega), Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      rintro j - ⟨hj, -⟩; exact minus_Y_pos hσ ht hY j hj
  · by_cases hb : (m:ℤ) ∈ σ.take t
    · have hnr : (-(m:ℤ)) ∉ σ.drop t := fun h => hσ.disj hb h (by simp)
      have hD : D m t σ = (false, 1, cov σ) := by simp [D, lab, hY, hnr]
      rw [hD]; simp only [Mv]
      rw [card_zero_only (by simp) _ (fun j hj => by
        rw [minus_X_b hσ hb j, List.take_eq_nil_iff]; simp only [Finset.mem_range] at hj
        constructor
        · rintro (h | h); exact h; rw [h] at hj; simp at hj; omega
        · intro h; exact Or.inl h)]
      have h1 : (σ.take t).count (m:ℤ) = 1 := List.count_eq_one_of_mem hσ.bnodup hb
      have h2 : (σ.take t).count (-(m:ℤ)) = 0 := List.count_eq_zero.mpr hbneg
      have h3 : (σ.drop t).count (m:ℤ) = 0 := List.count_eq_zero.mpr hY
      simp only [List.take_zero, List.append_nil, List.drop_zero, h1, h2, h3, add_zero]
      have : ¬ (y' = false ∧ 2 ≤ l' ∧ l' ≤ 1 ∧ c' = cov σ) := by omega
      rw [if_neg this, zero_add]
      by_cases h : (y' = false ∧ l' = 1 + 1 ∧ c' = cov σ + 1)
      · rw [if_pos (by simp only [Prod.mk.injEq]; exact ⟨h.1.symm, by omega, h.2.2.symm⟩), if_pos h]
      · rw [if_neg (by simp only [Prod.mk.injEq]; exact fun h' => h ⟨h'.1.symm, by omega, h'.2.2.symm⟩),
          if_neg h]
    · -- `-m` lies outside the block
      have hnr : (-(m:ℤ)) ∈ σ.drop t := by
        obtain ⟨x, hx, hxa⟩ := hσ.1.exists (le_refl 1 |>.trans hm) (le_refl m)
        rw [← List.take_append_drop t σ] at hx
        rcases List.mem_append.mp hx with h | h
        · have := hσ.bpos _ h; exfalso; apply hb; rw [show x = m by omega] at h; exact h
        · rcases Int.natAbs_eq x with h' | h'
          · exfalso; apply hY; rw [hxa] at h'; rw [h'] at h; exact h
          · rw [hxa] at h'; rw [h'] at h; exact h
      obtain ⟨A, B, hAB⟩ := List.append_of_mem hnr
      have hnd := hσ.rnodup
      rw [hAB] at hnd
      have hA : (-(m:ℤ)) ∉ A := fun h => (List.nodup_append.mp hnd).2.2 _ h _ (by simp) rfl
      have hB : (-(m:ℤ)) ∉ B := (List.nodup_cons.mp (List.nodup_append.mp hnd).2.1).1
      have hlab : lab m t σ = A.length + 2 := by
        unfold lab; rw [if_neg hY, if_pos hnr, hAB, idxOf_mid B hA]
      have hD : D m t σ = (false, A.length + 2, cov σ) := by simp [D, hY, hlab]
      rw [hD]; simp only [Mv]
      rw [← card_run_last A.length (cov σ) y' l' c']
      congr 1
      ext j
      simp only [Finset.mem_filter, Finset.mem_range]
      have hlen : (σ.drop t).length = A.length + 1 + B.length := by rw [hAB]; simp; omega
      have hmA : ∀ j, (m:ℤ) ∉ (σ.drop t).take j := fun j h => hY (List.mem_of_mem_take h)
      have hmD : ∀ j, (m:ℤ) ∉ (σ.drop t).drop j := fun j h => hY (List.mem_of_mem_drop h)
      have hok : ∀ j, j ≤ (σ.drop t).length →
          (MinusOK m (σ.take t) ((σ.drop t).take j) ((σ.drop t).drop j) ↔ j ≤ A.length + 1) := by
        intro j hj
        unfold MinusOK
        rw [← last_cond hA hB (j := j) (by rw [← hAB]; exact hj), ← hAB]
        constructor
        · rintro ⟨-, -, h, -⟩; exact h
        · intro h
          exact ⟨fun h' => by rcases h' with h' | h'; exact (hmD j h').elim; exact (hb h').elim,
            hmA j, h, Or.inr ⟨hmA j, hmD j⟩⟩
      have hval : ∀ j, j ≤ A.length + 1 →
          cov σ + (σ.take t ++ (σ.drop t).take j).count (-(m:ℤ)) +
            (σ.take t ++ (σ.drop t).take j).count (m:ℤ) + ((σ.drop t).drop j).count (m:ℤ) =
          cov σ + if A.length < j then 1 else 0 := by
        intro j hj
        have hz : (σ.take t ++ (σ.drop t).take j).count (m:ℤ) = 0 := List.count_eq_zero.mpr
          (fun h => by rcases List.mem_append.mp h with h | h; exact hb h; exact hmA j h)
        have hz2 : ((σ.drop t).drop j).count (m:ℤ) = 0 := List.count_eq_zero.mpr (hmD j)
        rw [hz, hz2, add_zero, add_zero, List.count_append, List.count_eq_zero.mpr hbneg, hAB, List.take_append]
        rcases Nat.lt_or_ge A.length j with h | h
        · rw [if_pos h, List.take_of_length_le (by omega),
            show j - A.length = 0 + 1 by omega, List.take_succ_cons, List.take_zero,
            List.count_append, List.count_eq_zero.mpr hA]
          simp
        · rw [if_neg (by omega), show j - A.length = 0 by omega, List.take_zero, List.append_nil,
            List.count_eq_zero.mpr (fun h' => hA (List.mem_of_mem_take h'))]
      constructor
      · rintro ⟨hj, hmo, hv⟩
        have hj' := (hok j (by omega)).mp hmo
        refine ⟨by omega, ?_⟩
        rw [← hv, hval j hj']
      · rintro ⟨hj, hv⟩
        refine ⟨by omega, (hok j (by omega)).mpr (by omega), ?_⟩
        rw [hval j (by omega), hv]

open Classical in
theorem plus_part {m t : ℕ} (hm : 1 ≤ m) {σ : List ℤ} (hσ : InH m t σ) (e : Bool × ℕ × ℕ) :
    ((Finset.range ((σ.drop t).length + 1)).filter (fun j =>
      InH (m+1) t (child (σ.take t) (σ.drop t) j ((m:ℤ)+1)) ∧
      D (m+1) t (child (σ.take t) (σ.drop t) j ((m:ℤ)+1)) = e)).card = Pv (D m t σ) e := by
  obtain ⟨y', l', c'⟩ := e
  rw [← Finset.filter_filter, plus_sites hm hσ]
  rw [Finset.filter_congr (q := fun j => ((true, rank (UCset m (σ.drop t)) j + 1,
        cov σ + ((σ.drop t).drop j).count (m:ℤ)) : Bool × ℕ × ℕ) = (y', l', c'))
      (fun j hj => by rw [D_plus hm hσ (UCset_le m _ j hj)])]
  rw [plus_card_Y hσ]
  by_cases hY : (m:ℤ) ∈ σ.drop t
  · have hD : D m t σ = (true, (UCset m (σ.drop t)).card, cov σ) := by simp [D, lab, hY]
    rw [hD]; rfl
  · have hD : D m t σ = (false, lab m t σ, cov σ) := by simp [D, hY]
    rw [hD, UCset_X hσ hY, Finset.card_singleton]; rfl

open Classical in
theorem child_count {m t : ℕ} (hm : 1 ≤ m) {σ : List ℤ} (hσ : InH m t σ) (e : Bool × ℕ × ℕ) :
    (((Finset.range (m - t + 1)) ×ˢ sgns m).filter (fun p =>
      InH (m+1) t (child (σ.take t) (σ.drop t) p.1 p.2) ∧
      D (m+1) t (child (σ.take t) (σ.drop t) p.1 p.2) = e)).card = R t (D m t σ) e := by
  have hl : m - t = (σ.drop t).length := by rw [List.length_drop, hσ.len]
  rw [R_split, sgns, card_filter_pair (by omega), hl, plus_part hm hσ, ← minus_part hm hσ]
  congr 1
  rw [← Finset.filter_filter, minus_sites hm hσ, Finset.filter_filter]
  apply congrArg Finset.card
  apply Finset.filter_congr
  intro j hj
  simp only [Finset.mem_range] at hj
  rw [D_minus hm hσ (by omega)]

end TB
