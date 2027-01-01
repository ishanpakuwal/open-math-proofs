import TB.Ar2

namespace TB

open Classical in
noncomputable def cnt (n t : ℕ) (e : Bool × ℕ × ℕ) : ℕ := ((H n t).filter (fun π => D n t π = e)).card

theorem root_D {m t : ℕ} (hm : 1 ≤ m) {σ : List ℤ} (hσ : InH m t σ) :
    D (m+1) (t+1) (σ.take t ++ ((m:ℤ)+1) :: σ.drop t) = rootv (D m t σ) := by
  have hb := hσ.lenb
  have hd : (σ.take t ++ ((m:ℤ)+1) :: σ.drop t).drop (t+1) = σ.drop t := by
    rw [List.drop_append, hb, List.drop_of_length_le (by omega)]; simp
  have hn1 : (((m+1 : ℕ) : ℤ)) ∉ σ.drop t := by
    intro h; have := hσ.absr _ h; push_cast at this; omega
  have hn2 : (-(((m+1 : ℕ) : ℤ))) ∉ σ.drop t := by
    intro h; have := hσ.absr _ h; push_cast at this; omega
  have hc : cov (σ.take t ++ ((m:ℤ)+1) :: σ.drop t) = cov σ + if (m:ℤ) ∈ σ.drop t then 1 else 0 := by
    rw [cov_plus hm hσ.absb hσ.absr, List.take_append_drop]
    congr 1
    split_ifs with h
    · exact List.count_eq_one_of_mem hσ.rnodup h
    · exact List.count_eq_zero.mpr h
  unfold D lab rootv
  rw [hd, hc]
  simp only [hn1, hn2, decide_false, if_false]
  by_cases h : (m:ℤ) ∈ σ.drop t <;> simp [h]

open Classical in
theorem cnt_succ {m : ℕ} (hm : 1 ≤ m) (t : ℕ) (e : Bool × ℕ × ℕ) :
    cnt (m+1) t e = ∑ σ ∈ H m t, R t (D m t σ) e +
      (if 1 ≤ t then ((H m (t-1)).filter (fun σ => rootv (D m (t-1) σ) = e)).card else 0) := by
  unfold cnt
  rw [← Finset.card_filter_add_card_filter_not (fun π => ((m:ℤ)+1) ∈ π.take t)]
  rw [add_comm]
  congr 1
  · rw [Finset.filter_filter]
    have := card_nonroot hm (fun π => D (m+1) t π = e) (t := t)
    rw [Finset.filter_congr (q := fun π => ((m:ℤ)+1) ∉ π.take t ∧ D (m+1) t π = e)
      (fun x _ => and_comm)]
    convert this.trans (Finset.sum_congr rfl ?_) using 1
    · congr
    intro σ hσ
    rw [mem_H] at hσ
    rw [← child_count hm hσ e]
    apply congrArg Finset.card
    ext p; simp only [Finset.mem_filter]
  · rw [Finset.filter_filter]
    rcases Nat.eq_zero_or_pos t with ht | ht
    · subst ht
      rw [if_neg (by omega), Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro x _; simp
    · obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
      rw [if_pos (by omega), Nat.add_sub_cancel]
      have := card_root hm (fun π => D (m+1) (t'+1) π = e) (t := t')
      rw [Finset.filter_congr (q := fun π => ((m:ℤ)+1) ∈ π.take (t'+1) ∧ D (m+1) (t'+1) π = e)
        (fun x _ => and_comm)]
      convert this using 1
      · congr
      apply congrArg Finset.card
      ext σ
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨h1, h2⟩; refine ⟨h1, ?_⟩; rw [root_D hm (mem_H.mp h1)]; exact h2
      · rintro ⟨h1, h2⟩; refine ⟨h1, ?_⟩; rw [← root_D hm (mem_H.mp h1)]; exact h2

open Classical in
theorem sum_agg {m t : ℕ} {S : Finset (Bool × ℕ × ℕ)} (hS : ∀ σ ∈ H m t, D m t σ ∈ S)
    (g : Bool × ℕ × ℕ → ℕ) :
    ∑ σ ∈ H m t, g (D m t σ) = ∑ d ∈ S, cnt m t d * g d := by
  rw [← Finset.sum_fiberwise_of_maps_to hS]
  apply Finset.sum_congr rfl
  intro d _
  rw [Finset.sum_congr rfl (g := fun _ => g d) (fun x hx => by
    simp only [Finset.mem_filter] at hx; rw [hx.2]), Finset.sum_const, smul_eq_mul]
  rfl

theorem D_mem_SB {m t : ℕ} (hF : ∀ e, cnt m t e = F m t e) {σ : List ℤ} (hσ : σ ∈ H m t) :
    D m t σ ∈ SB m := by
  classical
  apply F_supp
  rw [← hF]
  unfold cnt
  apply Finset.card_ne_zero.mpr
  exact ⟨σ, by simp [hσ]⟩

theorem aligned_short {L : List En} (h : L.length ≤ 2) : Aligned L := by
  intro x y z hs; have := hs.length_le; simp at this; omega

theorem InH_one (t : ℕ) (π : List ℤ) :
    InH 1 t π ↔ (t = 0 ∧ (π = [1] ∨ π = [-1])) ∨ (t = 1 ∧ π = [1]) := by
  constructor
  · intro h
    have hl := h.len
    obtain ⟨x, rfl⟩ : ∃ x, π = [x] := by
      match π, hl with
      | [x], _ => exact ⟨x, rfl⟩
    have hx : x.natAbs = 1 := by
      have := h.1; unfold SPw at this; simp at this; exact this
    have ht := h.tle
    have hb := h.2.1
    rcases Nat.eq_zero_or_pos t with h0 | h0
    · left; refine ⟨h0, ?_⟩; simp; omega
    · right; refine ⟨by omega, ?_⟩
      have : t = 1 := by omega
      subst this
      have := hb.2.2 x (by simp); simp; omega
  · rintro (⟨rfl, h | h⟩ | ⟨rfl, rfl⟩)
    all_goals
      subst_vars
      refine ⟨by unfold SPw; simp, ?_, aligned_short (by simp [full])⟩
      unfold blockOK; simp

theorem UCset_one : UCset 1 [1] = {0, 1} := by
  classical
  ext j
  simp only [UCset, Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton,
    List.length_singleton]
  constructor
  · rintro ⟨h, -⟩; omega
  · intro h
    refine ⟨by omega, ?_⟩
    intro z hz hz1
    rcases h with rfl | rfl <;> simp at hz <;> omega

theorem D_one_pos : D 1 0 [1] = (true, 2, 0) := by
  classical
  unfold D lab
  simp only [List.drop_zero, Nat.cast_one, List.mem_singleton, if_true, UCset_one]
  simp [cov, pairs, succ]

theorem D_one_neg : D 1 0 [-1] = (false, 2, 1) := by
  classical
  unfold D lab
  simp [cov, pairs, succ]

theorem D_one_one : D 1 1 [1] = (false, 1, 0) := by
  classical
  unfold D lab
  simp [cov, pairs, succ]

theorem cnt_one (t : ℕ) (e : Bool × ℕ × ℕ) : cnt 1 t e = F 1 t e := by
  classical
  obtain ⟨y, l, c⟩ := e
  rcases Nat.lt_trichotomy t 1 with ht | rfl | ht
  · have h0 : t = 0 := by omega
    subst h0
    have hH : H 1 0 = {[1], [-1]} := by
      ext π; rw [mem_H, InH_one]; simp
    unfold cnt; rw [hH, Finset.filter_insert, Finset.filter_singleton, D_one_pos, D_one_neg]
    clear hH
    cases y <;> rcases c with _ | _ | c <;> simp [F, FY, FX] <;> (try split_ifs) <;> (try simp_all) <;> (try intros) <;> omega
  · have hH : H 1 1 = {[1]} := by
      ext π; rw [mem_H, InH_one]; simp
    unfold cnt; rw [hH, Finset.filter_singleton, D_one_one]
    clear hH
    cases y <;> rcases c with _ | _ | c <;> simp [F, FY, FX] <;> (try split_ifs) <;> (try simp_all) <;> (try intros) <;> omega
  · have hH : H 1 t = ∅ := by
      ext π; rw [mem_H, InH_one]; simp; omega
    unfold cnt; rw [hH]
    clear hH
    cases y <;> rcases c with _ | c <;> simp [F, FY, FX] <;> (try split_ifs) <;> (try simp_all) <;> (try intros) <;> omega

theorem cnt_F : ∀ m, 1 ≤ m → ∀ t e, cnt m t e = F m t e := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => exact cnt_one
  | succ m hm ih =>
    intro t e
    classical
    rw [cnt_succ hm, arith hm,
      sum_agg (fun σ hσ => D_mem_SB (ih t) hσ) (fun d => R t d e)]
    congr 1
    · apply Finset.sum_congr rfl; intro d _; rw [ih]
    · split_ifs with ht
      · rw [Finset.card_filter,
          sum_agg (fun σ hσ => D_mem_SB (ih (t-1)) hσ) (fun d => if rootv d = e then 1 else 0)]
        apply Finset.sum_congr rfl; intro d _; rw [ih]
      · rfl

end TB
