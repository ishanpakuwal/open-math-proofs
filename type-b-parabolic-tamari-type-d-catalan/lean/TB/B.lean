import TB.A

namespace TB

theorem split_unique {N : ℕ} : ∀ {A A' B B' : List ℤ} {v v' : ℤ}, v.natAbs = N → v'.natAbs = N →
    (∀ x ∈ A, x.natAbs < N) → (∀ x ∈ A', x.natAbs < N) →
    A ++ v :: B = A' ++ v' :: B' → A = A' ∧ v = v' ∧ B = B'
  | [], [], _, _, _, _, _, _, _, _, h => by simp at h; exact ⟨rfl, h⟩
  | [], a :: A', _, _, v, _, hv, _, _, hA', h => by
      simp at h; obtain ⟨h1, _⟩ := h; have := hA' a (by simp); rw [← h1] at this; omega
  | a :: A, [], _, _, _, v', _, hv', hA, _, h => by
      simp at h; obtain ⟨h1, _⟩ := h; have := hA a (by simp); rw [h1] at this; omega
  | a :: A, a' :: A', _, _, _, _, hv, hv', hA, hA', h => by
      simp at h
      obtain ⟨rfl, h⟩ := h
      obtain ⟨h1, h2, h3⟩ := split_unique hv hv' (fun x hx => hA x (by simp [hx]))
        (fun x hx => hA' x (by simp [hx])) h
      exact ⟨by rw [h1], h2, h3⟩

/-- the child of `σ = b ++ r` obtained by inserting `v` at position `j` of `r` -/
def child (b r : List ℤ) (j : ℕ) (v : ℤ) : List ℤ := b ++ (r.take j ++ v :: r.drop j)

def sgns (m : ℕ) : Finset ℤ := {(m:ℤ)+1, -((m:ℤ)+1)}

theorem InH.len {n t : ℕ} {w : List ℤ} (h : InH n t w) : w.length = n := SPw_len h.1
theorem InH.tle {n t : ℕ} {w : List ℤ} (h : InH n t w) : t ≤ n := by
  have := h.2.1.1; rw [h.len] at this; exact this

open Classical in
/-- non-root elements of `H (m+1) t` correspond to (parent, site) pairs -/
theorem card_nonroot {m t : ℕ} (hm : 1 ≤ m) (Q : List ℤ → Prop) :
    ((H (m+1) t).filter (fun π => ((m:ℤ)+1) ∉ π.take t ∧ Q π)).card =
      ∑ σ ∈ H m t, (((Finset.range (m - t + 1)) ×ˢ sgns m).filter (fun p =>
        InH (m+1) t (child (σ.take t) (σ.drop t) p.1 p.2) ∧
          Q (child (σ.take t) (σ.drop t) p.1 p.2))).card := by
  rw [← Finset.card_sigma]
  symm
  apply Finset.card_bij (fun x _ => child (x.1.take t) (x.1.drop t) x.2.1 x.2.2)
  · rintro ⟨σ, j, v⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hx
    obtain ⟨hσ, ⟨hj, hv⟩, hin, hQ⟩ := hx
    rw [mem_H] at hσ
    have hlen : (σ.take t).length = t := by simp [hσ.len, hσ.tle]
    simp only [Finset.mem_filter, mem_H]
    refine ⟨hin, ?_, hQ⟩
    simp only [child, take_app hlen]
    intro hmem
    have := (hσ.1.abs (List.mem_of_mem_take hmem)).2
    simp at this
  · rintro ⟨σ, j, v⟩ hx ⟨σ', j', v'⟩ hx' heq
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
      mem_H, sgns, Finset.mem_insert, Finset.mem_singleton] at hx hx'
    obtain ⟨hσ, ⟨hj, hv⟩, -, -⟩ := hx
    obtain ⟨hσ', ⟨hj', hv'⟩, -, -⟩ := hx'
    have hlen : (σ.take t).length = t := by simp [hσ.len, hσ.tle]
    have hlen' : (σ'.take t).length = t := by simp [hσ'.len, hσ'.tle]
    simp only [child] at heq
    have hb : σ.take t = σ'.take t := by
      have := congrArg (List.take t) heq; rwa [take_app hlen, take_app hlen'] at this
    have hr := congrArg (List.drop t) heq
    rw [drop_app hlen, drop_app hlen'] at hr
    have habs : ∀ {w : List ℤ}, InH m t w → ∀ x ∈ w.drop t, x.natAbs < m + 1 := by
      intro w hw x hx; have := (hw.1.abs (List.mem_of_mem_drop hx)).2; omega
    obtain ⟨h1, h2, h3⟩ := split_unique (N := m+1)
      (by rcases hv with rfl | rfl <;> simp; omega) (by rcases hv' with rfl | rfl <;> simp; omega)
      (fun x hx => habs hσ x (List.mem_of_mem_take hx)) (fun x hx => habs hσ' x (List.mem_of_mem_take hx)) hr
    have hrl : (σ.drop t).length = m - t := by simp [hσ.len]
    have hrl' : (σ'.drop t).length = m - t := by simp [hσ'.len]
    have hjj : j = j' := by
      have := congrArg List.length h1
      simp [hrl, hrl'] at this; omega
    subst hjj
    have hdr : σ.drop t = σ'.drop t := by
      rw [← List.take_append_drop j (σ.drop t), ← List.take_append_drop j (σ'.drop t), h1, h3]
    have : σ = σ' := by rw [← List.take_append_drop t σ, ← List.take_append_drop t σ', hb, hdr]
    subst this; subst h2; rfl
  · intro π hπ
    simp only [Finset.mem_filter, mem_H] at hπ
    obtain ⟨hin, hN, hQ⟩ := hπ
    have hlen : (π.take t).length = t := by simp [hin.len, hin.tle]
    -- find the entry ±(m+1) in the rest
    obtain ⟨y, hy, hya⟩ := hin.1.exists (k := m+1) (by omega) le_rfl
    have hyd : y ∈ π.drop t := by
      rw [← List.take_append_drop t π] at hy
      rcases List.mem_append.mp hy with h | h
      · exfalso
        rcases Int.natAbs_eq_natAbs_iff.mp (show y.natAbs = ((m:ℤ)+1).natAbs by simp [hya]) with h' | h'
        · exact hN (h' ▸ h)
        · have := hin.2.1.2.2 y h; omega
      · exact h
    obtain ⟨A, B, hAB⟩ := List.append_of_mem hyd
    have hπe : π = π.take t ++ (A ++ y :: B) := by rw [← hAB, List.take_append_drop]
    have hyv : y = (m:ℤ)+1 ∨ y = -((m:ℤ)+1) := by
      rcases Int.natAbs_eq_natAbs_iff.mp (show y.natAbs = ((m:ℤ)+1).natAbs by simp [hya]) with h' | h'
      · exact Or.inl h'
      · exact Or.inr h'
    have hσ : InH m t (π.take t ++ (A ++ B)) := by
      rcases hyv with rfl | rfl
      · rw [hπe] at hin; exact ((InH_plus hm hlen).mp hin).1
      · rw [hπe] at hin; exact ((InH_minus hm hlen).mp hin).1
    have hlenσ : ((π.take t ++ (A ++ B)).take t) = π.take t := take_app hlen
    have hdropσ : ((π.take t ++ (A ++ B)).drop t) = A ++ B := drop_app hlen
    have hchild : child (π.take t) (A ++ B) A.length y = π := by
      unfold child; rw [List.take_left' rfl, List.drop_left' rfl]; exact hπe.symm
    refine ⟨⟨π.take t ++ (A ++ B), A.length, y⟩, ?_, ?_⟩
    · simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_product, Finset.mem_range, mem_H,
        sgns, Finset.mem_insert, Finset.mem_singleton, hlenσ, hdropσ, hchild]
      refine ⟨hσ, ⟨?_, hyv⟩, hin, hQ⟩
      have h1 := hσ.len; simp [hlen] at h1
      omega
    · simp only [hlenσ, hdropσ, hchild]

theorem last_of_max {N : ℤ} : ∀ {l : List ℤ}, l.Pairwise (· < ·) → N ∈ l → (∀ x ∈ l, x ≤ N) →
    ∃ l', l = l' ++ [N]
  | [], _, h, _ => by simp at h
  | [a], _, h, _ => by simp at h; subst h; exact ⟨[], rfl⟩
  | a :: c :: l, hp, h, hle => by
      have hp' := List.pairwise_cons.mp hp
      have hN : N ∈ c :: l := by
        rcases List.mem_cons.mp h with h | h
        · subst h; have := hp'.1 c (by simp); have := hle c (by simp); omega
        · exact h
      obtain ⟨l', hl'⟩ := last_of_max hp'.2 hN (fun x hx => hle x (by simp [hx]))
      exact ⟨a :: l', by rw [hl']; rfl⟩

open Classical in
theorem card_root {m t : ℕ} (hm : 1 ≤ m) (Q : List ℤ → Prop) :
    ((H (m+1) (t+1)).filter (fun π => ((m:ℤ)+1) ∈ π.take (t+1) ∧ Q π)).card =
      ((H m t).filter (fun σ => Q (σ.take t ++ ((m:ℤ)+1) :: σ.drop t))).card := by
  symm
  apply Finset.card_bij (fun σ _ => σ.take t ++ ((m:ℤ)+1) :: σ.drop t)
  · intro σ hσ
    simp only [Finset.mem_filter, mem_H] at hσ ⊢
    obtain ⟨hσ, hQ⟩ := hσ
    have hlen : (σ.take t).length = t := by simp [hσ.len, hσ.tle]
    have hin : InH (m+1) (t+1) (σ.take t ++ ((m:ℤ)+1) :: σ.drop t) := by
      rw [InH_root hm hlen, List.take_append_drop]; exact hσ
    refine ⟨hin, ?_, hQ⟩
    have e : σ.take t ++ ((m:ℤ)+1) :: σ.drop t = (σ.take t ++ [((m:ℤ)+1)]) ++ σ.drop t := by simp
    rw [e, take_app (by simp [hlen])]; simp
  · intro σ hσ σ' hσ' heq
    simp only [Finset.mem_filter, mem_H] at hσ hσ'
    have hlen : (σ.take t).length = t := by simp [hσ.1.len, hσ.1.tle]
    have hlen' : (σ'.take t).length = t := by simp [hσ'.1.len, hσ'.1.tle]
    have h1 := congrArg (List.take t) heq
    have h2 := congrArg (List.drop (t+1)) heq
    rw [take_app hlen, take_app hlen'] at h1
    have e : ∀ {w : List ℤ}, (w.take t).length = t →
        (w.take t ++ ((m:ℤ)+1) :: w.drop t).drop (t+1) = w.drop t := by
      intro w hw
      have : w.take t ++ ((m:ℤ)+1) :: w.drop t = (w.take t ++ [((m:ℤ)+1)]) ++ w.drop t := by simp
      rw [this, drop_app (by simp [hw])]
    rw [e hlen, e hlen'] at h2
    rw [← List.take_append_drop t σ, ← List.take_append_drop t σ', h1, h2]
  · intro π hπ
    simp only [Finset.mem_filter, mem_H] at hπ
    obtain ⟨hin, hN, hQ⟩ := hπ
    have hlen : (π.take (t+1)).length = t+1 := by simp [hin.len, hin.tle]
    obtain ⟨b, hb⟩ := last_of_max hin.2.1.2.1 hN (fun x hx => by
      have := (hin.1.abs (List.mem_of_mem_take hx)).2; omega)
    have hbl : b.length = t := by have := congrArg List.length hb; simp [hlen] at this; omega
    have hπe : π = b ++ ((m:ℤ)+1) :: π.drop (t+1) := by
      conv_lhs => rw [← List.take_append_drop (t+1) π, hb]
      simp
    have hσ : InH m t (b ++ π.drop (t+1)) := by
      rw [hπe] at hin; exact (InH_root hm hbl).mp hin
    refine ⟨b ++ π.drop (t+1), ?_, ?_⟩
    · simp only [Finset.mem_filter, mem_H, take_app hbl, drop_app hbl]
      exact ⟨hσ, by rw [← hπe]; exact hQ⟩
    · simp only [take_app hbl, drop_app hbl]; exact hπe.symm

end TB
