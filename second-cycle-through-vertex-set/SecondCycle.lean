import Mathlib

open SimpleGraph Finset

namespace SecondHamiltonian

variable {V : Type*}

/-! ### Part 1. The lollipop parity theorem

`IsState G Γ a b p`: the list `p` is a simple path of `G`, written from its free end
to the fixed end `…, b, a`, which passes through every vertex of `Γ`. -/

def IsState (G : SimpleGraph V) (Γ : Set V) (a b : V) (p : List V) : Prop :=
  p.Nodup ∧ p.IsChain G.Adj ∧ (∀ g ∈ Γ, g ∈ p) ∧ [b, a] <:+ p

/-- `(p, y)` is a move: `y` is a neighbour of the free end `x` of `p`, other than `a`, and not
the predecessor of `x` when `x ∈ Γ`. -/
def IsMove (G : SimpleGraph V) (Γ : Set V) (a : V) : List V → V → Prop
  | x :: z :: _, y => G.Adj x y ∧ y ≠ a ∧ ¬ (y = z ∧ x ∈ Γ)
  | _, _ => False

open Classical in
/-- rotation of the path `p` at its vertex `y` -/
noncomputable def rot (p : List V) (y : V) : List V :=
  (p.takeWhile (· ≠ y)).reverse ++ p.dropWhile (· ≠ y)

lemma rot_eq {L R : List V} {y : V} (h : y ∉ L) :
    rot (L ++ y :: R) y = L.reverse ++ y :: R := by
  classical
  have h1 : ∀ x ∈ L, (decide (x ≠ y)) = true := fun x hx => by
    simp only [decide_eq_true_eq]; rintro rfl; exact h hx
  unfold rot
  rw [List.takeWhile_append_of_pos h1, List.dropWhile_append_of_pos h1]
  simp

open Classical in
/-- the partner of a move -/
noncomputable def partner : List V × V → List V × V
  | (x :: z :: R, y) =>
      if y = z then (z :: R, x)
      else if y ∈ x :: z :: R then (rot (x :: z :: R) y, y)
      else (y :: x :: z :: R, x)
  | q => q

variable {G : SimpleGraph V} {Γ : Set V} {a b : V}

lemma suffix_tail {y : V} {L R : List V} (h : [b, a] <:+ L ++ y :: R) (hy : y ≠ a) :
    [b, a] <:+ y :: R := by
  refine List.suffix_of_suffix_length_le h (List.suffix_append L (y :: R)) ?_
  rcases R with _ | ⟨r, R⟩
  · exfalso
    obtain ⟨t, ht⟩ := h
    have := congrArg List.getLast? ht
    simp at this
    exact hy this.symm
  · simp

/-- everything needed about the partner of a move -/
lemma partner_spec {p : List V} {y : V} (hp : IsState G Γ a b p) (hm : IsMove G Γ a p y) :
    IsState G Γ a b (partner (p, y)).1 ∧ IsMove G Γ a (partner (p, y)).1 (partner (p, y)).2 ∧
      partner (p, y) ≠ (p, y) ∧ partner (partner (p, y)) = (p, y) := by
  classical
  obtain ⟨hnd, hch, hΓ, hs⟩ := hp
  match p, hm with
  | x :: z :: R, hm =>
    obtain ⟨hxy, hya, hyz⟩ := hm
    have hxz : G.Adj x z := by
      have := hch; rw [List.isChain_cons_cons] at this; exact this.1
    have hchz : (z :: R).IsChain G.Adj := by
      have := hch; rw [List.isChain_cons_cons] at this; exact this.2
    have hxn : x ∉ z :: R := (List.nodup_cons.1 hnd).1
    by_cases h1 : y = z
    · -- drop the free end
      subst h1
      have hxΓ : x ∉ Γ := fun h => hyz ⟨rfl, h⟩
      have hs' : [b, a] <:+ y :: R := suffix_tail (L := [x]) hs hya
      have hp : partner (x :: y :: R, y) = (y :: R, x) := by simp [partner]
      obtain ⟨w, R', rfl⟩ : ∃ w R', R = w :: R' := by
        rcases R with _ | ⟨w, R'⟩
        · have := hs'.length_le; simp at this
        · exact ⟨w, R', rfl⟩
      have hxa : x ≠ a := by
        rintro rfl
        exact hxn (hs'.subset (by simp))
      have hxw : x ≠ w := by rintro rfl; simp at hxn
      rw [hp]
      refine ⟨⟨(List.nodup_cons.1 hnd).2, hchz, fun g hg => ?_, hs'⟩,
        ⟨hxy.symm, hxa, fun h => hxw h.1⟩, ?_, ?_⟩
      · rcases List.mem_cons.1 (hΓ g hg) with rfl | h
        · exact absurd hg hxΓ
        · exact h
      · intro h; have := congrArg (fun q => q.1.length) h; simp at this
      · simp only [partner]
        rw [ite_eq_right hxw, ite_eq_right hxn]
    · by_cases h2 : y ∈ x :: z :: R
      · -- rotate
        have hp : partner (x :: z :: R, y) = (rot (x :: z :: R) y, y) := by
          simp only [partner]; rw [ite_eq_right h1, ite_eq_left h2]
        obtain ⟨L, S, hL, hyL⟩ := List.eq_append_cons_of_mem h2
        obtain ⟨M, rfl⟩ : ∃ M, L = x :: z :: M := by
          rcases L with _ | ⟨u, _ | ⟨v, M⟩⟩
          · simp at hL; exact absurd hL.1 hxy.ne
          · simp at hL; exact absurd hL.2.1.symm h1
          · simp at hL; exact ⟨M, by rw [hL.1, hL.2.1]⟩
        obtain ⟨u, v, N, hN⟩ : ∃ u v N, (x :: z :: M).reverse = u :: v :: N := by
          rcases h : (x :: z :: M).reverse with _ | ⟨u, _ | ⟨v, N⟩⟩
          · simp at h
          · have := congrArg List.length h; simp at this
          · exact ⟨u, v, N, rfl⟩
        have hr : rot (x :: z :: R) y = u :: v :: (N ++ y :: S) := by
          rw [hL, rot_eq hyL, hN]; rfl
        have hr' : u :: v :: (N ++ y :: S) = (x :: z :: M).reverse ++ y :: S := by rw [hN]; rfl
        have hyr : y ∉ u :: v :: N := by rw [← hN]; exact mt List.mem_reverse.1 hyL
        have hperm : (u :: v :: (N ++ y :: S)).Perm (x :: z :: R) := by
          rw [hr', hL]; exact (List.reverse_perm _).append_right _
        rw [hL, List.isChain_append] at hch
        obtain ⟨c1, c2, c3⟩ := hch
        have hlast : u ∈ (x :: z :: M).getLast? := by
          rw [← List.head?_reverse, hN]; simp
        rw [hp, hr]
        refine ⟨⟨hperm.nodup_iff.2 hnd, ?_, fun g hg => hperm.mem_iff.2 (hΓ g hg), ?_⟩,
          ⟨c3 u hlast y (by simp), hya, fun h => hyr (by
            have h5 : y = v := h.1
            simp [h5])⟩, ?_, ?_⟩
        · rw [hr', List.isChain_append]
          refine ⟨?_, c2, ?_⟩
          · rw [List.isChain_reverse]
            exact c1.imp fun _ _ h => h.symm
          · intro s hs t ht
            simp at hs ht
            subst hs; subst ht; exact hxy
        · rw [hr']
          rw [hL] at hs
          exact (suffix_tail hs hya).trans (List.suffix_append _ _)
        · intro h
          have h3 : u = x := by simpa using congrArg (fun q => q.1.head?) h
          have hnd' : (x :: z :: M).reverse.Nodup := by
            rw [List.nodup_reverse]
            rw [hL] at hnd
            exact (List.nodup_append.1 hnd).1
          have h4 : (x :: z :: M).reverse.getLast? = some x := by simp
          rw [hN] at h4 hnd'
          rw [List.getLast?_cons_cons, h3] at *
          exact (List.nodup_cons.1 hnd').1 (List.mem_of_getLast? h4)
        · have hmem : y ∈ u :: v :: (N ++ y :: S) := by simp
          have hyv : y ≠ v := fun h => hyr (by simp [h])
          simp only [partner]
          rw [ite_eq_right hyv, ite_eq_left hmem, hr', rot_eq (mt List.mem_reverse.1 hyL), List.reverse_reverse, ← hL]
      · -- extend
        have hp : partner (x :: z :: R, y) = (y :: x :: z :: R, x) := by
          simp only [partner]; rw [ite_eq_right h1, ite_eq_right h2]
        have hxa : x ≠ a := by
          rintro rfl
          obtain ⟨w, hw⟩ := hs
          rcases w with _ | ⟨w, W⟩
          · simp at hw; exact hxn (by simp [← hw.2.1])
          · simp at hw; exact hxn (by rw [← hw.2]; simp)
        rw [hp]
        refine ⟨⟨List.nodup_cons.2 ⟨h2, hnd⟩, ?_, fun g hg => List.mem_cons_of_mem _ (hΓ g hg),
          hs.trans (List.suffix_cons _ _)⟩, ⟨hxy.symm, hxa, fun h => h2 (hΓ y h.2)⟩, ?_, ?_⟩
        · rw [List.isChain_cons_cons]; exact ⟨hxy.symm, hch⟩
        · intro h; have := congrArg (fun q => q.1.length) h; simp at this
        · simp [partner]

lemma finite_states [Finite V] : {p | IsState G Γ a b p}.Finite := by
  classical
  have := Fintype.ofFinite V
  have : Set.Finite {l : List V | l.Nodup} :=
    Set.finite_coe_iff.1 (inferInstanceAs (Finite {l : List V // l.Nodup}))
  exact this.subset fun p hp => hp.1

/-- the free end is a neighbour of `a`, so that the path closes to a cycle -/
def Closes (G : SimpleGraph V) (a : V) (p : List V) : Prop := ∀ x ∈ p.head?, G.Adj x a

open Classical in
/-- **Parity theorem.**  Suppose every vertex other than `a`, `b` has odd degree if it lies in `Γ`
and even degree otherwise, and `Γ` is not contained in `{a, b}`.  Then the number of cycles through
the edge `ab` which contain all of `Γ` is even. -/
theorem even_closing [Fintype V] (hg : ∃ g ∈ Γ, g ≠ a ∧ g ≠ b)
    (hdeg : ∀ x, x ≠ a → x ≠ b → (∑ y, if G.Adj x y then (1 : ZMod 2) else 0) =
      if x ∈ Γ then 1 else 0) :
    ∑ p ∈ (finite_states (G := G) (Γ := Γ) (a := a) (b := b)).toFinset,
      (if Closes G a p then (1 : ZMod 2) else 0) = 0 := by
  set T := (finite_states (G := G) (Γ := Γ) (a := a) (b := b)).toFinset with hT
  have hmemT : ∀ p, p ∈ T ↔ IsState G Γ a b p := by simp [hT]
  have key : ∑ q ∈ (T ×ˢ (univ : Finset V)).filter (fun q => IsMove G Γ a q.1 q.2),
      (1 : ZMod 2) = 0 := by
    have hm : ∀ q ∈ (T ×ˢ (univ : Finset V)).filter (fun q => IsMove G Γ a q.1 q.2),
        IsState G Γ a b q.1 ∧ IsMove G Γ a q.1 q.2 := by
      intro q hq
      rw [mem_filter, mem_product, hmemT] at hq
      exact ⟨hq.1.1, hq.2⟩
    refine Finset.sum_involution (fun q _ => partner q) (fun _ _ => by decide)
      (fun q hq _ => (partner_spec (hm q hq).1 (hm q hq).2).2.2.1) (fun q hq => ?_)
      (fun q hq => (partner_spec (hm q hq).1 (hm q hq).2).2.2.2)
    rw [mem_filter, mem_product, hmemT]
    have := partner_spec (hm q hq).1 (hm q hq).2
    exact ⟨⟨this.1, mem_univ _⟩, this.2.1⟩
  rw [sum_filter, sum_product] at key
  refine Eq.trans ?_ key
  refine sum_congr rfl fun p hp => ?_
  obtain ⟨hnd, hch, hΓ, hs⟩ := (hmemT p).1 hp
  obtain ⟨g, hgΓ, hga, hgb⟩ := hg
  obtain ⟨W, rfl⟩ := hs
  obtain ⟨x, z, R, hpq, hxa, hxb, hza⟩ : ∃ x z R, W ++ [b, a] = x :: z :: R ∧ x ≠ a ∧ x ≠ b ∧
      z ≠ a := by
    rcases W with _ | ⟨x, _ | ⟨z, W⟩⟩
    · have := hΓ g hgΓ; simp at this; tauto
    · simp at hnd; exact ⟨x, b, [a], rfl, by tauto, by tauto, by tauto⟩
    · simp at hnd; exact ⟨x, z, W ++ [b, a], rfl, by tauto, by tauto, by tauto⟩
  rw [hpq] at hch ⊢
  have hxz : G.Adj x z := by rw [List.isChain_cons_cons] at hch; exact hch.1
  have hpt : ∀ y, (if IsMove G Γ a (x :: z :: R) y then (1 : ZMod 2) else 0) =
      (if G.Adj x y then 1 else 0) + (if y = a then (if G.Adj x a then 1 else 0) else 0) +
        (if y = z then (if x ∈ Γ then 1 else 0) else 0) := by
    intro y
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    simp only [IsMove]
    by_cases h1 : y = a
    · subst h1
      by_cases h : G.Adj x y <;> simp [h, hza.symm, h11]
    · by_cases h2 : y = z
      · subst h2
        by_cases h : x ∈ Γ <;> simp [h, h1, hxz, h11]
      · simp [h1, h2]
  simp only [hpt, sum_add_distrib, sum_ite_eq', mem_univ, ite_true, hdeg x hxa hxb]
  have : Closes G a (x :: z :: R) ↔ G.Adj x a := by simp [Closes]
  simp only [this]
  have h2 : ∀ s t : ZMod 2, s = t + s + t := by decide
  exact h2 _ _

/-! ### Part 2. Choosing a subgraph with prescribed parities -/

open Classical in
lemma exists_join [Fintype V] {K : SimpleGraph V} {u v : V} (w : K.Walk u v) :
    ∃ f : Sym2 V → ZMod 2, (∀ e, f e ≠ 0 → e ∈ K.edgeSet) ∧
      ∀ x, ∑ y, f s(x, y) = (if x = u then 1 else 0) + (if x = v then 1 else 0) := by
  induction w with
  | nil => exact ⟨0, by simp, fun x => by split_ifs <;> first | simp; done | simp; decide⟩
  | @cons u m v h w ih =>
    obtain ⟨f, hf, hx⟩ := ih
    refine ⟨fun e => (if e = s(u, m) then 1 else 0) + f e, fun e he => ?_, fun x => ?_⟩
    · by_cases h1 : e = s(u, m)
      · subst h1; exact h
      · exact hf e (by simpa [h1] using he)
    · rw [sum_add_distrib, hx]
      have : ∀ y, (if s(x, y) = s(u, m) then (1 : ZMod 2) else 0) =
          (if y = m then (if x = u then 1 else 0) else 0) +
            (if y = u then (if x = m then 1 else 0) else 0) := by
        intro y
        have hum := h.ne
        by_cases h1 : x = u <;> by_cases h2 : y = m <;> by_cases h3 : x = m <;>
          by_cases h4 : y = u <;> simp_all
      simp only [this, sum_add_distrib, sum_ite_eq', mem_univ, ite_true]
      have h2 : ∀ r s t : ZMod 2, r + s + (s + t) = r + t := by decide
      exact h2 _ _ _

open Classical in
lemma exists_parity [Fintype V] {K : SimpleGraph V} (hK : K.Connected) (Γ : Set V) (a : V) :
    ∃ f : Sym2 V → ZMod 2, (∀ e, f e ≠ 0 → e ∈ K.edgeSet) ∧
      ∀ x, x ≠ a → ∑ y, f s(x, y) = if x ∈ Γ then 1 else 0 := by
  choose f hf hx using fun v => exists_join (hK.preconnected v a).some
  refine ⟨fun e => ∑ v ∈ univ.filter (· ∈ Γ), f v e, fun e he => ?_, fun x hxa => ?_⟩
  · obtain ⟨v, _, hv⟩ := exists_ne_zero_of_sum_ne_zero he
    exact hf v e hv
  · rw [sum_comm]
    simp only [hx, ite_eq_right hxa, add_zero]
    rw [sum_ite_eq]
    simp

/-! ### Part 3. Cycles and lists -/

lemma chain_edges {u v : V} (w : G.Walk u v) :
    w.support.IsChain (fun x y => s(x, y) ∈ w.edges) := by
  induction w with
  | nil => simp
  | cons h w ih =>
    cases w with
    | nil => simp
    | cons h' w' =>
      rw [Walk.support_cons, Walk.support_cons, List.isChain_cons_cons]
      refine ⟨by simp, ?_⟩
      rw [Walk.support_cons] at ih
      exact ih.imp fun x y hxy => by
        rw [Walk.edges_cons]; exact List.mem_cons_of_mem _ hxy

lemma exists_walk : ∀ (l : List V) (x a : V), (x :: l).IsChain G.Adj → (x :: l).getLast? = some a →
    ∃ w : G.Walk x a, w.support = x :: l
  | [], x, a, _, h => by simp at h; subst h; exact ⟨Walk.nil, rfl⟩
  | y :: l, x, a, hc, h => by
    rw [List.isChain_cons_cons] at hc
    obtain ⟨w, hw⟩ := exists_walk l y a hc.2 (by simpa using h)
    exact ⟨Walk.cons hc.1 w, by simp [hw]⟩

/-- in a relation with at most two neighbours at each vertex, a path closing up at `a` is
determined by its first two vertices -/
lemma unique_path {N : V → V → Prop} (hs : ∀ x y, N x y → N y x)
    (h2 : ∀ c x y w, N c x → N c y → N c w → x ≠ y → x ≠ w → y = w) (a : V) :
    ∀ (l₁ l₂ : List V) (u c : V), c ≠ a → (u = a → l₁ ≠ [] ∧ l₂ ≠ []) →
      (u :: c :: l₁).IsChain N → (u :: c :: l₂).IsChain N → (u :: c :: l₁).Nodup →
      (u :: c :: l₂).Nodup → a ∉ l₁ → a ∉ l₂ → (∀ t ∈ (c :: l₁).getLast?, N t a) →
      (∀ t ∈ (c :: l₂).getLast?, N t a) → l₁ = l₂
  | [], [], _, _, _, _, _, _, _, _, _, _, _, _ => rfl
  | [], d :: l₂, u, c, hc, hu, c1, c2, n1, n2, a1, a2, e1, e2 => by
    exfalso
    have hua : u ≠ a := fun h => (hu h).1 rfl
    simp only [List.isChain_cons_cons] at c1 c2
    simp at n2 a2 e1
    exact a2.1 (h2 c u a d (hs _ _ c1.1) e1 c2.2.1 hua n2.1.2.1)
  | d :: l₁, [], u, c, hc, hu, c1, c2, n1, n2, a1, a2, e1, e2 => by
    exfalso
    have hua : u ≠ a := fun h => (hu h).2 rfl
    simp only [List.isChain_cons_cons] at c1 c2
    simp at n1 a1 e2
    exact a1.1 (h2 c u a d (hs _ _ c2.1) e2 c1.2.1 hua n1.1.2.1)
  | d :: l₁, d' :: l₂, u, c, hc, hu, c1, c2, n1, n2, a1, a2, e1, e2 => by
    have c1' := c1
    have c2' := c2
    simp only [List.isChain_cons_cons] at c1' c2'
    have n1' := n1
    have n2' := n2
    simp only [List.nodup_cons, List.mem_cons, not_or] at n1' n2' a1 a2
    obtain rfl : d = d' :=
      h2 c u d d' (hs _ _ c1'.1) c1'.2.1 c2'.2.1 n1'.1.2.1 n2'.1.2.1
    rw [unique_path hs h2 a l₁ l₂ c d (Ne.symm a1.1) (fun h => absurd h hc)
      (List.isChain_cons_cons.1 c1).2 (List.isChain_cons_cons.1 c2).2 (List.nodup_cons.1 n1).2
      (List.nodup_cons.1 n2).2 a1.2 a2.2 (by simpa using e1) (by simpa using e2)]

lemma unique_state {N : V → V → Prop} (hs : ∀ x y, N x y → N y x)
    (h2 : ∀ c x y w, N c x → N c y → N c w → x ≠ y → x ≠ w → y = w) {a b g : V}
    (hga : g ≠ a) (hgb : g ≠ b) {p q : List V} (np : p.Nodup) (nq : q.Nodup)
    (cp : p.IsChain N) (cq : q.IsChain N) (sp : [b, a] <:+ p) (sq : [b, a] <:+ q)
    (gp : g ∈ p) (gq : g ∈ q) (ep : ∀ x ∈ p.head?, N x a) (eq : ∀ x ∈ q.head?, N x a) :
    p = q := by
  obtain ⟨P, rfl⟩ := sp
  obtain ⟨Q, rfl⟩ := sq
  have hP : P ≠ [] := by rintro rfl; simp at gp; tauto
  have hQ : Q ≠ [] := by rintro rfl; simp at gq; tauto
  have r : ∀ X : List V, a :: b :: X.reverse = (X ++ [b, a]).reverse := by simp
  have key := unique_path hs h2 a P.reverse Q.reverse a b
    (by rintro rfl; simp [List.nodup_append] at np) (fun _ => by simpa using ⟨hP, hQ⟩)
    (by rw [r, List.isChain_reverse]; exact cp.imp fun _ _ h => hs _ _ h)
    (by rw [r, List.isChain_reverse]; exact cq.imp fun _ _ h => hs _ _ h)
    (by rw [r, List.nodup_reverse]; exact np) (by rw [r, List.nodup_reverse]; exact nq)
    (fun h => (List.nodup_append.1 np).2.2 a (List.mem_reverse.1 h) a (by simp) rfl)
    (fun h => (List.nodup_append.1 nq).2.2 a (List.mem_reverse.1 h) a (by simp) rfl)
    (by
      intro t ht; apply ep
      obtain ⟨x, X, rfl⟩ := List.exists_cons_of_ne_nil hP
      rw [List.reverse_cons, ← List.cons_append, List.getLast?_concat] at ht
      simpa using ht)
    (by
      intro t ht; apply eq
      obtain ⟨x, X, rfl⟩ := List.exists_cons_of_ne_nil hQ
      rw [List.reverse_cons, ← List.cons_append, List.getLast?_concat] at ht
      simpa using ht)
  rw [List.reverse_injective key]

lemma cycle_two {v : V} {H : G.Walk v v} (hH : H.IsCycle) (c x y w : V)
    (h1 : s(c, x) ∈ H.edges) (h2 : s(c, y) ∈ H.edges) (h3 : s(c, w) ∈ H.edges)
    (hxy : x ≠ y) (hxw : x ≠ w) : y = w := by
  by_contra hyw
  have hc : c ∈ H.support := Walk.fst_mem_support_of_mem_edges H h1
  have h := hH.ncard_neighborSet_toSubgraph_eq_two hc
  have hsub : ({x, y, w} : Set V) ⊆ H.toSubgraph.neighborSet c := by
    intro t ht
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
    rw [Subgraph.mem_neighborSet, Walk.adj_toSubgraph_iff_mem_edges]
    rcases ht with rfl | rfl | rfl <;> assumption
  have hfin : (H.toSubgraph.neighborSet c).Finite := Set.finite_of_ncard_ne_zero (by omega)
  have := Set.ncard_le_ncard hsub hfin
  rw [h, Set.ncard_eq_three.2 ⟨x, y, w, hxy, hxw, hyw, rfl⟩] at this
  omega

open Classical in
lemma cycle_parity [Fintype V] {v : V} {H : G.Walk v v} (hH : H.IsCycle) (c : V) :
    (∑ y, if s(c, y) ∈ H.edges then (1 : ZMod 2) else 0) = 0 := by
  rw [sum_boole]
  by_cases hc : c ∈ H.support
  · have h := hH.ncard_neighborSet_toSubgraph_eq_two hc
    have : (univ.filter fun y => s(c, y) ∈ H.edges).card = 2 := by
      rw [← h, ← Set.ncard_coe_finset]
      congr 1
      ext y
      simp [Subgraph.mem_neighborSet, Walk.adj_toSubgraph_iff_mem_edges]
    rw [this]; decide
  · rw [filter_false_of_mem]
    · simp
    · exact fun y _ h => hc (Walk.fst_mem_support_of_mem_edges H h)

/-! ### Part 4. The conjectures -/

/-- **Conjecture 2.1 of Abu-Affash, Carmi and Parush Tzur** (arXiv 1402.5783).  Let `G` be a finite
graph, `Γ` a set of vertices and `H` a cycle of `G` whose vertices are exactly `Γ`.  If `G` stays
connected after the edges of `H` are deleted, then `G` has another cycle that passes through all
of `Γ` (and possibly further vertices), whose edge set is not that of `H`. -/
theorem conjecture_2_1 [Finite V] (G : SimpleGraph V) (Γ : Set V) {v : V} (H : G.Walk v v)
    (hH : H.IsCycle) (hΓ : ∀ x, x ∈ H.support ↔ x ∈ Γ)
    (hconn : (G.deleteEdges {e | e ∈ H.edges}).Connected) :
    ∃ (w : V) (C : G.Walk w w), C.IsCycle ∧ (∀ x ∈ Γ, x ∈ C.support) ∧
      {e | e ∈ C.edges} ≠ {e | e ∈ H.edges} := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨f, hf, hfx⟩ := exists_parity hconn Γ v
  -- the auxiliary graph
  let G' : SimpleGraph V :=
    { Adj := fun x y => s(x, y) ∈ H.edges ∨ f s(x, y) ≠ 0
      symm := ⟨fun x y h => by rwa [Sym2.eq_swap]⟩
      loopless := ⟨fun x h => by
        rcases h with h | h
        · exact G.loopless.irrefl x (H.adj_of_mem_edges h)
        · exact (G.deleteEdges _).loopless.irrefl x (hf _ h)⟩ }
  have hG' : ∀ x y, G'.Adj x y → G.Adj x y := by
    rintro x y (h | h)
    · exact H.adj_of_mem_edges h
    · have := hf _ h
      rw [mem_edgeSet, deleteEdges_adj] at this
      exact this.1
  have hdeg : ∀ x, x ≠ v → (∑ y, if G'.Adj x y then (1 : ZMod 2) else 0) =
      if x ∈ Γ then 1 else 0 := by
    intro x hx
    have hsum := cycle_parity hH x
    rw [← hfx x hx]
    refine Eq.trans ?_ ((congrArg (· + ∑ y, f s(x, y)) hsum).trans (zero_add _))
    rw [← sum_add_distrib]
    refine sum_congr rfl fun y _ => ?_
    have h01 : ∀ t : ZMod 2, t = 0 ∨ t = 1 := by decide
    by_cases h1 : s(x, y) ∈ H.edges
    · have h0 : f s(x, y) = 0 := by
        by_contra h
        have := hf _ h
        rw [mem_edgeSet, deleteEdges_adj] at this
        exact this.2 h1
      simp [G', h1, h0]
    · rcases h01 (f s(x, y)) with h | h <;> simp [G', h1, h]
  -- read the cycle as a state
  have hlen := hH.three_le_length
  have hNs : ∀ x y, s(x, y) ∈ H.edges → s(y, x) ∈ H.edges := fun x y h => by rwa [Sym2.eq_swap]
  have hN2 := cycle_two hH
  have main : ∃ (b g : V) (p : List V), g ∈ Γ ∧ g ≠ v ∧ g ≠ b ∧ IsState G' Γ v b p ∧
      p.IsChain (fun x y => s(x, y) ∈ H.edges) ∧ ∀ x ∈ p.head?, s(x, v) ∈ H.edges := by
    cases H with
    | nil => simp at hlen
    | @cons _ x _ h q =>
      have hq := (Walk.cons_isCycle_iff q h).1 hH
      have hl : 2 ≤ q.length := by simpa using hlen
      have hch : q.support.IsChain (fun x y => s(x, y) ∈ (Walk.cons h q).edges) :=
        (chain_edges q).imp fun s t hst => by
          rw [Walk.edges_cons]; exact List.mem_cons_of_mem _ hst
      have hnd := hq.1.support_nodup
      have hlast : q.support.getLast? = some v := by
        rw [List.getLast?_eq_some_getLast q.support_ne_nil, Walk.getLast_support]
      have hsl : q.support.length = q.length + 1 := q.length_support
      have hhead : q.support.head? = some x := by cases q <;> simp
      obtain ⟨P, b, g, hP⟩ : ∃ P b g, q.support = g :: P ++ [b, v] := by
        rcases h1 : q.support.reverse with _ | ⟨s, _ | ⟨b, P⟩⟩
        · have := congrArg List.length h1; simp at this
        · have h5 := congrArg List.length h1
          rw [List.length_reverse, hsl] at h5; simp only [List.length_cons, List.length_nil] at h5; omega
        · have h2 := congrArg List.reverse h1
          have hsl' := congrArg List.length h1
          rw [List.length_reverse, hsl] at hsl'
          simp only [List.reverse_reverse, List.reverse_cons, List.append_assoc] at h2
          rcases h3 : P.reverse with _ | ⟨g, P'⟩
          · rw [h3] at h2
            have h5 := congrArg List.length h3; simp at h5; simp [h5] at hsl'; have h7 : (Walk.cons h q).length = q.length + 1 := rfl; omega
          · rw [h3] at h2
            have h4 : s = v := by
              have h6 := congrArg List.head? h1
              rw [List.head?_reverse, hlast] at h6
              simpa using h6.symm
            exact ⟨P', b, g, by rw [h2, h4]; simp⟩
      have hgmem : g ∈ (Walk.cons h q).support := by
        rw [Walk.support_cons, hP]; simp
      have hnd' := hnd
      rw [hP] at hnd'
      simp at hnd'
      refine ⟨b, g, q.support, (hΓ g).1 hgmem, by tauto, by tauto,
        ⟨hnd, hch.imp fun s t hst => Or.inl hst, fun t ht => ?_, ?_⟩, hch, ?_⟩
      · have := (hΓ t).2 ht
        rw [Walk.support_cons, List.mem_cons] at this
        rcases this with rfl | h
        · exact q.end_mem_support
        · exact h
      · rw [hP]; exact List.suffix_append _ _
      · intro t ht
        rw [hhead] at ht
        simp at ht; subst ht
        rw [Walk.edges_cons, Sym2.eq_swap]; exact List.mem_cons_self
  obtain ⟨b, g, p, hgΓ, hgv, hgb, hp, hpc, hpe⟩ := main
  -- by parity there is a second state which closes up
  have hpar := even_closing (G := G') (Γ := Γ) (a := v) (b := b) ⟨g, hgΓ, hgv, hgb⟩
    (fun x hx _ => by convert hdeg x hx)
  obtain ⟨q, hqs, hqc, hqp⟩ : ∃ q, IsState G' Γ v b q ∧ Closes G' v q ∧ q ≠ p := by
    by_contra hno
    push Not at hno
    rw [sum_eq_single p] at hpar
    · have hcl : Closes G' v p := fun x hx => Or.inl (hpe x hx)
      rw [ite_eq_left hcl] at hpar
      exact one_ne_zero hpar
    · intro q hq hqp
      rw [ite_eq_right]
      intro hc
      exact hqp (hno q (by simpa using hq) hc)
    · intro h; exact absurd (by simpa using hp) h
  obtain ⟨nq, cq, gq, sq⟩ := hqs
  have hgq := gq g hgΓ
  -- turn it into a cycle
  obtain ⟨x, z, R, rfl, hzv, hlast⟩ : ∃ x z R, q = x :: z :: R ∧ z ≠ v ∧
      (x :: z :: R).getLast? = some v := by
    obtain ⟨W, rfl⟩ := sq
    rcases W with _ | ⟨x, _ | ⟨z, W⟩⟩
    · simp at hgq; tauto
    · simp at nq; exact ⟨x, b, [v], rfl, by tauto, by simp⟩
    · simp at nq
      refine ⟨x, z, W ++ [b, v], rfl, by tauto, ?_⟩
      have : x :: z :: (W ++ [b, v]) = (x :: z :: W ++ [b]) ++ [v] := by simp
      rw [this, List.getLast?_append]; simp
  have hxv : G'.Adj x v := hqc x (by simp)
  obtain ⟨w, hw⟩ := exists_walk (z :: R) x v (cq.imp fun s t h => hG' s t h) hlast
  have hwp : w.IsPath := by rw [Walk.isPath_def, hw]; exact nq
  have hcyc : (Walk.cons (hG' _ _ hxv).symm w).IsCycle := by
    rw [Walk.cons_isCycle_iff]
    refine ⟨hwp, fun he => ?_⟩
    cases w with
    | nil => simp at hw
    | @cons _ z' _ h w' =>
      rw [Walk.support_cons] at hw
      have hz : z' = z := by
        have h1 : w'.support.head? = some z' := by cases w' <;> simp
        rw [(List.cons.inj hw).2] at h1; simpa using h1.symm
      subst hz
      rw [Walk.edges_cons, List.mem_cons] at he
      rcases he with he | he
      · rw [Sym2.eq_swap, Sym2.congr_right] at he; exact hzv he.symm
      · have h1 := Walk.snd_mem_support_of_mem_edges w' he
        rw [(List.cons.inj hw).2] at h1
        exact (List.nodup_cons.1 nq).1 h1
  refine ⟨v, _, hcyc, fun t ht => ?_, fun heq => hqp ?_⟩
  · rw [Walk.support_cons, hw]; exact List.mem_cons_of_mem _ (gq t ht)
  · have hE : ∀ e, e ∈ (Walk.cons (hG' _ _ hxv).symm w).edges → e ∈ H.edges := fun e he => by
      have : e ∈ {e | e ∈ H.edges} := heq ▸ he
      exact this
    refine unique_state (N := fun x y => s(x, y) ∈ H.edges) hNs hN2 hgv hgb nq hp.1 ?_ hpc sq
      hp.2.2.2 hgq (hp.2.2.1 g hgΓ) ?_ hpe
    · rw [← hw]
      exact (chain_edges w).imp fun s t hst => hE _ (by
        rw [Walk.edges_cons]; exact List.mem_cons_of_mem _ hst)
    · intro t ht
      simp at ht; subst ht
      exact hE _ (by rw [Walk.edges_cons, Sym2.eq_swap]; exact List.mem_cons_self)

/-- **Conjecture 2.2 of the same paper.**  `Gb` is a connected bipartite graph with sides `V` and
`U`, and `H` is a Hamiltonian cycle on `V` (in any graph `K` on `V`, for instance the complete
one).  Then the graph made of `Gb` and the edges of `H` has a cycle through all of `V` whose edge
set is not that of `H`. -/
theorem conjecture_2_2 {U : Type*} [Finite V] [Finite U] [DecidableEq V]
    (Gb : SimpleGraph (V ⊕ U)) (hV : ∀ x y : V, ¬ Gb.Adj (.inl x) (.inl y))
    (_hU : ∀ x y : U, ¬ Gb.Adj (.inr x) (.inr y)) (hconn : Gb.Connected)
    (K : SimpleGraph V) {v : V} (H : K.Walk v v) (hH : H.IsHamiltonianCycle) :
    ∃ (w : V ⊕ U) (C : (Gb ⊔ fromEdgeSet {e | e ∈ H.edges.map (Sym2.map Sum.inl)}).Walk w w),
      C.IsCycle ∧ (∀ x : V, .inl x ∈ C.support) ∧
        {e | e ∈ C.edges} ≠ {e | e ∈ H.edges.map (Sym2.map Sum.inl)} := by
  set G := Gb ⊔ fromEdgeSet {e | e ∈ H.edges.map (Sym2.map (Sum.inl : V → V ⊕ U))} with hG
  -- copy the cycle into `G`
  let φ : K ↪g K.map (Function.Embedding.inl : V ↪ V ⊕ U) := SimpleGraph.Embedding.map _ _
  let H₁ := H.map φ.toHom
  have hE₁ : H₁.edges = H.edges.map (Sym2.map Sum.inl) := Walk.edges_map _ _
  have hS₁ : H₁.support = H.support.map Sum.inl := Walk.support_map _ _
  have hle : ∀ e ∈ H₁.edges, e ∈ G.edgeSet := by
    intro e he
    have hne := (K.map (Function.Embedding.inl : V ↪ V ⊕ U)).not_isDiag_of_mem_edgeSet
      (H₁.edges_subset_edgeSet he)
    rw [hG, edgeSet_sup, edgeSet_fromEdgeSet]
    exact Or.inr ⟨by rw [← hE₁]; exact he, hne⟩
  let H₂ := H₁.transfer G hle
  have hE₂ : H₂.edges = H.edges.map (Sym2.map Sum.inl) := by
    rw [← hE₁]; exact Walk.edges_transfer _ _
  have hC₂ : H₂.IsCycle :=
    ((Walk.isCycle_map_iff_of_injective φ.injective).2 hH.isCycle).transfer _
  have hS₂ : H₂.support = H.support.map Sum.inl := by
    rw [← hS₁]; exact Walk.support_transfer _ _
  have hc : (G.deleteEdges {e | e ∈ H₂.edges}).Connected := by
    refine hconn.mono fun x y hxy => ?_
    rw [deleteEdges_adj]
    refine ⟨Or.inl hxy, fun h => ?_⟩
    rw [Set.mem_ofPred_eq, hE₂, List.mem_map] at h
    obtain ⟨e, -, he⟩ := h
    induction e with
    | _ s t =>
      rw [Sym2.map_mk, Sym2.eq_iff] at he
      rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact hV _ _ hxy
  obtain ⟨w, C, h1, h2, h3⟩ := conjecture_2_1 G (Set.range Sum.inl) H₂ hC₂ (fun x => by
    rw [hS₂, List.mem_map]
    constructor
    · rintro ⟨y, -, rfl⟩; exact ⟨y, rfl⟩
    · rintro ⟨y, rfl⟩; exact ⟨y, hH.mem_support y, rfl⟩) hc
  exact ⟨w, C, h1, fun x => h2 _ ⟨x, rfl⟩, by rwa [hE₂] at h3⟩

end SecondHamiltonian

#print axioms SecondHamiltonian.even_closing
#print axioms SecondHamiltonian.conjecture_2_1
#print axioms SecondHamiltonian.conjecture_2_2
