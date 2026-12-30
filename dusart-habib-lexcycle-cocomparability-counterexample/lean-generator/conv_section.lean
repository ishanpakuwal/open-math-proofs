
namespace CocompLex

/-! ## Converse: the actual LexBFS⁺ output satisfies the criterion -/
section Conv
variable (E : List (ℕ × ℕ))

lemma lexGt_trans : ∀ a b c : List ℕ, lexGt a b = true → lexGt b c = true → lexGt a c = true
  | [], _, _, h, _ => by simp [lexGt] at h
  | _ :: _, [], _, _, h => by simp [lexGt] at h
  | _ :: _, _ :: _, [], _, _ => rfl
  | x :: xs, y :: ys, z :: zs, h1, h2 => by
    simp only [lexGt] at h1 h2 ⊢
    by_cases hxy : x = y
    · subst hxy
      by_cases hxz : x = z
      · subst hxz; simp only [if_true] at h1 h2 ⊢; exact lexGt_trans xs ys zs h1 h2
      · simp only [if_true, if_neg hxz] at h1 h2 ⊢; exact h2
    · simp only [if_neg hxy, decide_eq_true_eq] at h1
      by_cases hyz : y = z
      · subst hyz; simp [if_neg hxy, h1]
      · simp only [if_neg hyz, decide_eq_true_eq] at h2
        rw [if_neg (by omega)]; exact decide_eq_true (by omega)

lemma lexGt_total : ∀ a b : List ℕ, a ≠ b → lexGt a b = true ∨ lexGt b a = true
  | [], [], h => absurd rfl h
  | [], _ :: _, _ => Or.inr rfl
  | _ :: _, [], _ => Or.inl rfl
  | x :: xs, y :: ys, h => by
    simp only [lexGt]
    by_cases hxy : x = y
    · subst hxy
      have : xs ≠ ys := fun e => h (by rw [e])
      simpa using lexGt_total xs ys this
    · rw [if_neg hxy, if_neg (Ne.symm hxy)]
      simp only [decide_eq_true_eq]; omega

lemma beat_trans (σ : List ℕ) (lab : ℕ → List ℕ) (a b c : ℕ) :
    Beat σ lab a b → Beat σ lab b c → Beat σ lab a c := by
  rintro (h1 | ⟨e1, i1⟩) (h2 | ⟨e2, i2⟩)
  · exact Or.inl (lexGt_trans _ _ _ h1 h2)
  · left; rw [← e2]; exact h1
  · left; rw [e1]; exact h2
  · exact Or.inr ⟨e1.trans e2, by omega⟩

lemma beat_total (σ : List ℕ) (hσ : σ.Nodup) (lab : ℕ → List ℕ) (a b : ℕ) (ha : a ∈ σ) (hb : b ∈ σ)
    (hab : a ≠ b) : Beat σ lab a b ∨ Beat σ lab b a := by
  by_cases he : lab a = lab b
  · have : σ.idxOf a ≠ σ.idxOf b := fun h => hab (by
      have := congrArg (fun i => σ[i]?) h
      simpa [List.getElem?_idxOf ha, List.getElem?_idxOf hb] using this)
    rcases Nat.lt_or_gt_of_ne this with h | h
    · exact Or.inr (Or.inr ⟨he.symm, h⟩)
    · exact Or.inl (Or.inr ⟨he, h⟩)
  · rcases lexGt_total _ _ he with h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inr (Or.inl h)

lemma pick_max (σ : List ℕ) (hσ : σ.Nodup) (lab : ℕ → List ℕ) :
    ∀ (l : List ℕ) (m : ℕ), l.Nodup → (∀ x ∈ l, x ∈ σ) → pick σ lab l = some m →
      ∀ u ∈ l, u ≠ m → Beat σ lab m u
  | [], m, _, _, h => by simp [pick] at h
  | v :: vs, m, hnd, hs, h => by
    have hnd' := List.nodup_cons.mp hnd
    simp only [pick] at h
    rcases hp : pick σ lab vs with _ | w
    · rw [hp] at h
      have hvs : vs = [] := by
        by_contra hne; exact pick_none σ lab vs hne hp
      subst hvs; simp at h; subst h
      intro u hu hum; simp at hu; exact absurd hu hum
    · rw [hp] at h
      have hw := pick_mem σ lab vs w hp
      have ih := pick_max σ hσ lab vs w hnd'.2 (fun x hx => hs x (by simp [hx])) hp
      have hvw : v ≠ w := fun e => hnd'.1 (e ▸ hw)
      have hwv : Beat σ lab w v → ∀ u ∈ v :: vs, u ≠ w → Beat σ lab w u := by
        intro hb u hu huw
        rcases List.mem_cons.mp hu with rfl | hu
        · exact hb
        · exact ih u hu huw
      have hvw' : Beat σ lab v w → ∀ u ∈ v :: vs, u ≠ v → Beat σ lab v u := by
        intro hb u hu huv
        rcases List.mem_cons.mp hu with rfl | hu
        · exact absurd rfl huv
        · by_cases huw : u = w
          · subst huw; exact hb
          · exact beat_trans σ lab _ _ _ hb (ih u hu huw)
      simp only at h
      split_ifs at h with h1 h2 h3 <;> simp only [Option.some.injEq] at h <;> subst h
      · exact hvw' (Or.inl h1)
      · exact hwv (Or.inl h2)
      · have he : lab v = lab w := by
          by_contra hne
          rcases lexGt_total _ _ hne with h | h
          · exact h1 (by simpa using h)
          · exact h2 (by simpa using h)
        exact hvw' (Or.inr ⟨he, h3⟩)
      · have he : lab w = lab v := by
          by_contra hne
          rcases lexGt_total _ _ hne with h | h
          · exact h2 (by simpa using h)
          · exact h1 (by simpa using h)
        rcases beat_total σ hσ lab w v (hs w (by simp [hw])) (hs v (by simp)) hvw.symm with hb | hb
        · exact hwv hb
        · rcases hb with hb | ⟨_, hi⟩
          · exact absurd hb (by simpa using h1)
          · exact absurd hi h3

lemma run_crit (n : ℕ) (σ : List ℕ) (hσ : σ.Nodup) :
    ∀ f (rem : List ℕ) (lab : ℕ → List ℕ) (acc : List ℕ), rem.length = f → rem.Nodup →
      (∀ x ∈ rem, x ∈ σ) → (∀ x ∈ rem, x ∉ acc) →
      (∀ u ∈ rem, lab u = labAux E acc.reverse n u) → acc.length + f = n →
      ∃ rest, run E σ f rem lab acc = acc.reverse ++ rest ∧ rest.Perm rem ∧
        ∀ t (ht : t < rest.length), ∀ u ∈ rest.drop (t + 1),
          Beat σ (labAux E (acc.reverse ++ rest.take t) n) rest[t] u
  | 0, rem, lab, acc, hl, _, _, _, _, _ => by
    have : rem = [] := List.eq_nil_of_length_eq_zero hl
    subst this
    exact ⟨[], by simp [run], List.Perm.refl _, fun t ht => by simp at ht⟩
  | f + 1, rem, lab, acc, hl, hnd, hs, hdis, hlab, hn => by
    have hne : rem ≠ [] := by rintro rfl; simp at hl
    obtain ⟨m, hp⟩ := Option.ne_none_iff_exists'.mp (pick_none σ lab rem hne)
    have hm := pick_mem σ lab rem m hp
    have hmax := pick_max σ hσ lab rem m hnd hs hp
    obtain ⟨rest, hrun, hperm, hcrit⟩ := run_crit n σ hσ f (rem.erase m)
      (relabel E m rem lab (f + 1)) (m :: acc)
      (by rw [List.length_erase_of_mem hm]; omega) (hnd.erase m)
      (fun x hx => hs x (List.mem_of_mem_erase hx))
      (by
        intro x hx
        rw [List.Nodup.mem_erase_iff hnd] at hx
        simp only [List.mem_cons, not_or]
        exact ⟨hx.1, hdis x hx.2⟩)
      (by
        intro u hu
        rw [List.Nodup.mem_erase_iff hnd] at hu
        simp only [relabel, List.reverse_cons]
        rw [labAux_append E _ n _ _ (by simp; omega), ← hlab u hu.2]
        have hc : rem.contains u = true := by simpa using hu.2
        by_cases ha : adj E m u = true
        · simp [ha, hu.1, hu.2]; omega
        · simp [ha])
      (by simp; omega)
    refine ⟨m :: rest, ?_, ?_, ?_⟩
    · simp only [run, hp, hrun, List.reverse_cons, List.append_assoc, List.singleton_append]
    · exact (hperm.cons m).trans (List.perm_cons_erase hm).symm
    · intro t ht u hu
      cases t with
      | zero =>
        simp only [List.drop_succ_cons, List.drop_zero] at hu
        have hu' := hperm.subset hu
        rw [List.Nodup.mem_erase_iff hnd] at hu'
        have hb := hmax u hu'.2 hu'.1
        simp only [List.take_zero, List.append_nil, List.getElem_cons_zero]
        unfold Beat at hb ⊢
        rw [← hlab u hu'.2, ← hlab m hm]; exact hb
      | succ t =>
        simp only [List.drop_succ_cons] at hu
        have e : acc.reverse ++ (m :: rest).take (t + 1) = (m :: acc).reverse ++ rest.take t := by
          simp
        rw [e]
        simp only [List.getElem_cons_succ]
        exact hcrit t (by simp at ht; omega) u hu

theorem lexPlus_crit (n : ℕ) (σ : List ℕ) (hσ : σ.Nodup) (hσn : ∀ x < n, x ∈ σ) :
    (lexPlus E n σ).Perm (List.range n) ∧ Crit E n σ (lexPlus E n σ) := by
  obtain ⟨rest, hrun, hperm, hcrit⟩ := run_crit E n σ hσ n (List.range n) (fun _ => []) []
    (by simp) List.nodup_range (fun x hx => hσn x (by simpa using hx)) (by simp)
    (by intro u _; simp [labAux]) (by simp)
  have h : lexPlus E n σ = rest := by unfold lexPlus; rw [hrun]; simp
  rw [h]
  refine ⟨hperm, ?_⟩
  intro t ht u hu
  have := hcrit t ht u hu
  simpa using this

/-! ### Stamp-free, index-free criterion -/

def BeatS (σ V : List ℕ) (a c : ℕ) : Prop :=
  (∃ d, sepF E V a c = some d ∧ adj E d a = true) ∨ (sepF E V a c = none ∧ σ.idxOf c < σ.idxOf a)

def CritL (σ τ : List ℕ) : Prop :=
  ∀ A x B, τ = A ++ x :: B → ∀ u ∈ B, BeatS E σ A x u

lemma sepF_comm (V : List ℕ) (a c : ℕ) : sepF E V a c = sepF E V c a := by
  unfold sepF; congr 1; funext d; exact bne_comm

lemma crit_to_critL (n : ℕ) (σ τ : List ℕ) (hl : τ.length ≤ n) (hC : Crit E n σ τ) :
    CritL E σ τ := by
  intro A x B hτ u hu
  have ht : A.length < τ.length := by rw [hτ]; simp
  have h1 : τ.take A.length = A := by rw [hτ]; simp
  have h2 : τ[A.length] = x := by simp [hτ]
  have h3 : u ∈ τ.drop (A.length + 1) := by rw [hτ]; simpa using hu
  have hb := hC A.length ht u h3
  rw [h1, h2] at hb
  have hc := lab_cmp E A n x u (by have : A.length ≤ τ.length := ht.le; omega)
  rcases hb with hb | ⟨he, hi⟩
  · exact Or.inl (hc.1.mp hb)
  · exact Or.inr ⟨hc.2.mp he, hi⟩

lemma beatS_asymm (σ V : List ℕ) (a c : ℕ) (h1 : BeatS E σ V a c) (h2 : BeatS E σ V c a) : False := by
  rw [BeatS, sepF_comm E V a c] at h1
  rcases h1 with ⟨d, hd, hda⟩ | ⟨hn, hi⟩ <;> rcases h2 with ⟨d', hd', hdc⟩ | ⟨hn', hi'⟩
  · rw [hd] at hd'; cases hd'
    have := List.find?_some hd
    rw [hda, hdc] at this; simp at this
  · rw [hd] at hn'; cases hn'
  · rw [hn] at hd'; cases hd'
  · omega

lemma critL_unique (σ : List ℕ) : ∀ (r1 P r2 : List ℕ), CritL E σ (P ++ r1) → CritL E σ (P ++ r2) →
    r1.Perm r2 → r1 = r2
  | [], P, r2, _, _, hp => (List.Perm.nil_eq hp)
  | x :: s1, P, r2, h1, h2, hp => by
    cases r2 with
    | nil => exact absurd hp.length_eq (by simp)
    | cons y s2 =>
      by_cases hxy : x = y
      · subst hxy
        have := critL_unique σ s1 (P ++ [x]) s2 (by simpa using h1) (by simpa using h2)
          (List.Perm.cons_inv hp)
        rw [this]
      · have hy : y ∈ s1 := by
          have := hp.symm.subset (List.mem_cons_self (a := y) (l := s2))
          rcases List.mem_cons.mp this with h | h
          · exact absurd h.symm hxy
          · exact h
        have hx : x ∈ s2 := by
          have := hp.subset (List.mem_cons_self (a := x) (l := s1))
          rcases List.mem_cons.mp this with h | h
          · exact absurd h hxy
          · exact h
        exact (beatS_asymm E σ P x y (h1 P x s1 rfl y hy) (h2 P y s2 rfl x hx)).elim

/-! ### Restriction to a module -/

lemma sepF_filter (p : ℕ → Bool) (a c : ℕ) (hmod : ∀ d, p d = false → adj E d a = adj E d c) :
    ∀ V : List ℕ, sepF E (V.filter p) a c = sepF E V a c
  | [] => rfl
  | d :: V => by
    have ih := sepF_filter p a c hmod V
    unfold sepF at ih ⊢
    cases hp : p d
    · simp only [List.filter_cons, hp, Bool.false_eq_true, if_false, List.find?_cons, hmod d hp,
        bne_self_eq_false]
      exact ih
    · simp only [List.filter_cons, hp, if_true, List.find?_cons]
      rw [ih]

lemma idxOf_filter_lt (p : ℕ → Bool) :
    ∀ (σ : List ℕ) (a c : ℕ), a ∈ σ → c ∈ σ → p a = true → p c = true →
      ((σ.filter p).idxOf c < (σ.filter p).idxOf a ↔ σ.idxOf c < σ.idxOf a)
  | [], a, _, ha, _, _, _ => by simp at ha
  | y :: l, a, c, ha, hc, hpa, hpc => by
    by_cases hya : y = a
    · subst hya
      simp [List.filter_cons, hpa, List.idxOf_cons]
    · by_cases hyc : y = c
      · subst hyc
        simp [List.filter_cons, hpc, List.idxOf_cons, hya]
      · have ha' : a ∈ l := by simpa [Ne.symm hya] using ha
        have hc' : c ∈ l := by simpa [Ne.symm hyc] using hc
        have ih := idxOf_filter_lt p l a c ha' hc' hpa hpc
        cases hp : p y
        · simp [List.filter_cons, hp, List.idxOf_cons, hya, hyc, ih]
        · simp [List.filter_cons, hp, List.idxOf_cons, hya, hyc, ih]

lemma critL_filter (p : ℕ → Bool) (σ τ : List ℕ)
    (hmod : ∀ d, p d = false → ∀ a c, p a = true → p c = true → adj E d a = adj E d c)
    (hτσ : ∀ x ∈ τ, x ∈ σ) (h : CritL E σ τ) : CritL E (σ.filter p) (τ.filter p) := by
  intro A' x B' hτ u hu
  obtain ⟨l1, l2, rfl, hl1, hl2⟩ := List.filter_eq_append_iff.mp hτ
  obtain ⟨m1, m2, rfl, hm1, hpx, hm2⟩ := List.filter_eq_cons_iff.mp hl2
  have hu' : u ∈ m2 := by rw [← hm2] at hu; exact (List.mem_filter.mp hu).1
  have hpu : p u = true := by rw [← hm2] at hu; exact (List.mem_filter.mp hu).2
  have hb := h (l1 ++ m1) x m2 (by simp) u hu'
  have hA : A' = (l1 ++ m1).filter p := by
    rw [List.filter_append, hl1, List.filter_eq_nil_iff.mpr (by simpa using hm1)]; simp
  rw [hA]
  unfold BeatS at hb ⊢
  rw [sepF_filter E p x u (fun d hd => hmod d hd x u hpx hpu)]
  rw [idxOf_filter_lt p σ x u (hτσ x (by simp)) (hτσ u (by simp [hu'])) hpx hpu]
  exact hb

/-! ### Relabelling -/

lemma sepF_map (E' : List (ℕ × ℕ)) (φ : ℕ → ℕ) (hφ : Function.Injective φ) (a c : ℕ) :
    ∀ V : List ℕ, (∀ d ∈ V, adj E (φ d) (φ a) = adj E' d a ∧ adj E (φ d) (φ c) = adj E' d c) →
      sepF E (V.map φ) (φ a) (φ c) = (sepF E' V a c).map φ
  | [], _ => rfl
  | d :: V, h => by
    have ih := sepF_map E' φ hφ a c V (fun d hd => h d (by simp [hd]))
    unfold sepF at ih ⊢
    obtain ⟨h1, h2⟩ := h d (by simp)
    simp only [List.map_cons, List.find?_cons, h1, h2]
    split <;> simp_all

lemma idxOf_map_inj (φ : ℕ → ℕ) (hφ : Function.Injective φ) (a : ℕ) :
    ∀ σ : List ℕ, (σ.map φ).idxOf (φ a) = σ.idxOf a
  | [] => rfl
  | y :: l => by
    simp only [List.map_cons, List.idxOf_cons, idxOf_map_inj φ hφ a l]
    by_cases h : y = a
    · simp [h]
    · have : φ y ≠ φ a := fun e => h (hφ e)
      simp [h, this]

lemma critL_map (E' : List (ℕ × ℕ)) (φ : ℕ → ℕ) (hφ : Function.Injective φ) (σ τ : List ℕ)
    (hadj : ∀ x ∈ τ, ∀ y ∈ τ, adj E (φ x) (φ y) = adj E' x y) (h : CritL E' σ τ) :
    CritL E (σ.map φ) (τ.map φ) := by
  intro A x B hτ u hu
  obtain ⟨l1, l2, rfl, hl1, hl2⟩ := List.map_eq_append_iff.mp hτ
  obtain ⟨x0, B0, rfl, rfl, rfl⟩ := List.map_eq_cons_iff.mp hl2
  obtain ⟨u0, hu0, rfl⟩ := List.mem_map.mp hu
  subst hl1
  have hb := h l1 x0 B0 rfl u0 hu0
  have hmem : ∀ d ∈ l1, d ∈ l1 ++ x0 :: B0 := fun d hd => by simp [hd]
  have hx0 : x0 ∈ l1 ++ x0 :: B0 := by simp
  have hu0' : u0 ∈ l1 ++ x0 :: B0 := by simp [hu0]
  unfold BeatS at hb ⊢
  rw [sepF_map E E' φ hφ x0 u0 l1 (fun d hd => ⟨hadj d (hmem d hd) x0 hx0, hadj d (hmem d hd) u0 hu0'⟩),
    idxOf_map_inj φ hφ, idxOf_map_inj φ hφ]
  rcases hb with ⟨d, hd, hda⟩ | ⟨hn, hi⟩
  · left; refine ⟨φ d, by rw [hd]; rfl, ?_⟩
    have hdl : d ∈ l1 := by
      have := List.mem_of_find?_eq_some hd; exact this
    rw [hadj d (hmem d hdl) x0 hx0]; exact hda
  · right; rw [hn]; exact ⟨rfl, hi⟩

/-! ### Module transfer -/

/-- If the vertices `b, …, b+n'-1` form a module of the graph `E` on `{0,…,n-1}`, and that module
with the shift `v ↦ v + b` is a copy of the graph `E'` on `{0,…,n'-1}`, then one LexBFS⁺ step
commutes with restricting to the module. -/
theorem transfer (E' : List (ℕ × ℕ)) (n n' b : ℕ) (σ σ' : List ℕ) (hbn : b + n' ≤ n)
    (hσ : σ.Perm (List.range n)) (hσ' : σ'.Perm (List.range n'))
    (hadj : ∀ v < n', ∀ w < n', adj E (v + b) (w + b) = adj E' v w)
    (hmod : ∀ d, ¬ (b ≤ d ∧ d < b + n') → ∀ a c, b ≤ a → a < b + n' → b ≤ c → c < b + n' →
      adj E d a = adj E d c)
    (hf : σ.filter (fun v => decide (b ≤ v ∧ v < b + n')) = σ'.map (· + b)) :
    (lexPlus E n σ).filter (fun v => decide (b ≤ v ∧ v < b + n')) = (lexPlus E' n' σ').map (· + b) := by
  set p : ℕ → Bool := fun v => decide (b ≤ v ∧ v < b + n') with hp
  have hφ : Function.Injective (· + b : ℕ → ℕ) := fun x y h => by simpa using h
  have hσnd := hσ.nodup_iff.mpr List.nodup_range
  have hσ'nd := hσ'.nodup_iff.mpr List.nodup_range
  obtain ⟨hτ, hC⟩ := lexPlus_crit E n σ hσnd (fun x hx => hσ.symm.subset (by simpa using hx))
  obtain ⟨hτ', hC'⟩ := lexPlus_crit E' n' σ' hσ'nd (fun x hx => hσ'.symm.subset (by simpa using hx))
  set τ := lexPlus E n σ
  set τ' := lexPlus E' n' σ'
  have hL := crit_to_critL E n σ τ (by rw [hτ.length_eq]; simp) hC
  have hL' := crit_to_critL E' n' σ' τ' (by rw [hτ'.length_eq]; simp) hC'
  have h1 := critL_filter E p σ τ
    (fun d hd a c ha hc => hmod d (by simpa [hp] using hd) a c
      (by simp [hp] at ha; omega) (by simp [hp] at ha; omega)
      (by simp [hp] at hc; omega) (by simp [hp] at hc; omega))
    (fun x hx => hσ.symm.subset (by simpa using hτ.subset hx)) hL
  have h2 := critL_map E E' (· + b) hφ σ' τ'
    (fun x hx y hy => hadj x (by simpa using hτ'.subset hx) y (by simpa using hτ'.subset hy)) hL'
  rw [hf] at h1
  apply critL_unique E (σ'.map (· + b)) _ [] _ (by simpa using h1) (by simpa using h2)
  rw [List.perm_ext_iff_of_nodup ((hτ.nodup_iff.mpr List.nodup_range).filter _)
    ((hτ'.nodup_iff.mpr List.nodup_range).map hφ)]
  intro x
  simp only [List.mem_filter, List.mem_map, hp, decide_eq_true_eq]
  constructor
  · rintro ⟨hx, h1, h2⟩
    exact ⟨x - b, hτ'.symm.subset (by simp; omega), by omega⟩
  · rintro ⟨y, hy, rfl⟩
    have := hτ'.subset hy; simp at this
    exact ⟨hτ.symm.subset (by simp; omega), by omega, by omega⟩

/-- Iterated form. -/
theorem transfer_iter (E' : List (ℕ × ℕ)) (n n' b : ℕ) (σ σ' : List ℕ) (hbn : b + n' ≤ n)
    (hσ : σ.Perm (List.range n)) (hσ' : σ'.Perm (List.range n'))
    (hadj : ∀ v < n', ∀ w < n', adj E (v + b) (w + b) = adj E' v w)
    (hmod : ∀ d, ¬ (b ≤ d ∧ d < b + n') → ∀ a c, b ≤ a → a < b + n' → b ≤ c → c < b + n' →
      adj E d a = adj E d c)
    (hf : σ.filter (fun v => decide (b ≤ v ∧ v < b + n')) = σ'.map (· + b)) :
    ∀ j, ((lexPlus E n)^[j] σ).filter (fun v => decide (b ≤ v ∧ v < b + n'))
      = ((lexPlus E' n')^[j] σ').map (· + b) ∧ ((lexPlus E n)^[j] σ).Perm (List.range n)
      ∧ ((lexPlus E' n')^[j] σ').Perm (List.range n')
  | 0 => ⟨hf, hσ, hσ'⟩
  | j + 1 => by
    obtain ⟨h1, h2, h3⟩ := transfer_iter E' n n' b σ σ' hbn hσ hσ' hadj hmod hf j
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    refine ⟨transfer E E' n n' b _ _ hbn h2 h3 hadj hmod h1, ?_, ?_⟩
    · exact (lexPlus_crit E n _ (h2.nodup_iff.mpr List.nodup_range)
        (fun x hx => h2.symm.subset (by simpa using hx))).1
    · exact (lexPlus_crit E' n' _ (h3.nodup_iff.mpr List.nodup_range)
        (fun x hx => h3.symm.subset (by simpa using hx))).1

end Conv

end CocompLex
