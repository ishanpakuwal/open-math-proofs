import TB.F

/-! # The hyperoctahedral group as sign-symmetric permutations of `±[n]`

Reflections, simple reflections, Coxeter length, (cover) inversions and parabolic quotients,
following Sections 3 and 4 of Fang–Mühle–Novelli. A permutation of `±[n]` is extended to `ℤ` by
the identity outside `±[n]`. -/

namespace TB

open Classical

/-- `x ∈ ±[n]` -/
def inR (n : ℕ) (x : ℤ) : Prop := x ≠ 0 ∧ -(n:ℤ) ≤ x ∧ x ≤ n

instance (n : ℕ) : DecidablePred (inR n) := fun x => by unfold inR; infer_instance

/-- the sign-symmetric permutation exchanging the values `x` and `y` (and `-x` and `-y`) -/
def swapv (x y : ℤ) (z : ℤ) : ℤ :=
  if z = x then y else if z = y then x else if z = -x then -y else if z = -y then -x else z

/-- sign-symmetric permutations of `±[n]`, extended by the identity -/
structure SPf (n : ℕ) (P : ℤ → ℤ) : Prop where
  maps : ∀ i, inR n i → inR n (P i)
  inj : ∀ i j, inR n i → inR n j → P i = P j → i = j
  odd : ∀ i, P (-i) = - P i
  out : ∀ i, ¬ inR n i → P i = i

theorem SPf.surj {n : ℕ} {P : ℤ → ℤ} (h : SPf n P) {x : ℤ} (hx : inR n x) :
    ∃ i, inR n i ∧ P i = x := by
  let R := (Finset.Icc (-(n:ℤ)) n).filter (fun i => i ≠ 0)
  have hR : ∀ i, i ∈ R ↔ inR n i := fun i => by
    simp only [R, Finset.mem_filter, Finset.mem_Icc, inR]; tauto
  have := Finset.surj_on_of_inj_on_of_card_le (s := R) (t := R) (fun i _ => P i)
    (fun i hi => (hR _).mpr (h.maps i ((hR i).mp hi)))
    (fun i j hi hj hij => h.inj i j ((hR i).mp hi) ((hR j).mp hj) hij) le_rfl x ((hR x).mpr hx)
  obtain ⟨i, hi, he⟩ := this
  exact ⟨i, (hR i).mp hi, he.symm⟩

theorem swapv_inR {n : ℕ} {x y z : ℤ} (hx : inR n x) (hy : inR n y) (hz : inR n z) :
    inR n (swapv x y z) := by
  unfold swapv inR at *; split_ifs <;> omega

theorem swapv_odd (x y z : ℤ) (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x ≠ y) :
    swapv x y (-z) = - swapv x y z := by
  unfold swapv; split_ifs <;> omega

theorem swapv_out {n : ℕ} {x y z : ℤ} (hx : inR n x) (hy : inR n y) (hz : ¬ inR n z) :
    swapv x y z = z := by
  unfold swapv inR at *; split_ifs <;> omega

theorem swapv_invol {x y : ℤ} (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x ≠ y) (z : ℤ) :
    swapv x y (swapv x y z) = z := by
  unfold swapv; split_ifs <;> omega

theorem SPf.comp {n : ℕ} {P R : ℤ → ℤ} (hP : SPf n P) (hR : SPf n R) : SPf n (P ∘ R) where
  maps i hi := hP.maps _ (hR.maps i hi)
  inj i j hi hj h := hR.inj i j hi hj (hP.inj _ _ (hR.maps i hi) (hR.maps j hj) h)
  odd i := by simp [Function.comp, hR.odd, hP.odd]
  out i hi := by simp [Function.comp, hR.out i hi, hP.out i hi]

theorem SPf.swap {n : ℕ} {x y : ℤ} (hx : inR n x) (hy : inR n y) (hxy : x ≠ y) :
    SPf n (swapv x y) where
  maps i hi := swapv_inR hx hy hi
  inj i j hi hj h := by
    have := congrArg (swapv x y) h
    rwa [swapv_invol hx.1 hy.1 hxy, swapv_invol hx.1 hy.1 hxy] at this
  odd i := swapv_odd x y i hx.1 hy.1 hxy
  out i hi := swapv_out hx hy hi

theorem SPf.id (n : ℕ) : SPf n id where
  maps i hi := hi
  inj i j _ _ h := h
  odd i := rfl
  out i _ := rfl

theorem SPf.ext {n : ℕ} {P R : ℤ → ℤ} (hP : SPf n P) (hR : SPf n R)
    (h : ∀ i, inR n i → P i = R i) : P = R := by
  funext i
  by_cases hi : inR n i
  · exact h i hi
  · rw [hP.out i hi, hR.out i hi]

/-! ## The inversion count -/

/-- pairs of positions `i < j` in `±[n]` with `i + j ≥ 0`: one for each reflection -/
def Dp (n : ℕ) : Finset (ℤ × ℤ) :=
  ((Finset.Icc (-(n:ℤ)) n) ×ˢ (Finset.Icc (-(n:ℤ)) n)).filter
    (fun d => d.1 ≠ 0 ∧ d.2 ≠ 0 ∧ d.1 < d.2 ∧ 0 ≤ d.1 + d.2)

/-- the number of inversions -/
noncomputable def Q (n : ℕ) (P : ℤ → ℤ) : ℕ := ((Dp n).filter (fun d => P d.2 < P d.1)).card

theorem mem_Dp {n : ℕ} {d : ℤ × ℤ} :
    d ∈ Dp n ↔ inR n d.1 ∧ inR n d.2 ∧ d.1 < d.2 ∧ 0 ≤ d.1 + d.2 := by
  simp only [Dp, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, inR]; omega

/-- the values `a` with `a` and `a⁺` exchanged by a simple reflection acting on the left -/
def Aset (n : ℕ) (a : ℤ) : Prop := a = -1 ∨ (1 ≤ a ∧ a + 1 ≤ n)

theorem swap_order {a x y : ℤ} (ha : a = -1 ∨ 1 ≤ a) (hx : x ≠ 0) (hy : y ≠ 0)
    (h1 : ¬ ((x = a ∧ y = succ a) ∨ (x = succ a ∧ y = a)))
    (h2 : ¬ ((x = -a ∧ y = -succ a) ∨ (x = -succ a ∧ y = -a))) :
    (swapv a (succ a) y < swapv a (succ a) x ↔ y < x) := by
  have hE : (a = -1 ∧ succ a = 1) ∨ (1 ≤ a ∧ succ a = a + 1) := by
    unfold succ; split_ifs <;> omega
  generalize succ a = e at *
  unfold swapv; split_ifs <;> omega

theorem flipL {n : ℕ} {P : ℤ → ℤ} (hP : SPf n P) {a p q : ℤ} (ha : Aset n a)
    (hp : inR n p) (hq : inR n q) (hpa : P p = a) (hqa : P q = succ a) :
    Q n (swapv a (succ a) ∘ P) + (if q < p then 1 else 0) =
      Q n P + (if p < q then 1 else 0) := by
  have hpq : p ≠ q := by
    intro h; subst h; rw [hpa] at hqa; unfold succ at hqa; split_ifs at hqa <;> omega
  have hsum : p + q = 0 → a = -1 := by
    intro h
    have : P q = - P p := by rw [show q = -p by omega, hP.odd]
    rw [hpa, hqa] at this; unfold succ at this; unfold Aset at ha; split_ifs at this <;> omega
  let d0 : ℤ × ℤ := if 0 ≤ p + q then (min p q, max p q) else (min (-p) (-q), max (-p) (-q))
  have hd0 : d0 ∈ Dp n := by
    rw [mem_Dp]; unfold inR at hp hq
    simp only [d0]; split_ifs <;> simp only [inR] <;> omega
  have hA : a = -1 ∨ 1 ≤ a := by unfold Aset at ha; omega
  have hsa : ∀ x, x ≠ 0 → swapv a (succ a) x ≠ 0 := by
    intro x hx; unfold swapv succ; split_ifs <;> omega
  have key : ∀ d ∈ (Dp n).erase d0,
      (swapv a (succ a) (P d.2) < swapv a (succ a) (P d.1) ↔ P d.2 < P d.1) := by
    intro d hd
    rw [Finset.mem_erase, mem_Dp] at hd
    obtain ⟨hne, h1, h2, h3, h4⟩ := hd
    have hP1 := (hP.maps _ h1).1
    have hP2 := (hP.maps _ h2).1
    apply swap_order hA hP1 hP2
    · rintro (⟨e1, e2⟩ | ⟨e1, e2⟩)
      · have := hP.inj _ _ h1 hp (e1.trans hpa.symm)
        have := hP.inj _ _ h2 hq (e2.trans hqa.symm)
        apply hne; simp only [d0]; split_ifs <;> (ext <;> simp <;> omega)
      · have := hP.inj _ _ h1 hq (e1.trans hqa.symm)
        have := hP.inj _ _ h2 hp (e2.trans hpa.symm)
        apply hne; simp only [d0]; split_ifs <;> (ext <;> simp <;> omega)
    · have hnp : inR n (-p) := by unfold inR at hp ⊢; omega
      have hnq : inR n (-q) := by unfold inR at hq ⊢; omega
      rintro (⟨e1, e2⟩ | ⟨e1, e2⟩)
      · have := hP.inj _ _ h1 hnp (by rw [e1, hP.odd, hpa])
        have := hP.inj _ _ h2 hnq (by rw [e2, hP.odd, hqa])
        apply hne; simp only [d0]; split_ifs <;> (ext <;> simp <;> omega)
      · have := hP.inj _ _ h1 hnq (by rw [e1, hP.odd, hqa])
        have := hP.inj _ _ h2 hnp (by rw [e2, hP.odd, hpa])
        apply hne; simp only [d0]; split_ifs <;> (ext <;> simp <;> omega)
  have hE : (a = -1 ∧ succ a = 1) ∨ (1 ≤ a ∧ succ a = a + 1) := by
    unfold succ; split_ifs <;> omega
  have hnpa : P (-p) = -a := by rw [hP.odd, hpa]
  have hnqa : P (-q) = -succ a := by rw [hP.odd, hqa]
  have hv1 : (P d0.2 < P d0.1 ↔ q < p) := by
    simp only [d0]
    rcases lt_or_gt_of_ne hpq with h | h
    · split_ifs
      · rw [min_eq_left h.le, max_eq_right h.le, hpa, hqa]; omega
      · rw [min_eq_right (by omega), max_eq_left (by omega), hnpa, hnqa]; omega
    · split_ifs
      · rw [min_eq_right h.le, max_eq_left h.le, hpa, hqa]; omega
      · rw [min_eq_left (by omega), max_eq_right (by omega), hnpa, hnqa]; omega
  have hv2 : (swapv a (succ a) (P d0.2) < swapv a (succ a) (P d0.1) ↔ p < q) := by
    simp only [d0]
    rcases lt_or_gt_of_ne hpq with h | h
    · split_ifs
      · rw [min_eq_left h.le, max_eq_right h.le, hpa, hqa]
        generalize succ a = e at *; unfold swapv; split_ifs <;> omega
      · rw [min_eq_right (by omega), max_eq_left (by omega), hnpa, hnqa]
        generalize succ a = e at *; unfold swapv; split_ifs <;> omega
    · split_ifs
      · rw [min_eq_right h.le, max_eq_left h.le, hpa, hqa]
        generalize succ a = e at *; unfold swapv; split_ifs <;> omega
      · rw [min_eq_left (by omega), max_eq_right (by omega), hnpa, hnqa]
        generalize succ a = e at *; unfold swapv; split_ifs <;> omega
  unfold Q
  rw [Finset.card_filter, Finset.card_filter, ← Finset.add_sum_erase _ _ hd0,
    ← Finset.add_sum_erase _ _ hd0]
  have hrest : ∑ x ∈ (Dp n).erase d0,
      (if (swapv a (succ a) ∘ P) x.2 < (swapv a (succ a) ∘ P) x.1 then 1 else 0) =
      ∑ x ∈ (Dp n).erase d0, (if P x.2 < P x.1 then 1 else 0) := by
    apply Finset.sum_congr rfl; intro d hd
    simp only [Function.comp, key d hd]
  rw [hrest]
  simp only [Function.comp, hv1, hv2]
  split_ifs <;> omega

/-! ## No descent means identity -/

theorem pos_exists {n : ℕ} {P : ℤ → ℤ} (hP : SPf n P) (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k ≤ n) :
    ∃ i, inR n i ∧ P i = k := hP.surj (by unfold inR; omega)

theorem no_descent_id {n : ℕ} {P : ℤ → ℤ} (hP : SPf n P) (hn : 1 ≤ n)
    (h : ∀ a p q, Aset n a → inR n p → inR n q → P p = a → P q = succ a → p < q) : P = id := by
  choose! pos hpos using pos_exists hP
  have h1 : 0 < pos 1 := by
    obtain ⟨hr, he⟩ := hpos 1 le_rfl hn
    have hr' : inR n (-pos 1) := by unfold inR at hr ⊢; omega
    have := h (-1) (-pos 1) (pos 1) (Or.inl rfl) hr' hr (by rw [hP.odd, he]; simp) (by rw [he]; rfl)
    omega
  have hinc : ∀ k : ℕ, 1 ≤ k → k + 1 ≤ n → pos k < pos (k + 1) := by
    intro k hk hk'
    obtain ⟨hr, he⟩ := hpos k hk (by omega)
    obtain ⟨hr', he'⟩ := hpos (k+1) (by omega) hk'
    exact h k (pos k) (pos (k+1)) (Or.inr ⟨by omega, by omega⟩) hr hr' he
      (by rw [he']; unfold succ; rw [if_neg (by omega)]; push_cast; ring)
  have hge : ∀ k : ℕ, 1 ≤ k → k ≤ n → (k:ℤ) ≤ pos k := by
    intro k hk hkn
    induction k with
    | zero => omega
    | succ k ih =>
      rcases Nat.eq_zero_or_pos k with h0 | h0
      · subst h0; simp; omega
      · have := hinc k h0 hkn; have := ih h0 (by omega); push_cast; omega
  have hle : ∀ j : ℕ, j + 1 ≤ n → pos (n - j) ≤ ((n - j : ℕ) : ℤ) := by
    intro j
    induction j with
    | zero => intro _; have := (hpos n hn le_rfl).1; unfold inR at this; simpa using this.2.2
    | succ j ih =>
      intro hj
      have := hinc (n - (j+1)) (by omega) (by omega)
      rw [show n - (j + 1) + 1 = n - j by omega] at this
      have := ih (by omega)
      push_cast [show j + 1 ≤ n by omega, show j ≤ n by omega] at *
      omega
  have hfix : ∀ k : ℕ, 1 ≤ k → k ≤ n → P k = k := by
    intro k hk hkn
    have e : pos k = k := by
      have := hle (n - k) (by omega); rw [show n - (n - k) = k by omega] at this
      have := hge k hk hkn; omega
    have := (hpos k hk hkn).2; rwa [e] at this
  funext i
  by_cases hi : inR n i
  · unfold inR at hi
    rcases lt_or_gt_of_ne hi.1 with h' | h'
    · have := hfix (-i).toNat (by omega) (by omega)
      rw [show (((-i).toNat : ℕ) : ℤ) = -i by omega, hP.odd] at this
      simp only [id]; omega
    · have := hfix i.toNat (by omega) (by omega)
      rw [show ((i.toNat : ℕ) : ℤ) = i by omega] at this
      simpa using this
  · exact hP.out i hi

/-! ## Simple reflections, words and length -/

/-- `[[i]]`: exchanges `i` and `-i` -/
def br (i : ℤ) : ℤ → ℤ := swapv i (-i)

/-- the simple reflections `s₀ = [[1]]`, `sᵢ = ((i i+1))` -/
def Sset (n : ℕ) : Set (ℤ → ℤ) :=
  {s | s = br 1 ∨ ∃ i : ℤ, 1 ≤ i ∧ i + 1 ≤ n ∧ s = swapv i (i + 1)}

/-- the reflections of Note 4.1: `[[i]]`, `((i j))` and `((-j i))` for `0 < i < j ≤ n` -/
def Tset (n : ℕ) : Set (ℤ → ℤ) :=
  {t | (∃ i : ℤ, 1 ≤ i ∧ i ≤ n ∧ t = br i) ∨
    (∃ i j : ℤ, 1 ≤ i ∧ i < j ∧ j ≤ n ∧ t = swapv i j) ∨
    (∃ i j : ℤ, 1 ≤ i ∧ i < j ∧ j ≤ n ∧ t = swapv (-j) i)}

def wprod (l : List (ℤ → ℤ)) : ℤ → ℤ := l.foldr (· ∘ ·) id

/-- Coxeter length: the length of a shortest word in the simple reflections -/
noncomputable def len (n : ℕ) (P : ℤ → ℤ) : ℕ :=
  sInf {k | ∃ l : List (ℤ → ℤ), l.length = k ∧ (∀ s ∈ l, s ∈ Sset n) ∧ wprod l = P}

theorem swapv_comm (x y : ℤ) : swapv x y = swapv y x := by
  funext z; unfold swapv; split_ifs <;> omega

theorem swapv_neg {x y : ℤ} (hx : x ≠ 0) (hy : y ≠ 0) : swapv x y = swapv (-x) (-y) := by
  funext z; unfold swapv; split_ifs <;> omega

theorem Sset_iff {n : ℕ} {s : ℤ → ℤ} : s ∈ Sset n ↔ ∃ a, Aset n a ∧ s = swapv a (succ a) := by
  constructor
  · rintro (h | ⟨i, h1, h2, rfl⟩)
    · exact ⟨-1, Or.inl rfl, by rw [h, br, swapv_comm]; rfl⟩
    · exact ⟨i, Or.inr ⟨h1, h2⟩, by unfold succ; rw [if_neg (by omega)]⟩
  · rintro ⟨a, (rfl | ⟨h1, h2⟩), rfl⟩
    · left; rw [br, swapv_comm]; rfl
    · right; exact ⟨a, h1, h2, by unfold succ; rw [if_neg (by omega)]⟩

theorem Aset_facts {n : ℕ} {a : ℤ} (hn : 1 ≤ n) (ha : Aset n a) :
    inR n a ∧ inR n (succ a) ∧ a ≠ succ a := by
  unfold Aset at ha; unfold inR succ; split_ifs <;> omega

theorem gen_SPf {n : ℕ} (hn : 1 ≤ n) {s : ℤ → ℤ} (hs : s ∈ Sset n) : SPf n s := by
  obtain ⟨a, ha, rfl⟩ := Sset_iff.mp hs
  obtain ⟨h1, h2, h3⟩ := Aset_facts hn ha
  exact SPf.swap h1 h2 h3

theorem gen_invol {n : ℕ} (hn : 1 ≤ n) {s : ℤ → ℤ} (hs : s ∈ Sset n) : s ∘ s = id := by
  obtain ⟨a, ha, rfl⟩ := Sset_iff.mp hs
  obtain ⟨h1, h2, h3⟩ := Aset_facts hn ha
  funext z; exact swapv_invol h1.1 h2.1 h3 z

theorem wprod_SPf {n : ℕ} (hn : 1 ≤ n) {l : List (ℤ → ℤ)} (hl : ∀ s ∈ l, s ∈ Sset n) :
    SPf n (wprod l) := by
  induction l with
  | nil => exact SPf.id n
  | cons s l ih =>
    exact (gen_SPf hn (hl s (by simp))).comp (ih (fun x hx => hl x (by simp [hx])))

/-- the change of the inversion count under a simple reflection acting on values -/
theorem flipS {n : ℕ} (hn : 1 ≤ n) {P : ℤ → ℤ} (hP : SPf n P) {a : ℤ} (ha : Aset n a) :
    ∃ p q, inR n p ∧ inR n q ∧ P p = a ∧ P q = succ a ∧
      Q n (swapv a (succ a) ∘ P) + (if q < p then 1 else 0) = Q n P + (if p < q then 1 else 0) := by
  obtain ⟨h1, h2, _⟩ := Aset_facts hn ha
  obtain ⟨p, hp, hpa⟩ := hP.surj h1
  obtain ⟨q, hq, hqa⟩ := hP.surj h2
  exact ⟨p, q, hp, hq, hpa, hqa, flipL hP ha hp hq hpa hqa⟩

theorem Q_id (n : ℕ) : Q n id = 0 := by
  unfold Q; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro d hd; rw [mem_Dp] at hd; simp; omega

theorem Q_word {n : ℕ} (hn : 1 ≤ n) {l : List (ℤ → ℤ)} (hl : ∀ s ∈ l, s ∈ Sset n) :
    Q n (wprod l) ≤ l.length := by
  induction l with
  | nil => simp [wprod, Q_id]
  | cons s l ih =>
    have hl' : ∀ x ∈ l, x ∈ Sset n := fun x hx => hl x (by simp [hx])
    obtain ⟨a, ha, rfl⟩ := Sset_iff.mp (hl s (by simp))
    obtain ⟨p, q, _, _, _, _, h⟩ := flipS hn (wprod_SPf hn hl') ha
    have := ih hl'
    show Q n (swapv a (succ a) ∘ wprod l) ≤ l.length + 1
    split_ifs at h <;> omega

theorem exists_word {n : ℕ} (hn : 1 ≤ n) {P : ℤ → ℤ} (hP : SPf n P) :
    ∃ l : List (ℤ → ℤ), l.length = Q n P ∧ (∀ s ∈ l, s ∈ Sset n) ∧ wprod l = P := by
  induction h : Q n P generalizing P with
  | zero =>
    refine ⟨[], rfl, by simp, ?_⟩
    symm; apply no_descent_id hP hn
    intro a p q ha hp hq hpa hqa
    have := flipL hP ha hp hq hpa hqa
    have hpq : p ≠ q := by
      intro e; subst e; rw [hpa] at hqa; unfold succ at hqa; split_ifs at hqa <;> omega
    split_ifs at this <;> omega
  | succ k ih =>
    have hne : P ≠ id := by intro e; rw [e, Q_id] at h; omega
    have : ¬ ∀ a p q, Aset n a → inR n p → inR n q → P p = a → P q = succ a → p < q :=
      fun hh => hne (no_descent_id hP hn hh)
    push_neg at this
    obtain ⟨a, p, q, ha, hp, hq, hpa, hqa, hqp⟩ := this
    have hpq : p ≠ q := by
      intro e; subst e; rw [hpa] at hqa; unfold succ at hqa; split_ifs at hqa <;> omega
    have hf := flipL hP ha hp hq hpa hqa
    rw [if_pos (by omega), if_neg (by omega)] at hf
    have hs : swapv a (succ a) ∈ Sset n := Sset_iff.mpr ⟨a, ha, rfl⟩
    obtain ⟨l, hl1, hl2, hl3⟩ := ih ((gen_SPf hn hs).comp hP) (by omega)
    refine ⟨swapv a (succ a) :: l, by simp [hl1], ?_, ?_⟩
    · intro s hs'; simp at hs'; rcases hs' with rfl | hs'; exact hs; exact hl2 s hs'
    · show swapv a (succ a) ∘ wprod l = P
      rw [hl3, ← Function.comp_assoc, gen_invol hn hs]; rfl

/-- length = number of inversions -/
theorem len_eq {n : ℕ} (hn : 1 ≤ n) {P : ℤ → ℤ} (hP : SPf n P) : len n P = Q n P := by
  obtain ⟨l, hl1, hl2, hl3⟩ := exists_word hn hP
  apply le_antisymm
  · exact Nat.sInf_le ⟨l, hl1, hl2, hl3⟩
  · apply le_csInf
    · exact ⟨Q n P, l, hl1, hl2, hl3⟩
    · rintro k ⟨l', rfl, hl2', rfl⟩
      exact Q_word hn hl2'

/-! ## Inverses and right descents -/

theorem SPf.inv {n : ℕ} {P : ℤ → ℤ} (hP : SPf n P) :
    ∃ R, SPf n R ∧ (∀ z, R (P z) = z) ∧ (∀ z, P (R z) = z) := by
  let R : ℤ → ℤ := fun z => if h : inR n z then Classical.choose (hP.surj h) else z
  have hR1 : ∀ z (h : inR n z), inR n (R z) ∧ P (R z) = z := by
    intro z h; simp only [R, dif_pos h]; exact Classical.choose_spec (hP.surj h)
  have hR2 : ∀ z, ¬ inR n z → R z = z := by intro z h; simp only [R, dif_neg h]
  have hPR : ∀ z, P (R z) = z := by
    intro z; by_cases h : inR n z
    · exact (hR1 z h).2
    · rw [hR2 z h, hP.out z h]
  have hRP : ∀ z, R (P z) = z := by
    intro z; by_cases h : inR n z
    · exact hP.inj _ _ (hR1 _ (hP.maps z h)).1 h (hR1 _ (hP.maps z h)).2
    · rw [hP.out z h, hR2 z h]
  refine ⟨R, ⟨fun z h => (hR1 z h).1, ?_, ?_, hR2⟩, hRP, hPR⟩
  · intro i j _ _ h; rw [← hPR i, ← hPR j, h]
  · intro i
    have : P (-R i) = P (R (-i)) := by rw [hP.odd, hPR, hPR]
    by_cases h : inR n i
    · have hi' : inR n (-i) := by unfold inR at h ⊢; omega
      have h1 := (hR1 i h).1
      have h1' : inR n (-R i) := by unfold inR at h1 ⊢; omega
      exact (hP.inj _ _ h1' (hR1 _ hi').1 this).symm
    · have hi' : ¬ inR n (-i) := by unfold inR at h ⊢; omega
      rw [hR2 i h, hR2 _ hi']

theorem wprod_append (A B : List (ℤ → ℤ)) : wprod (A ++ B) = wprod A ∘ wprod B := by
  unfold wprod; rw [List.foldr_append]
  induction A with
  | nil => rfl
  | cons s A ih => simp only [List.foldr_cons, ih]; rfl

theorem wprod_rev {n : ℕ} (hn : 1 ≤ n) {l : List (ℤ → ℤ)} (hl : ∀ s ∈ l, s ∈ Sset n) :
    wprod l.reverse ∘ wprod l = id := by
  induction l with
  | nil => rfl
  | cons s l ih =>
    have hl' : ∀ x ∈ l, x ∈ Sset n := fun x hx => hl x (by simp [hx])
    rw [List.reverse_cons, wprod_append]
    show wprod l.reverse ∘ (s ∘ id) ∘ (s ∘ wprod l) = id
    have := gen_invol hn (hl s (by simp))
    calc wprod l.reverse ∘ (s ∘ id) ∘ (s ∘ wprod l)
        = wprod l.reverse ∘ (s ∘ s) ∘ wprod l := rfl
      _ = id := by rw [this]; exact ih hl'

theorem len_le_of_inv {n : ℕ} (hn : 1 ≤ n) {P R : ℤ → ℤ} (hP : SPf n P)
    (hRP : ∀ z, R (P z) = z) (hPR : ∀ z, P (R z) = z) : len n R ≤ len n P := by
  obtain ⟨l, hl1, hl2, hl3⟩ := exists_word hn hP
  have hrev := wprod_rev hn hl2
  rw [hl3] at hrev
  have : wprod l.reverse = R := by
    funext z
    have := congrFun hrev (R z)
    simp only [Function.comp, hPR, id] at this; exact this
  rw [len_eq hn hP, ← hl1]
  exact Nat.sInf_le ⟨l.reverse, by simp, fun s hs => hl2 s (List.mem_reverse.mp hs), this⟩

theorem len_inv {n : ℕ} (hn : 1 ≤ n) {P R : ℤ → ℤ} (hP : SPf n P) (hR : SPf n R)
    (hRP : ∀ z, R (P z) = z) (hPR : ∀ z, P (R z) = z) : len n R = len n P :=
  le_antisymm (len_le_of_inv hn hP hRP hPR) (len_le_of_inv hn hR hPR hRP)

theorem succ_ne_self (a : ℤ) : a ≠ succ a := by unfold succ; split_ifs <;> omega

/-- right multiplication by the simple reflection exchanging the positions `b` and `b⁺`
raises the length exactly when `P b < P b⁺` -/
theorem right_ascent {n : ℕ} (hn : 1 ≤ n) {P : ℤ → ℤ} (hP : SPf n P) {b : ℤ} (hb : Aset n b) :
    len n P < len n (P ∘ swapv b (succ b)) ↔ P b < P (succ b) := by
  obtain ⟨R, hR, hRP, hPR⟩ := hP.inv
  obtain ⟨h1, h2, h3⟩ := Aset_facts hn hb
  have hs := SPf.swap h1 h2 h3
  have e1 : len n (P ∘ swapv b (succ b)) = len n (swapv b (succ b) ∘ R) := by
    symm; apply len_inv hn (hP.comp hs) (hs.comp hR)
    · intro z; simp only [Function.comp, hRP, swapv_invol h1.1 h2.1 h3]
    · intro z; simp only [Function.comp, swapv_invol h1.1 h2.1 h3, hPR]
  have e2 : len n P = len n R := (len_inv hn hP hR hRP hPR).symm
  rw [e1, e2, len_eq hn hR, len_eq hn (hs.comp hR)]
  have hf := flipL hR hb (hP.maps _ h1) (hP.maps _ h2) (hRP b) (hRP (succ b))
  have hne : P b ≠ P (succ b) := fun e => h3 (hP.inj _ _ h1 h2 e)
  rcases lt_or_gt_of_ne hne with h | h
  · rw [if_neg (by omega), if_pos h] at hf; constructor <;> intro <;> omega
  · rw [if_pos h, if_neg (by omega)] at hf; constructor <;> intro <;> omega

/-- left multiplication by the simple reflection exchanging the values `a` and `a⁺`
lowers the length exactly when `a⁺` stands before `a` -/
theorem left_descent {n : ℕ} (hn : 1 ≤ n) {P : ℤ → ℤ} (hP : SPf n P) {a p q : ℤ} (ha : Aset n a)
    (hp : inR n p) (hq : inR n q) (hpa : P p = a) (hqa : P q = succ a) :
    len n (swapv a (succ a) ∘ P) < len n P ↔ q < p := by
  obtain ⟨h1, h2, h3⟩ := Aset_facts hn ha
  rw [len_eq hn hP, len_eq hn ((SPf.swap h1 h2 h3).comp hP)]
  have hf := flipL hP ha hp hq hpa hqa
  have hne : p ≠ q := by intro e; subst e; exact h3 (hpa.symm.trans hqa)
  rcases lt_or_gt_of_ne hne with h | h
  · rw [if_neg (by omega), if_pos h] at hf; constructor <;> intro <;> omega
  · rw [if_pos h, if_neg (by omega)] at hf; constructor <;> intro <;> omega

/-! ## Cover inversions -/

/-- the (right) inversion set, Section 3.3 -/
def Inv (n : ℕ) (P : ℤ → ℤ) : Set (ℤ → ℤ) := {t | t ∈ Tset n ∧ len n (P ∘ t) < len n P}

/-- cover inversions: `t ∈ Inv(w)` with `s w = w t` for some simple reflection `s` -/
def Cov (n : ℕ) (P : ℤ → ℤ) : Set (ℤ → ℤ) :=
  {t | t ∈ Inv n P ∧ ∃ s ∈ Sset n, s ∘ P = P ∘ t}

/-- pairs of positions `q < p` holding `a⁺` and `a` for a left generator `a` -/
noncomputable def DescP (n : ℕ) (P : ℤ → ℤ) : Finset (ℤ × ℤ) :=
  ((Finset.Icc (-(n:ℤ)) n) ×ˢ (Finset.Icc (-(n:ℤ)) n)).filter
    (fun d => inR n d.1 ∧ inR n d.2 ∧ d.2 < d.1 ∧ Aset n (P d.1) ∧ P d.2 = succ (P d.1))

theorem mem_DescP {n : ℕ} {P : ℤ → ℤ} {d : ℤ × ℤ} :
    d ∈ DescP n P ↔ inR n d.1 ∧ inR n d.2 ∧ d.2 < d.1 ∧ Aset n (P d.1) ∧ P d.2 = succ (P d.1) := by
  unfold DescP; rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
  constructor
  · exact fun h => h.2
  · intro h; unfold inR at h; exact ⟨⟨⟨by omega, by omega⟩, by omega, by omega⟩, h⟩

theorem pos_swap {n : ℕ} (hn : 1 ≤ n) {P : ℤ → ℤ} (hP : SPf n P) {a p q : ℤ} (ha : Aset n a)
    (hp : inR n p) (hq : inR n q) (hpa : P p = a) (hqa : P q = succ a) :
    P ∘ swapv p q = swapv a (succ a) ∘ P := by
  obtain ⟨h1, h2, h3⟩ := Aset_facts hn ha
  have hpq : p ≠ q := by intro e; subst e; exact h3 (hpa.symm.trans hqa)
  funext z
  by_cases hz : inR n z
  · simp only [Function.comp]
    have hnp : inR n (-p) := by unfold inR at hp ⊢; omega
    have hnq : inR n (-q) := by unfold inR at hq ⊢; omega
    have e1 : (z = p) = (P z = a) := propext ⟨fun e => e ▸ hpa, fun e => hP.inj _ _ hz hp (e.trans hpa.symm)⟩
    have e2 : (z = q) = (P z = succ a) :=
      propext ⟨fun e => e ▸ hqa, fun e => hP.inj _ _ hz hq (e.trans hqa.symm)⟩
    have e3 : (z = -p) = (P z = -a) :=
      propext ⟨fun e => by rw [e, hP.odd, hpa], fun e => hP.inj _ _ hz hnp (by rw [e, hP.odd, hpa])⟩
    have e4 : (z = -q) = (P z = -succ a) :=
      propext ⟨fun e => by rw [e, hP.odd, hqa], fun e => hP.inj _ _ hz hnq (by rw [e, hP.odd, hqa])⟩
    have hnpa : P (-p) = -a := by rw [hP.odd, hpa]
    have hnqa : P (-q) = -succ a := by rw [hP.odd, hqa]
    unfold swapv
    simp only [e1, e2, e3, e4]
    have hE : (a = -1 ∧ succ a = 1) ∨ (1 ≤ a ∧ succ a = a + 1) := by
      unfold Aset at ha; unfold succ; split_ifs <;> omega
    split_ifs <;> simp only [hpa, hqa, hnpa, hnqa] <;> generalize succ a = e at * <;> omega
  · simp only [Function.comp, swapv_out hp hq hz, hP.out z hz, swapv_out h1 h2 hz]

theorem swap_Tset {n : ℕ} {p q : ℤ} (hp : inR n p) (hq : inR n q) (hpq : p ≠ q) :
    swapv p q ∈ Tset n := by
  unfold inR at hp hq
  by_cases hs : q = -p
  · subst hs; left
    rcases lt_or_gt_of_ne hp.1 with h | h
    · exact ⟨-p, by omega, by omega, by rw [br, swapv_comm] <;> simp⟩
    · exact ⟨p, by omega, by omega, rfl⟩
  right
  rcases lt_or_gt_of_ne hp.1 with h1 | h1 <;> rcases lt_or_gt_of_ne hq.1 with h2 | h2
  · left
    rcases lt_or_gt_of_ne hpq with h | h
    · exact ⟨-q, -p, by omega, by omega, by omega, by rw [swapv_neg hp.1 hq.1, swapv_comm]⟩
    · exact ⟨-p, -q, by omega, by omega, by omega, by rw [swapv_neg hp.1 hq.1]⟩
  · right
    rcases lt_or_gt_of_ne (show -p ≠ q by omega) with h | h
    · exact ⟨-p, q, by omega, by omega, by omega, by rw [swapv_neg hp.1 hq.1, swapv_comm] <;> simp⟩
    · exact ⟨q, -p, by omega, by omega, by omega, by simp⟩
  · right
    rcases lt_or_gt_of_ne (show -q ≠ p by omega) with h | h
    · exact ⟨-q, p, by omega, by omega, by omega, by rw [swapv_neg hp.1 hq.1] <;> simp⟩
    · exact ⟨p, -q, by omega, by omega, by omega, by rw [swapv_comm] <;> simp⟩
  · left
    rcases lt_or_gt_of_ne hpq with h | h
    · exact ⟨p, q, by omega, h, by omega, rfl⟩
    · exact ⟨q, p, by omega, h, by omega, swapv_comm p q⟩

theorem Cov_eq {n : ℕ} (hn : 1 ≤ n) {P : ℤ → ℤ} (hP : SPf n P) :
    Cov n P = ↑((DescP n P).image (fun d => swapv d.1 d.2)) := by
  obtain ⟨R, hR, hRP, hPR⟩ := hP.inv
  ext t
  simp only [Cov, Inv, Set.mem_setOf_eq, Finset.coe_image, Set.mem_image, Finset.mem_coe]
  constructor
  · rintro ⟨⟨_, hlen⟩, s, hs, hst⟩
    obtain ⟨a, ha, rfl⟩ := Sset_iff.mp hs
    obtain ⟨h1, h2, h3⟩ := Aset_facts hn ha
    obtain ⟨p, hp, hpa⟩ := hP.surj h1
    obtain ⟨q, hq, hqa⟩ := hP.surj h2
    have ht : t = swapv p q := by
      funext z
      have := congrFun (hst.symm.trans (pos_swap hn hP ha hp hq hpa hqa).symm) z
      simp only [Function.comp] at this
      rw [← hRP (t z), this, hRP]
    rw [← hst] at hlen
    have hqp := (left_descent hn hP ha hp hq hpa hqa).mp hlen
    exact ⟨(p, q), mem_DescP.mpr ⟨hp, hq, hqp, by rw [hpa]; exact ha, by rw [hpa, hqa]⟩, ht.symm⟩
  · rintro ⟨⟨p, q⟩, hd, rfl⟩
    obtain ⟨hp, hq, hqp, ha, hqa⟩ := mem_DescP.mp hd
    have e := pos_swap hn hP ha hp hq rfl hqa
    refine ⟨⟨swap_Tset hp hq (by omega), ?_⟩, swapv (P p) (succ (P p)),
      Sset_iff.mpr ⟨P p, ha, rfl⟩, e.symm⟩
    simp only; rw [e]
    exact (left_descent hn hP ha hp hq rfl hqa).mpr hqp

theorem Cov_ncard {n : ℕ} (hn : 1 ≤ n) {P : ℤ → ℤ} (hP : SPf n P) :
    (Cov n P).ncard = (DescP n P).card := by
  rw [Cov_eq hn hP, Set.ncard_coe_finset]
  apply Finset.card_image_of_injOn
  obtain ⟨R, hR, hRP, hPR⟩ := hP.inv
  rintro ⟨p, q⟩ hd ⟨p', q'⟩ hd' he
  simp only [Finset.mem_coe, mem_DescP] at hd hd'
  simp only at he
  obtain ⟨hp, hq, _, ha, hqa⟩ := hd
  obtain ⟨hp', hq', _, ha', hqa'⟩ := hd'
  have e1 := pos_swap hn hP ha hp hq rfl hqa
  have e2 := pos_swap hn hP ha' hp' hq' rfl hqa'
  rw [he, e2] at e1
  have := congrFun e1 (R (P p))
  simp only [Function.comp, hPR] at this
  have hE : P p' = P p := by
    unfold Aset at ha ha'; revert this; unfold swapv succ; split_ifs <;> omega
  have hpp : p' = p := hP.inj _ _ hp' hp hE
  subst hpp
  have hqq : q = q' := hP.inj _ _ hq hq' (hqa.trans hqa'.symm)
  rw [hqq]

/-! ## Windows -/

/-- the sign-symmetric permutation with window `w`, extended by the identity -/
def Fw (n : ℕ) (w : List ℤ) : ℤ → ℤ := fun i => if inR n i then Pw w i else i

theorem Pw_negi (w : List ℤ) {i : ℤ} (hi : i ≠ 0) : Pw w (-i) = - Pw w i := by
  unfold Pw
  rcases lt_or_gt_of_ne hi with h | h
  · rw [if_pos (by omega), if_neg (by omega)]; simp
  · rw [if_neg (by omega), if_pos h]; simp

theorem Pw_props {n : ℕ} {w : List ℤ} (hw : SPw n w) :
    (∀ i, inR n i → inR n (Pw w i)) ∧
      (∀ i j, inR n i → inR n j → Pw w i = Pw w j → i = j) := by
  have hl := SPw_len hw
  have hval : ∀ p (hp : p < n), 1 ≤ (w[p]'(by omega)).natAbs ∧ (w[p]'(by omega)).natAbs ≤ n :=
    fun p hp => hw.abs (List.getElem_mem _)
  have habs : ∀ p q (hp : p < n) (hq : q < n),
      (w[p]'(by omega)).natAbs = (w[q]'(by omega)).natAbs → p = q := by
    intro p q hp hq h
    exact (List.Nodup.getElem_inj_iff hw.nodup (i := p) (j := q) (hi := by simp; omega)
      (hj := by simp; omega)).mp (by simpa using h)
  have hPw : ∀ i, inR n i → ∃ p, ∃ hp : p < n, (i = p + 1 ∧ Pw w i = w[p]'(by omega)) ∨
      (i = -(p + 1) ∧ Pw w i = -w[p]'(by omega)) := by
    intro i hi; unfold inR at hi
    rcases lt_or_gt_of_ne hi.1 with h | h
    · exact ⟨(-i).toNat - 1, by omega, Or.inr ⟨by omega, Pw_neg' h (by rw [hl]; omega)⟩⟩
    · exact ⟨i.toNat - 1, by omega, Or.inl ⟨by omega, Pw_pos' h (by rw [hl]; omega)⟩⟩
  constructor
  · intro i hi
    obtain ⟨p, hp, (⟨_, e⟩ | ⟨_, e⟩)⟩ := hPw i hi <;> have := hval p hp <;>
      rw [e] <;> unfold inR <;> omega
  · intro i j hi hj he
    obtain ⟨p, hp, (⟨ei, e⟩ | ⟨ei, e⟩)⟩ := hPw i hi <;>
    obtain ⟨q, hq, (⟨ej, e'⟩ | ⟨ej, e'⟩)⟩ := hPw j hj <;>
    rw [e, e'] at he <;> have h1 := hval p hp <;> have h2 := hval q hq <;>
    have := habs p q hp hq (by omega) <;> subst this <;> omega

theorem Fw_SPf {n : ℕ} {w : List ℤ} (hw : SPw n w) : SPf n (Fw n w) := by
  obtain ⟨h1, h2⟩ := Pw_props hw
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i hi; simp only [Fw, if_pos hi]; exact h1 i hi
  · intro i j hi hj h; simp only [Fw, if_pos hi, if_pos hj] at h; exact h2 i j hi hj h
  · intro i
    by_cases hi : inR n i
    · have hi' : inR n (-i) := by unfold inR at hi ⊢; omega
      simp only [Fw, if_pos hi, if_pos hi', Pw_negi w hi.1]
    · have hi' : ¬ inR n (-i) := by unfold inR at hi ⊢; omega
      simp only [Fw, if_neg hi, if_neg hi']
  · intro i hi; simp only [Fw, if_neg hi]

/-- `PCov` with integer indices -/
noncomputable def PCovZ (n : ℕ) (F : ℤ → ℤ) : ℕ :=
  ((Finset.Icc (1:ℤ) n).filter (fun i => F i = -1)).card +
  (((Finset.Icc (1:ℤ) n) ×ˢ (Finset.Icc (1:ℤ) n)).filter
    (fun p => p.1 < p.2 ∧ F p.1 = F p.2 + 1)).card +
  (((Finset.Icc (1:ℤ) n) ×ˢ (Finset.Icc (1:ℤ) n)).filter
    (fun p => p.1 < p.2 ∧ F (-p.2) = F p.1 + 1)).card

theorem PCov_Z {n : ℕ} {w : List ℤ} : PCov n w = PCovZ n (Fw n w) := by
  have hF : ∀ i : ℤ, 1 ≤ i → i ≤ n → Fw n w i = Pw w i := fun i h1 h2 => by
    simp only [Fw]; rw [if_pos (by unfold inR; omega)]
  have hF' : ∀ i : ℤ, 1 ≤ i → i ≤ n → Fw n w (-i) = Pw w (-i) := fun i h1 h2 => by
    simp only [Fw]; rw [if_pos (by unfold inR; omega)]
  unfold PCov PCovZ
  congr 1; congr 1
  · apply Finset.card_nbij' (fun i : ℕ => (i : ℤ)) (fun i : ℤ => i.toNat)
    · intro i hi; simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hi ⊢
      refine ⟨⟨by omega, by omega⟩, ?_⟩; rw [hF _ (by omega) (by omega)]; exact hi.2
    · intro i hi; simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hi ⊢
      refine ⟨⟨by omega, by omega⟩, ?_⟩; rw [show ((i.toNat : ℕ) : ℤ) = i by omega, ← hF _ hi.1.1 hi.1.2]
      exact hi.2
    · intro i _; simp
    · intro i hi; simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hi; simp; omega
  · apply Finset.card_nbij' (fun p : ℕ × ℕ => ((p.1 : ℤ), (p.2 : ℤ))) (fun d => (d.1.toNat, d.2.toNat))
    · intro p hp
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp ⊢
      refine ⟨⟨⟨by omega, by omega⟩, by omega, by omega⟩, by omega, ?_⟩
      rw [hF _ (by omega) (by omega), hF _ (by omega) (by omega)]; exact hp.2.2
    · intro d hd
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hd ⊢
      refine ⟨⟨⟨by omega, by omega⟩, by omega, by omega⟩, by omega, ?_⟩
      rw [show ((d.1.toNat : ℕ) : ℤ) = d.1 by omega, show ((d.2.toNat : ℕ) : ℤ) = d.2 by omega,
        ← hF _ (by omega) (by omega), ← hF _ (by omega) (by omega)]; exact hd.2.2
    · intro p _; simp
    · intro d hd
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hd
      ext <;> simp <;> omega
  · apply Finset.card_nbij' (fun p : ℕ × ℕ => ((p.1 : ℤ), (p.2 : ℤ))) (fun d => (d.1.toNat, d.2.toNat))
    · intro p hp
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp ⊢
      refine ⟨⟨⟨by omega, by omega⟩, by omega, by omega⟩, by omega, ?_⟩
      rw [hF' _ (by omega) (by omega), hF _ (by omega) (by omega)]; exact hp.2.2
    · intro d hd
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hd ⊢
      refine ⟨⟨⟨by omega, by omega⟩, by omega, by omega⟩, by omega, ?_⟩
      rw [show ((d.1.toNat : ℕ) : ℤ) = d.1 by omega, show ((d.2.toNat : ℕ) : ℤ) = d.2 by omega,
        ← hF' _ (by omega) (by omega), ← hF _ (by omega) (by omega)]; exact hd.2.2
    · intro p _; simp
    · intro d hd
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hd
      ext <;> simp <;> omega

theorem DescP_card {n : ℕ} {F : ℤ → ℤ} (hF : SPf n F) :
    (DescP n F).card = PCovZ n F := by
  have hodd := hF.odd
  have hmap := hF.maps
  have hinj := hF.inj
  have iR : ∀ x : ℤ, x ≠ 0 → -(n:ℤ) ≤ x → x ≤ n → inR n x := fun x h1 h2 h3 => ⟨h1, h2, h3⟩
  have hsucc : ∀ a : ℤ, succ a = if a = -1 then 1 else a + 1 := fun a => rfl
  unfold PCovZ
  rw [← Finset.card_filter_add_card_filter_not (s := DescP n F) (fun d : ℤ × ℤ => F d.1 = -1)]
  rw [← Finset.card_filter_add_card_filter_not (s := (DescP n F).filter (fun d => ¬ F d.1 = -1))
    (fun d : ℤ × ℤ => 0 < d.2 ∨ d.1 < 0)]
  rw [add_assoc]
  congr 1
  · apply Finset.card_nbij' (fun d : ℤ × ℤ => d.1) (fun i : ℤ => (i, -i))
    · intro d hd
      simp only [Finset.mem_coe, Finset.mem_filter, mem_DescP, Finset.mem_Icc] at hd ⊢
      obtain ⟨⟨h1, h2, h3, _, h5⟩, h6⟩ := hd
      rw [h6, hsucc, if_pos rfl] at h5
      have : d.2 = -d.1 := hinj _ _ h2 (by unfold inR at h1 ⊢; omega) (by rw [h5, hodd, h6]; simp)
      unfold inR at h1; exact ⟨⟨by omega, by omega⟩, h6⟩
    · intro i hi
      simp only [Finset.mem_coe, Finset.mem_filter, mem_DescP, Finset.mem_Icc] at hi ⊢
      refine ⟨⟨iR _ (by omega) (by omega) (by omega), iR _ (by omega) (by omega) (by omega),
        by omega, by rw [hi.2]; left; rfl, ?_⟩, hi.2⟩
      rw [hodd, hi.2]; rfl
    · intro d hd
      simp only [Finset.mem_coe, Finset.mem_filter, mem_DescP] at hd
      obtain ⟨⟨h1, h2, h3, _, h5⟩, h6⟩ := hd
      rw [h6, hsucc, if_pos rfl] at h5
      have : d.2 = -d.1 := hinj _ _ h2 (by unfold inR at h1 ⊢; omega) (by rw [h5, hodd, h6]; simp)
      ext <;> simp [this]
    · intro i _; rfl
  congr 1
  · apply Finset.card_nbij' (fun d : ℤ × ℤ => if 0 < d.2 then (d.2, d.1) else (-d.1, -d.2))
      (fun e : ℤ × ℤ => if 1 ≤ F e.2 then (e.2, e.1) else (-e.1, -e.2))
    · intro d hd
      simp only [Finset.mem_coe, Finset.mem_filter, mem_DescP, Finset.mem_product,
        Finset.mem_Icc] at hd ⊢
      obtain ⟨⟨⟨h1, h2, h3, h4, h5⟩, h6⟩, h7⟩ := hd
      unfold Aset at h4; rw [hsucc, if_neg h6] at h5; unfold inR at h1 h2
      split_ifs with h
      · simp only; refine ⟨⟨⟨by omega, by omega⟩, by omega, by omega⟩, by omega, by omega⟩
      · simp only; rw [hodd, hodd]
        refine ⟨⟨⟨by omega, by omega⟩, by omega, by omega⟩, by omega, by omega⟩
    · intro e he
      simp only [Finset.mem_coe, Finset.mem_filter, mem_DescP, Finset.mem_product,
        Finset.mem_Icc] at he ⊢
      obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5, h6⟩ := he
      have v1 := (hmap e.1 (iR _ (by omega) (by omega) h2)).1
      split_ifs with h
      · simp only
        refine ⟨⟨⟨iR _ (by omega) (by omega) h4, iR _ (by omega) (by omega) h2, h5,
          Or.inr ⟨h, ?_⟩, by rw [hsucc, if_neg (by omega)]; omega⟩, by omega⟩, by omega⟩
        have := (hmap e.1 (iR _ (by omega) (by omega) h2)).2.2; omega
      · simp only; rw [hodd, hodd]
        have v2 := (hmap e.2 (iR _ (by omega) (by omega) h4)).1
        have v3 := (hmap e.2 (iR _ (by omega) (by omega) h4)).2.1
        refine ⟨⟨⟨iR _ (by omega) (by omega) (by omega), iR _ (by omega) (by omega) (by omega),
          by omega, Or.inr ⟨by omega, by omega⟩, by rw [hsucc, if_neg (by omega)]; omega⟩,
          by omega⟩, by omega⟩
    · intro d hd
      simp only [Finset.mem_coe, Finset.mem_filter, mem_DescP] at hd
      obtain ⟨⟨⟨h1, h2, h3, h4, h5⟩, h6⟩, h7⟩ := hd
      unfold Aset at h4; rw [hsucc, if_neg h6] at h5
      dsimp only; split_ifs with h h' h' <;> simp only [hodd] at * <;> first | omega | (ext <;> simp <;> omega)
    · intro e he
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at he
      obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5, h6⟩ := he
      dsimp only; split_ifs with h h' h' <;> simp only [hodd] at * <;> first | omega | (ext <;> simp <;> omega)
  · apply Finset.card_nbij' (fun d : ℤ × ℤ => if d.1 < -d.2 then (d.1, -d.2) else (-d.2, d.1))
      (fun e : ℤ × ℤ => if 1 ≤ F e.1 then (e.1, -e.2) else (e.2, -e.1))
    · intro d hd
      simp only [Finset.mem_coe, Finset.mem_filter, mem_DescP, Finset.mem_product,
        Finset.mem_Icc] at hd ⊢
      obtain ⟨⟨⟨h1, h2, h3, h4, h5⟩, h6⟩, h7⟩ := hd
      unfold Aset at h4; rw [hsucc, if_neg h6] at h5; unfold inR at h1 h2
      split_ifs with h
      · simp only; rw [neg_neg]
        refine ⟨⟨⟨by omega, by omega⟩, by omega, by omega⟩, by omega, by omega⟩
      · simp only; rw [hodd d.1, hodd d.2]
        have hne : d.1 ≠ -d.2 := by
          intro e; have := hodd d.2; rw [← e] at this; omega
        refine ⟨⟨⟨by omega, by omega⟩, by omega, by omega⟩, by omega, by omega⟩
    · intro e he
      simp only [Finset.mem_coe, Finset.mem_filter, mem_DescP, Finset.mem_product,
        Finset.mem_Icc] at he ⊢
      obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5, h6⟩ := he
      have v1 := (hmap e.1 (iR _ (by omega) (by omega) h2)).1
      have v2 := (hmap e.1 (iR _ (by omega) (by omega) h2)).2
      have w1 := (hmap (-e.2) (iR _ (by omega) (by omega) (by omega))).1
      have w2 := (hmap (-e.2) (iR _ (by omega) (by omega) (by omega))).2
      split_ifs with h
      · simp only
        refine ⟨⟨⟨iR _ (by omega) (by omega) h2, iR _ (by omega) (by omega) (by omega), by omega,
          Or.inr ⟨h, by omega⟩, by rw [hsucc, if_neg (by omega)]; omega⟩, by omega⟩, by omega⟩
      · simp only; rw [hodd e.1]
        rw [hodd e.2] at h6 w1 w2
        refine ⟨⟨⟨iR _ (by omega) (by omega) h4, iR _ (by omega) (by omega) (by omega), by omega,
          Or.inr ⟨by omega, by omega⟩, by rw [hsucc, if_neg (by omega)]; omega⟩, by omega⟩, by omega⟩
    · intro d hd
      simp only [Finset.mem_coe, Finset.mem_filter, mem_DescP] at hd
      obtain ⟨⟨⟨h1, h2, h3, h4, h5⟩, h6⟩, h7⟩ := hd
      unfold Aset at h4; rw [hsucc, if_neg h6] at h5
      dsimp only; split_ifs with h h' h' <;> simp only [hodd, neg_neg] at * <;> first | omega | (ext <;> simp <;> omega)
    · intro e he
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at he
      obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5, h6⟩ := he
      dsimp only; split_ifs with h h' h' <;> simp only [hodd, neg_neg] at * <;> first | omega | (ext <;> simp <;> omega)

/-- **Bridge 1**: the number of cover inversions (Section 3.3) of the signed permutation with
window `w` is `PCov n w`, the count of Lemma 4.2 -/
theorem Cov_card {n : ℕ} (hn : 1 ≤ n) {w : List ℤ} (hw : SPw n w) :
    (Cov n (Fw n w)).ncard = PCov n w := by
  rw [Cov_ncard hn (Fw_SPf hw), DescP_card (Fw_SPf hw), PCov_Z]

/-! ## Parabolic quotients -/

/-- `J_α` for `α = (t, 1, …, 1)`: `s_{p_1}, …, s_{p_{r-1}}` with `p_i` the partial sums
(`t, t+1, …, n-1`, or `1, …, n-1` for `t = 0`), together with `s₀` when `α` is split (`t = 0`) -/
def Jset (n t : ℕ) : Set (ℤ → ℤ) :=
  {s | ((t = 0) ∧ s = br 1) ∨ ∃ i : ℤ, max (t:ℤ) 1 ≤ i ∧ i + 1 ≤ n ∧ s = swapv i (i + 1)}

/-- membership in the parabolic quotient `H_α` with respect to `S \ J_α`: no right descent at a
generator of `S \ J_α` -/
def Hpar (n t : ℕ) (P : ℤ → ℤ) : Prop :=
  ∀ s ∈ Sset n, s ∉ Jset n t → len n P < len n (P ∘ s)

theorem chain_lt {F : ℤ → ℤ} {t : ℤ} (h : ∀ i, 1 ≤ i → i < t → F i < F (i + 1)) :
    ∀ i j, 1 ≤ i → i < j → j ≤ t → F i < F j := by
  intro i j hi hij hjt
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, j = i + 1 + k := ⟨(j - i - 1).toNat, by omega⟩
  induction k with
  | zero => simpa using h i hi (by omega)
  | succ k ih =>
    have := ih (by omega) (by omega)
    have := h (i + 1 + k) (by omega) (by omega)
    push_cast at *; rw [show i + 1 + (k + 1) = i + 1 + k + 1 by ring]; omega

/-- **Bridge 2**: for `t ≤ n`, the parabolic quotient `H_α` is the block-increasing condition
of Lemma 5.2 -/
theorem Hpar_iff {n t : ℕ} (hn : 1 ≤ n) (ht : t ≤ n) {w : List ℤ} (hw : SPw n w) :
    Hpar n t (Fw n w) ↔ BlockIncF t w := by
  have hF := Fw_SPf hw
  have hFw : ∀ i : ℤ, inR n i → Fw n w i = Pw w i := fun i hi => by simp only [Fw, if_pos hi]
  have iR : ∀ x : ℤ, x ≠ 0 → -(n:ℤ) ≤ x → x ≤ n → inR n x := fun x h1 h2 h3 => ⟨h1, h2, h3⟩
  -- the generators outside `J_α`
  have key0 : 1 ≤ t → (len n (Fw n w) < len n (Fw n w ∘ br 1) ↔ 0 < Pw w 1) := by
    intro h1
    have hb : Aset n (-1) := Or.inl rfl
    have e : br 1 = swapv (-1) (succ (-1)) := by rw [br, swapv_comm]; rfl
    rw [e, right_ascent hn hF hb, show succ (-1) = 1 from rfl, hF.odd,
      hFw 1 (iR 1 (by omega) (by omega) (by omega))]
    omega
  have keyi : ∀ i : ℤ, 1 ≤ i → i + 1 ≤ n →
      (len n (Fw n w) < len n (Fw n w ∘ swapv i (i + 1)) ↔ Pw w i < Pw w (i + 1)) := by
    intro i h1 h2
    have hb : Aset n i := Or.inr ⟨h1, h2⟩
    have e : succ i = i + 1 := by unfold succ; rw [if_neg (by omega)]
    rw [← e, right_ascent hn hF hb, e, hFw i (iR i (by omega) (by omega) (by omega)),
      hFw (i+1) (iR _ (by omega) (by omega) (by omega))]
  have br_ne : ∀ i : ℤ, 1 ≤ i → br 1 ≠ swapv i (i + 1) := by
    intro i hi e; have := congrFun e 1; unfold br swapv at this; split_ifs at this <;> omega
  have sw_inj : ∀ i j : ℤ, 1 ≤ i → 1 ≤ j → swapv i (i+1) = swapv j (j+1) → i = j := by
    intro i j hi hj e; have := congrFun e i; unfold swapv at this; split_ifs at this <;> omega
  unfold Hpar BlockIncF
  constructor
  · intro h
    have h0 : 1 ≤ t → 0 < Pw w 1 := fun h1 =>
      (key0 h1).mp (h (br 1) (Or.inl rfl) (by
        rintro (⟨h2, _⟩ | ⟨i, hi, _, e⟩)
        · omega
        · exact br_ne i (by omega) e))
    have hc : ∀ i : ℤ, 1 ≤ i → i < t → Pw w i < Pw w (i + 1) := fun i h1 h2 =>
      (keyi i h1 (by omega)).mp (h _ (Or.inr ⟨i, h1, by omega, rfl⟩) (by
        rintro (⟨h3, e⟩ | ⟨j, hj, _, e⟩)
        · exact br_ne i h1 e.symm
        · have := sw_inj i j h1 (by omega) e; omega))
    have hch := chain_lt hc
    intro i hi j hj hij hi0 hj0
    rw [Finset.mem_Icc] at hi hj
    have hpos : ∀ k : ℤ, 1 ≤ k → k ≤ t → 0 < Pw w k := by
      intro k hk1 hk2
      rcases eq_or_lt_of_le hk1 with e | e
      · subst e; exact h0 (by omega)
      · have := hch 1 k le_rfl e hk2; have := h0 (by omega); omega
    rcases lt_or_gt_of_ne hi0 with h1 | h1 <;> rcases lt_or_gt_of_ne hj0 with h2 | h2
    · have ei := Pw_negi w (show -i ≠ 0 by omega); rw [neg_neg] at ei
      have ej := Pw_negi w (show -j ≠ 0 by omega); rw [neg_neg] at ej
      have := hch (-j) (-i) (by omega) (by omega) (by omega); omega
    · have ei := Pw_negi w (show -i ≠ 0 by omega); rw [neg_neg] at ei
      have := hpos (-i) (by omega) (by omega); have := hpos j (by omega) (by omega); omega
    · omega
    · exact hch i j (by omega) hij (by omega)
  · intro h s hs hsJ
    rcases hs with rfl | ⟨i, h1, h2, rfl⟩
    · have ht1 : 1 ≤ t := by
        by_contra h0; exact hsJ (Or.inl ⟨by omega, rfl⟩)
      rw [key0 ht1]
      have := h (-1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) 1
        (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) (by omega) (by omega) (by omega)
      rw [Pw_negi w (show (1:ℤ) ≠ 0 by omega)] at this; omega
    · rw [keyi i h1 h2]
      have hit : i < t := by
        by_contra hc; exact hsJ (Or.inr ⟨i, by omega, h2, rfl⟩)
      exact h i (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) (i + 1)
        (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) (by omega) (by omega) (by omega)

/-! ## Windows and permutations: one bijection -/

theorem Fw_inj {n : ℕ} {u v : List ℤ} (hu : SPw n u) (hv : SPw n v) (h : Fw n u = Fw n v) :
    u = v := by
  have lu := SPw_len hu; have lv := SPw_len hv
  apply List.ext_getElem (by rw [lu, lv])
  intro m h1 h2
  have := congrFun h ((m:ℤ) + 1)
  simp only [Fw, if_pos (show inR n ((m:ℤ) + 1) by unfold inR; omega)] at this
  rwa [Pw_pos h1, Pw_pos h2] at this

theorem Fw_surj {n : ℕ} {P : ℤ → ℤ} (hP : SPf n P) : ∃ w, SPw n w ∧ Fw n w = P := by
  let w := (List.range' 1 n).map (fun i : ℕ => P i)
  have hl : w.length = n := by simp [w]
  have hget : ∀ m (hm : m < w.length), w[m] = P ((m:ℤ) + 1) := by
    intro m hm; simp [w, List.getElem_range']; push_cast; ring_nf
  have hSP : SPw n w := by
    unfold SPw
    apply List.Subperm.perm_of_length_le _ (by simp [w])
    apply List.subperm_of_subset
    · rw [List.nodup_iff_injective_get]
      intro ⟨a, ha⟩ ⟨b, hb⟩ hab
      simp only [List.get_eq_getElem, List.getElem_map, List.length_map] at hab ha hb
      rw [hget a ha, hget b hb] at hab
      have ia : inR n ((a:ℤ) + 1) := by unfold inR; omega
      have ib : inR n ((b:ℤ) + 1) := by unfold inR; omega
      have iab : inR n (-((b:ℤ) + 1)) := by unfold inR; omega
      have := hP.maps _ ia; have := hP.maps _ ib
      rcases Int.natAbs_eq_natAbs_iff.mp hab with e | e
      · have := hP.inj _ _ ia ib e; ext; simp; omega
      · have := hP.inj _ _ ia iab (by rw [hP.odd]; exact e); omega
    · intro x hx
      rw [List.mem_map] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hy
      rw [hget m hm]
      have := hP.maps _ (show inR n ((m:ℤ) + 1) by unfold inR; omega)
      rw [List.mem_range']; unfold inR at this
      generalize P ((m:ℤ) + 1) = c at this ⊢
      have hc1 : 1 ≤ c.natAbs := Int.natAbs_pos.mpr this.1
      have hc2 : c.natAbs ≤ n := by
        rw [← Int.ofNat_le, Int.natCast_natAbs, abs_le]; omega
      exact ⟨c.natAbs - 1, by omega, by omega⟩
  refine ⟨w, hSP, ?_⟩
  funext i
  by_cases hi : inR n i
  · simp only [Fw, if_pos hi]
    unfold inR at hi
    rcases lt_or_gt_of_ne hi.1 with h | h
    · rw [Pw_neg' h (by omega), hget _ (by omega), show ((((-i).toNat - 1 : ℕ) : ℤ) + 1) = -i by omega,
        hP.odd, neg_neg]
    · rw [Pw_pos' h (by omega), hget _ (by omega), show (((i.toNat - 1 : ℕ) : ℤ) + 1) = i by omega]
  · simp only [Fw, if_neg hi, hP.out i hi]

/-! ## Conjecture 7.2 with the paper's definitions -/

/-- `H_α(231)` for `α = (t, 1, …, 1)`, with every notion as the paper defines it: elements of
the parabolic quotient `H_α` (no right descent at `S \ J_α`, with the Coxeter length) that avoid
the join pattern (Section 6.1); signed permutations are given by their windows -/
noncomputable def PaperHc (n t : ℕ) : Finset (List ℤ) :=
  (Lists n n).filter (fun w => SPw n w ∧ Hpar n t (Fw n w) ∧ ¬ JoinPatF n t w)

theorem PaperHc_eq {n t : ℕ} (hn : 1 ≤ n) (ht : t ≤ n) : PaperHc n t = PaperH n t := by
  ext w
  simp only [PaperHc, PaperH, Finset.mem_filter]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩; exact ⟨h1, h2, (Hpar_iff hn ht h2).mp h3, h4⟩
  · rintro ⟨h1, h2, h3, h4⟩; exact ⟨h1, h2, (Hpar_iff hn ht h2).mpr h3, h4⟩

/-- **Conjecture 7.2 of Fang–Mühle–Novelli** (Conjecture 79 of the journal version), from the
paper's definitions of length, reflections, cover inversions, parabolic quotients and
`H_α(231)`: for `α = (t, 1, …, 1)` with `t ≤ n`, the number of `π ∈ H_α(231)` with exactly `k`
cover inversions is `C(n-t, k) C(n+t, k)`. -/
theorem fang_muhle_novelli_conjecture_7_2 {n t : ℕ} (hn : 1 ≤ n) (ht : t ≤ n) (k : ℕ) :
    ((PaperHc n t).filter (fun w => (Cov n (Fw n w)).ncard = k)).card =
      (n - t).choose k * (n + t).choose k := by
  rw [← fang_muhle_novelli_conj_7_2 hn ht k, PaperHc_eq hn ht]
  congr 1
  apply Finset.filter_congr
  intro w hw
  simp only [PaperH, Finset.mem_filter] at hw
  rw [Cov_card hn hw.2.1]

end TB
