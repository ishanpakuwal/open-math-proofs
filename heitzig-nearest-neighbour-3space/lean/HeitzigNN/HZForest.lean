import Mathlib
import HeitzigNN.HZCheck

namespace Heitzig

/-! Facts extracted from the kernel checks. -/

theorem tree_ok {s k : Nat} (h1 : 1 ≤ s) (h2 : s ≤ 13) (hk : k < ntr s) :
    placeOK s k = true ∧ (s < 13 → ∀ l, l < s → certOK s k l = true) := by
  have h := all_ok s k h1 h2 hk
  simp only [treeOK, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  refine ⟨h.1, fun hs l hl => ?_⟩
  rcases h.2 with h | h
  · omega
  · exact (allLt_iff _ _).mp h l hl

theorem place_par {s k : Nat} (h : placeOK s k = true) (i : Nat) (hi : i < s) (h0 : 0 < i) :
    tp s k i < i := by
  simp only [placeOK, Bool.and_eq_true, beq_iff_eq] at h
  have := (allLt_iff _ _).mp h.1.2 i hi
  simp at this; omega

theorem place_pair {s k : Nat} (h : placeOK s k = true) (i j : Nat) (hi : i < s) (hj : j < s)
    (hij : i ≠ j) :
    (adjP (tp s k) i j = true → 99940009 ≤ sqd s k i j ∧ sqd s k i j ≤ 100060009) ∧
    (adjP (tp s k) i j = false → 106090000 ≤ sqd s k i j) := by
  simp only [placeOK, Bool.and_eq_true, beq_iff_eq] at h
  have := (allLt_iff _ _).mp ((allLt_iff _ _).mp h.2 i hi) j hj
  simp only [Bool.or_eq_true, decide_eq_true_eq, hij, false_or] at this
  constructor
  · intro ha; rw [ha] at this; simpa using this
  · intro ha; rw [ha] at this; simpa using this

theorem adjP_symm (p : Nat → Nat) (i j : Nat) : adjP p i j = adjP p j i := by
  unfold adjP; cases (decide (0 < i) && p i == j) <;> cases (decide (0 < j) && p j == i) <;> rfl

theorem adjP_irrefl {s k : Nat} (h : placeOK s k = true) (i : Nat) (hi : i < s) :
    adjP (tp s k) i i = false := by
  unfold adjP
  by_cases h0 : 0 < i
  · have := place_par h i hi h0; simp [h0]; omega
  · simp [h0]

theorem cert_facts {s k l : Nat} (h : certOK s k l = true) :
    ctg s k l < ntr (s+1) ∧
    (∀ i, i < s+1 → cpi s k l i < s+1 ∧ csg s k l i < s+1 ∧
        csg s k l (cpi s k l i) = i ∧ cpi s k l (csg s k l i) = i) ∧
    (∀ i, i < s+1 → 0 < i →
        adjP (tp (s+1) (ctg s k l)) (cpi s k l i) (cpi s k l (ext (tp s k) s l i)) = true) ∧
    (∀ j, j < s+1 → 0 < j →
        adjP (ext (tp s k) s l) (csg s k l j) (csg s k l (tp (s+1) (ctg s k l) j)) = true) := by
  simp only [certOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  refine ⟨h1, fun i hi => ?_, fun i hi h0 => ?_, fun j hj h0 => ?_⟩
  · have := (allLt_iff _ _).mp h2 i hi
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at this
    exact ⟨this.1.1.1, this.1.1.2, this.1.2, this.2⟩
  · have := (allLt_iff _ _).mp h3 i hi
    simpa [Nat.pos_iff_ne_zero.mp h0] using this
  · have := (allLt_iff _ _).mp h4 j hj
    simpa [Nat.pos_iff_ne_zero.mp h0] using this

/-- adjacency is transported by the certificate permutation -/
theorem cert_iff {s k l : Nat} (h : certOK s k l = true) (a b : Nat) (ha : a < s+1) (hb : b < s+1) :
    adjP (ext (tp s k) s l) a b = adjP (tp (s+1) (ctg s k l)) (cpi s k l a) (cpi s k l b) := by
  obtain ⟨-, hperm, hfw, hbw⟩ := cert_facts h
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro hab
    unfold adjP at hab
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hab
    rcases hab with ⟨h0, he⟩ | ⟨h0, he⟩
    · have := hfw a ha h0; rwa [he] at this
    · have := hfw b hb h0; rw [he] at this; rwa [adjP_symm]
  · intro hab
    unfold adjP at hab
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hab
    rcases hab with ⟨h0, he⟩ | ⟨h0, he⟩
    · have := hbw _ (hperm a ha).1 h0
      rw [he, (hperm a ha).2.2.1, (hperm b hb).2.2.1] at this; exact this
    · have := hbw _ (hperm b hb).1 h0
      rw [he, (hperm a ha).2.2.1, (hperm b hb).2.2.1] at this; rwa [adjP_symm]

/-! Forests given by parent arrays: `p i = i` marks a root, otherwise `p i < i`. -/

def adjF (p : Nat → Nat) (i j : Nat) : Prop := (p i = j ∧ j < i) ∨ (p j = i ∧ i < j)

/-- the invariant: the forest on `0..n-1` is a disjoint union of catalogue trees -/
def Emb (p : Nat → Nat) (n : Nat) : Prop :=
  ∃ (m : Nat) (cs ck : Nat → Nat) (g : Nat → Nat × Nat),
    (∑ c ∈ Finset.range m, cs c) = n ∧
    (∀ c, c < m → 1 ≤ cs c ∧ ck c < ntr (cs c)) ∧
    (∀ i, i < n → (g i).1 < m ∧ (g i).2 < cs (g i).1) ∧
    (∀ i j, i < n → j < n → g i = g j → i = j) ∧
    (∀ i j, i < n → j < n →
      (adjF p i j ↔ ((g i).1 = (g j).1 ∧ adjP (tp (cs (g i).1) (ck (g i).1)) (g i).2 (g j).2 = true)))

theorem cs_le {m : Nat} {cs : Nat → Nat} {c : Nat} (hc : c < m) :
    cs c ≤ ∑ c ∈ Finset.range m, cs c :=
  Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hc)

theorem emb_zero (p : Nat → Nat) : Emb p 0 :=
  ⟨0, fun _ => 0, fun _ => 0, fun _ => (0,0), by simp, by simp, by simp, by simp, by simp⟩

theorem emb_succ (p : Nat → Nat) (n : Nat) (hn : n + 1 ≤ 13) (hp : p n ≤ n) (h : Emb p n) :
    Emb p (n+1) := by
  obtain ⟨m, cs, ck, g, hsum, hcs, hg, hinj, hadj⟩ := h
  rcases Nat.lt_or_ge (p n) n with hlt | hge
  · -- leaf at c = p n
    set c := p n with hc
    set ci := (g c).1
    set l := (g c).2
    have hci : ci < m := (hg c hlt).1
    have hl : l < cs ci := (hg c hlt).2
    set s := cs ci
    set k := ck ci
    have hs1 : 1 ≤ s := (hcs ci hci).1
    have hs13 : s < 13 := by have := cs_le (cs := cs) hci; omega
    obtain ⟨hpl, hcert⟩ := tree_ok hs1 (by omega) (hcs ci hci).2
    have hC := hcert hs13 l hl
    obtain ⟨htg, hperm, -, -⟩ := cert_facts hC
    obtain ⟨hpl', -⟩ := tree_ok (s := s+1) (by omega) (by omega) htg
    set t := ctg s k l
    set π := cpi s k l
    let g' : Nat → Nat × Nat := fun i =>
      if i = n then (ci, π s) else if (g i).1 = ci then (ci, π (g i).2) else g i
    refine ⟨m, Function.update cs ci (s+1), Function.update ck ci t, g', ?_, ?_, ?_, ?_, ?_⟩
    · rw [Finset.sum_update_of_mem (Finset.mem_range.mpr hci), Finset.sdiff_singleton_eq_erase]
      have h2 := Finset.add_sum_erase (Finset.range m) cs (Finset.mem_range.mpr hci)
      omega
    · intro c' hc'
      by_cases e : c' = ci
      · subst e; simp [Function.update_self]; exact htg
      · simp [Function.update_of_ne e]; exact hcs c' hc'
    · intro i hi
      by_cases e : i = n
      · simp only [g', e, if_true]
        refine ⟨hci, ?_⟩
        simp only [Function.update_self]; exact (hperm s (by omega)).1
      · have hin : i < n := by omega
        have hgi := hg i hin
        by_cases e2 : (g i).1 = ci
        · have hb : (g i).2 < s := by
            have := hgi.2; rw [e2] at this; exact this
          simp only [g', e, e2, if_false, if_true]
          refine ⟨hci, ?_⟩
          simp only [Function.update_self]; exact (hperm _ (by omega)).1
        · simp only [g', e, e2, if_false]
          exact ⟨hgi.1, by rw [Function.update_of_ne e2]; exact hgi.2⟩
    · intro i j hi hj hij
      simp only [g'] at hij
      have key : ∀ x y, x < s+1 → y < s+1 → π x = π y → x = y := by
        intro x y hx hy hxy
        have := congrArg (csg s k l) hxy
        rwa [(hperm x hx).2.2.1, (hperm y hy).2.2.1] at this
      by_cases ei : i = n <;> by_cases ej : j = n
      · omega
      · simp only [ei, ej, if_true, if_false] at hij
        have hjn : j < n := by omega
        by_cases e2 : (g j).1 = ci
        · simp only [e2, if_true, Prod.mk.injEq, true_and] at hij
          have := key _ _ (by omega) (by have := (hg j hjn).2; rw [e2] at this; omega) hij
          have := (hg j hjn).2; rw [e2] at this; omega
        · simp only [e2, if_false] at hij; exact absurd hij.symm (by intro h'; rw [h'] at e2; exact e2 rfl)
      · simp only [ei, ej, if_true, if_false] at hij
        have hin : i < n := by omega
        by_cases e2 : (g i).1 = ci
        · simp only [e2, if_true, Prod.mk.injEq, true_and] at hij
          have := key _ _ (by have := (hg i hin).2; rw [e2] at this; omega) (by omega) hij
          have := (hg i hin).2; rw [e2] at this; omega
        · simp only [e2, if_false] at hij; exact absurd hij (by intro h'; rw [h'] at e2; exact e2 rfl)
      · simp only [ei, ej, if_false] at hij
        have hin : i < n := by omega
        have hjn : j < n := by omega
        by_cases e2 : (g i).1 = ci <;> by_cases e3 : (g j).1 = ci
        · simp only [e2, e3, if_true, Prod.mk.injEq, true_and] at hij
          have hi' := (hg i hin).2; rw [e2] at hi'
          have hj' := (hg j hjn).2; rw [e3] at hj'
          have := key _ _ (by omega) (by omega) hij
          exact hinj i j hin hjn (Prod.ext (e2.trans e3.symm) this)
        · simp only [e2, e3, if_true, if_false] at hij; exact absurd (congrArg Prod.fst hij).symm e3
        · simp only [e2, e3, if_true, if_false] at hij; exact absurd (congrArg Prod.fst hij) e2
        · simp only [e2, e3, if_false] at hij; exact hinj i j hin hjn hij
    · have hext : ∀ a, a < s → ext (tp s k) s l a = tp s k a := fun a ha => by simp [ext, ha]
      have hexts : ext (tp s k) s l s = l := by simp [ext]
      have hcongr : ∀ a b, a < s → b < s →
          adjP (ext (tp s k) s l) a b = adjP (tp s k) a b := by
        intro a b ha hb; unfold adjP; rw [hext a ha, hext b hb]
      have hg'n : g' n = (ci, π s) := by simp [g']
      have hg'in : ∀ i, i < n → (g i).1 = ci → g' i = (ci, π (g i).2) := by
        intro i hi e; simp [g', Nat.ne_of_lt hi, e]
      have hg'out : ∀ i, i < n → (g i).1 ≠ ci → g' i = g i := by
        intro i hi e; simp [g', Nat.ne_of_lt hi, e]
      have hlts : ∀ i, i < n → (g i).1 = ci → (g i).2 < s := by
        intro i hi e; have := (hg i hi).2; rw [e] at this; exact this
      -- the new vertex against an old one
      have hnew : ∀ j, j < n → (adjF p n j ↔ ((g' n).1 = (g' j).1 ∧
          adjP (tp (Function.update cs ci (s+1) (g' n).1) (Function.update ck ci t (g' n).1))
            (g' n).2 (g' j).2 = true)) := by
        intro j hj
        have hL : adjF p n j ↔ j = c := by
          unfold adjF; constructor
          · rintro (⟨h1, -⟩ | ⟨-, h2⟩); · exact h1.symm
            · omega
          · intro h1; left; exact ⟨h1.symm, by omega⟩
        rw [hL, hg'n]
        by_cases e3 : (g j).1 = ci
        · rw [hg'in j hj e3]
          simp only [Function.update_self, true_and]
          rw [← cert_iff hC s _ (by omega) (by have := hlts j hj e3; omega)]
          unfold adjP
          rw [hexts, hext _ (hlts j hj e3)]
          constructor
          · intro h1; subst h1
            simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
            left; exact ⟨by omega, rfl⟩
          · intro h1
            simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h1
            rcases h1 with ⟨-, h1⟩ | ⟨h0, h1⟩
            · exact hinj j c hj hlt (Prod.ext e3 h1.symm)
            · have : tp s k (g j).2 < (g j).2 := place_par hpl _ (hlts j hj e3) h0; have := hlts j hj e3; omega
        · rw [hg'out j hj e3]
          constructor
          · intro h1; subst h1; exact absurd rfl e3
          · rintro ⟨h1, -⟩; exact absurd h1.symm e3
      have adjF_symm : ∀ i j, adjF p i j ↔ adjF p j i := by
        intro i j; unfold adjF; tauto
      intro i j hi hj
      by_cases ei : i = n <;> by_cases ej : j = n
      · subst ei; subst ej
        rw [hg'n]; simp only [Function.update_self, true_and]
        rw [adjP_irrefl hpl' _ (hperm s (by omega)).1]
        simp [adjF]
      · subst ei; exact hnew j (by omega)
      · subst ej
        rw [adjF_symm, hnew i (by omega)]
        constructor
        · rintro ⟨h1, h2⟩; refine ⟨h1.symm, ?_⟩; rw [h1] at h2; rw [adjP_symm]; exact h2
        · rintro ⟨h1, h2⟩; refine ⟨h1.symm, ?_⟩; rw [h1] at h2; rw [adjP_symm]; exact h2
      · have hin : i < n := by omega
        have hjn : j < n := by omega
        rw [hadj i j hin hjn]
        by_cases e2 : (g i).1 = ci <;> by_cases e3 : (g j).1 = ci
        · rw [hg'in i hin e2, hg'in j hjn e3]
          simp only [Function.update_self, true_and, e2, e3]
          rw [← cert_iff hC _ _ (by have := hlts i hin e2; omega) (by have := hlts j hjn e3; omega),
            hcongr _ _ (hlts i hin e2) (hlts j hjn e3)]
        · rw [hg'in i hin e2, hg'out j hjn e3]
          constructor
          · rintro ⟨h1, -⟩; exact absurd (h1.symm.trans e2) e3
          · rintro ⟨h1, -⟩; exact absurd h1.symm e3
        · rw [hg'out i hin e2, hg'in j hjn e3]
          constructor
          · rintro ⟨h1, -⟩; exact absurd (h1.trans e3) e2
          · rintro ⟨h1, -⟩; exact absurd h1 e2
        · rw [hg'out i hin e2, hg'out j hjn e3]
          simp only [Function.update_of_ne e2]
  · -- new root
    have hpn : p n = n := le_antisymm hp hge
    let g' : Nat → Nat × Nat := fun i => if i = n then (m, 0) else g i
    refine ⟨m+1, Function.update cs m 1, Function.update ck m 0, g', ?_, ?_, ?_, ?_, ?_⟩
    · rw [Finset.sum_range_succ, Function.update_self]
      rw [Finset.sum_congr rfl (fun c hc => Function.update_of_ne
        (Nat.ne_of_lt (Finset.mem_range.mp hc)) _ _)]
      omega
    · intro c hc
      by_cases e : c = m
      · subst e; simp [ntr1]
      · simp [Function.update_of_ne e]; exact hcs c (by omega)
    · intro i hi
      simp only [g']
      by_cases e : i = n
      · simp [e]
      · simp only [e, if_false]
        have := hg i (by omega)
        simp [Function.update_of_ne (Nat.ne_of_lt this.1), this.1, this.2]; omega
    · intro i j hi hj hij
      simp only [g'] at hij
      by_cases ei : i = n <;> by_cases ej : j = n
      · omega
      · simp only [ei, ej, if_true, if_false] at hij
        have := (hg j (by omega)).1; rw [← hij] at this; simp at this
      · simp only [ei, ej, if_true, if_false] at hij
        have := (hg i (by omega)).1; rw [hij] at this; simp at this
      · simp only [ei, ej, if_false] at hij; exact hinj i j (by omega) (by omega) hij
    · intro i j hi hj
      simp only [g']
      by_cases ei : i = n <;> by_cases ej : j = n
      · subst ei; subst ej; simp [adjF, adjP]
      · subst ei
        have hjn : j < i := by omega
        have := (hg j hjn).1
        simp only [if_true, ej, if_false]
        constructor
        · intro h'; unfold adjF at h'; omega
        · rintro ⟨h', -⟩; omega
      · subst ej
        have hin : i < j := by omega
        have := (hg i hin).1
        simp only [if_true, ei, if_false]
        constructor
        · intro h'; unfold adjF at h'; omega
        · rintro ⟨h', -⟩; omega
      · simp only [ei, ej, if_false]
        have hin : i < n := by omega
        have hjn : j < n := by omega
        rw [hadj i j hin hjn]
        have h1 := (hg i hin).1
        simp [Function.update_of_ne (Nat.ne_of_lt h1)]

theorem emb_all (p : Nat → Nat) (hp : ∀ i, p i ≤ i) : ∀ n, n ≤ 13 → Emb p n := by
  intro n
  induction n with
  | zero => intro _; exact emb_zero p
  | succ n ih => intro hn; exact emb_succ p n hn (hp n) (ih (by omega))

def sqZ (a b : Int × Int × Int) : Int :=
  (a.1-b.1)*(a.1-b.1) + (a.2.1-b.2.1)*(a.2.1-b.2.1) + (a.2.2-b.2.2)*(a.2.2-b.2.2)

theorem tc_bounds (s k i c : Nat) : -131072 ≤ tc s k i c ∧ tc s k i c ≤ 131071 := by
  have : fld (rec s k) (1+s+3*i+c) < 262144 := Nat.mod_lt _ (by norm_num)
  unfold tc; omega

/-- every forest on at most 13 vertices has an integer placement at scale 10^4:
edges of length 1 ± 3·10⁻⁴, non-edges of length at least 1.03 -/
theorem forest_place (p : Nat → Nat) (hp : ∀ i, p i ≤ i) (n : Nat) (hn : n ≤ 13) :
    ∃ Q : Nat → Int × Int × Int,
      (∀ i, i < n → p i < i → 99940009 ≤ sqZ (Q i) (Q (p i)) ∧ sqZ (Q i) (Q (p i)) ≤ 100060009) ∧
      (∀ i j, i < n → j < n → i ≠ j → ¬ adjF p i j → 106090000 ≤ sqZ (Q i) (Q j)) := by
  obtain ⟨m, cs, ck, g, hsum, hcs, hg, hinj, hadj⟩ := emb_all p hp n hn
  let Q : Nat → Int × Int × Int := fun i =>
    (tc (cs (g i).1) (ck (g i).1) (g i).2 0 + 1000000 * ((g i).1 : Int),
     tc (cs (g i).1) (ck (g i).1) (g i).2 1, tc (cs (g i).1) (ck (g i).1) (g i).2 2)
  have same : ∀ i j, (g i).1 = (g j).1 →
      sqZ (Q i) (Q j) = sqd (cs (g i).1) (ck (g i).1) (g i).2 (g j).2 := by
    intro i j e
    simp only [Q, sqZ, sqd, e]; ring
  have okc : ∀ i, i < n → placeOK (cs (g i).1) (ck (g i).1) = true := by
    intro i hi
    have h1 := hcs _ (hg i hi).1
    have := cs_le (cs := cs) (hg i hi).1
    exact (tree_ok h1.1 (by omega) h1.2).1
  refine ⟨Q, ?_, ?_⟩
  · intro i hi hpi
    have hpin : p i < n := by omega
    have hA := (hadj i (p i) hi hpin).mp (Or.inl ⟨rfl, hpi⟩)
    rw [same i (p i) hA.1]
    have hne : (g i).2 ≠ (g (p i)).2 := by
      intro e; have := hinj i (p i) hi hpin (Prod.ext hA.1 e); omega
    have h2 := (hg (p i) hpin).2; rw [← hA.1] at h2
    exact (place_pair (okc i hi) _ _ (hg i hi).2 h2 hne).1 hA.2
  · intro i j hi hj hij hna
    by_cases e : (g i).1 = (g j).1
    · rw [same i j e]
      have hne : (g i).2 ≠ (g j).2 := fun e2 => hij (hinj i j hi hj (Prod.ext e e2))
      have h2 := (hg j hj).2; rw [← e] at h2
      have hb : adjP (tp (cs (g i).1) (ck (g i).1)) (g i).2 (g j).2 = false := by
        cases hq : adjP (tp (cs (g i).1) (ck (g i).1)) (g i).2 (g j).2
        · rfl
        · exact absurd ((hadj i j hi hj).mpr ⟨e, hq⟩) hna
      exact (place_pair (okc i hi) _ _ (hg i hi).2 h2 hne).2 hb
    · have b1 := tc_bounds (cs (g i).1) (ck (g i).1) (g i).2 0
      have b2 := tc_bounds (cs (g j).1) (ck (g j).1) (g j).2 0
      have hd : (1 : Int) ≤ |((g i).1 : Int) - (g j).1| := by
        apply Int.one_le_abs; omega
      simp only [sqZ, Q]
      set x := tc (cs (g i).1) (ck (g i).1) (g i).2 0
      set y := tc (cs (g j).1) (ck (g j).1) (g j).2 0
      have hx : 106090000 ≤ (x + 1000000 * ((g i).1 : Int) - (y + 1000000 * ((g j).1 : Int))) *
          (x + 1000000 * ((g i).1 : Int) - (y + 1000000 * ((g j).1 : Int))) := by
        rcases le_abs'.mp hd with h | h <;> nlinarith
      nlinarith [mul_self_nonneg (tc (cs (g i).1) (ck (g i).1) (g i).2 1 - tc (cs (g j).1) (ck (g j).1) (g j).2 1),
        mul_self_nonneg (tc (cs (g i).1) (ck (g i).1) (g i).2 2 - tc (cs (g j).1) (ck (g j).1) (g j).2 2)]

end Heitzig
