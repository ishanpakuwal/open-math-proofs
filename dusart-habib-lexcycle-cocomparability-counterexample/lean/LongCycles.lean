import Mathlib

/-!
# Long LexBFS⁺ cycles on connected cocomparability graphs

Companion to `CocompLexCycle.lean` (Dusart–Habib conjecture). For each L in
{4, 6, 8, ..., 24} (every even value) and 90 we give a connected graph `E L`, a cocomparability ordering
`s` of its vertices (for a ≺ b ≺ c, ac ∈ E implies ab ∈ E or bc ∈ E), and show that the
LexBFS⁺ sweeps starting at `s` have least period exactly L.

The 90 example (36 vertices) is the disjoint union of the 18 and 10 examples plus one
universal vertex (35).
-/

namespace LongCycles

/-- Lexicographic "strictly greater" on labels. -/
def lexGt : List ℕ → List ℕ → Bool
  | [], _ => false
  | _ :: _, [] => true
  | a :: as, b :: bs => if a = b then lexGt as bs else decide (b < a)

section Alg
variable (E : List (ℕ × ℕ))

def adj (u v : ℕ) : Bool := E.any (fun e => (e.1 == u && e.2 == v) || (e.1 == v && e.2 == u))

/-- Pick, among `rem`, a vertex of largest label, ties broken by latest position in `σ`. -/
def pick (σ : List ℕ) (lab : ℕ → List ℕ) : List ℕ → Option ℕ
  | [] => none
  | v :: vs =>
    match pick σ lab vs with
    | none => some v
    | some u =>
      if lexGt (lab v) (lab u) then some v
      else if lexGt (lab u) (lab v) then some u
      else if σ.idxOf u < σ.idxOf v then some v else some u

def relabel (v : ℕ) (rem : List ℕ) (lab : ℕ → List ℕ) (k : ℕ) : ℕ → List ℕ :=
  fun u => if adj E v u && rem.contains u && u != v then lab u ++ [k] else lab u

/-- LexBFS⁺ run with `fuel` steps. -/
def run (σ : List ℕ) : ℕ → List ℕ → (ℕ → List ℕ) → List ℕ → List ℕ
  | 0, _, _, acc => acc.reverse
  | k + 1, rem, lab, acc =>
    match pick σ lab rem with
    | none => acc.reverse
    | some v => run σ k (rem.erase v) (relabel E v rem lab (k + 1)) (v :: acc)

def lexPlus (n : ℕ) (σ : List ℕ) : List ℕ := run E σ n (List.range n) (fun _ => []) []

end Alg



/-- Umbrella-free (cocomparability) ordering. -/
def Cocomp (E : List (ℕ × ℕ)) (σ : List ℕ) : Prop :=
  ∀ i j k : Fin σ.length, i < j → j < k → adj E σ[i] σ[k] = true →
    adj E σ[i] σ[j] = true ∨ adj E σ[j] σ[k] = true

instance (E : List (ℕ × ℕ)) (σ : List ℕ) : Decidable (Cocomp E σ) := by
  unfold Cocomp; infer_instance

/-- The simple graph on `Fin n` with edge list `E`. -/
def G (E : List (ℕ × ℕ)) (n : ℕ) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel (fun u v : Fin n => adj E u.val v.val = true)

/-- Spanning-tree certificate: every vertex other than 0 has a neighbour of smaller depth. -/
def treeOK (E : List (ℕ × ℕ)) (n : ℕ) (par depth : List ℕ) : Bool :=
  (List.range n).all fun v => v == 0 ||
    (adj E v (par.getD v 0) && decide (depth.getD (par.getD v 0) 0 < depth.getD v 0) &&
      decide (par.getD v 0 < n) && decide (par.getD v 0 ≠ v))

theorem connected_of_tree (E : List (ℕ × ℕ)) (n : ℕ) (hn : 0 < n) (par depth : List ℕ)
    (h : treeOK E n par depth = true) : (G E n).Connected := by
  have key : ∀ d, ∀ v : Fin n, depth.getD v.val 0 = d → (G E n).Reachable v ⟨0, hn⟩ := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro v hv
      by_cases h0 : v.val = 0
      · have : v = ⟨0, hn⟩ := Fin.ext h0
        rw [this]
      · simp only [treeOK, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq,
          Bool.and_eq_true, decide_eq_true_eq] at h
        rcases h v.val v.isLt with h' | ⟨⟨⟨ha, hd⟩, hlt⟩, hne⟩
        · exact absurd h' h0
        · let p : Fin n := ⟨par.getD v.val 0, hlt⟩
          have hadj : (G E n).Adj v p := by
            simp only [G, SimpleGraph.fromRel_adj]
            exact ⟨fun h => hne (congrArg Fin.val h).symm, Or.inl ha⟩
          exact hadj.reachable.trans (ih _ (hv ▸ hd) p rfl)
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  exact SimpleGraph.Connected.mk fun u v => (key _ u rfl).trans (key _ v rfl).symm

/-- Least period from a period and all proper divisors. -/
theorem least_period (f : List ℕ → List ℕ) (s : List ℕ) (L : ℕ) (hL : 0 < L)
    (hp : f^[L] s = s) (hd : ∀ d ∈ (Nat.divisors L).erase L, f^[d] s ≠ s) :
    ∀ k, 0 < k → k < L → f^[k] s ≠ s := by
  intro k hk hkL hks
  have hpk : Function.IsPeriodicPt f k s := hks
  have hpL : Function.IsPeriodicPt f L s := hp
  have hmpos : 0 < Function.minimalPeriod f s := hpk.minimalPeriod_pos hk
  have hmk : Function.minimalPeriod f s ≤ k := hpk.minimalPeriod_le hk
  have hmL : Function.minimalPeriod f s ∣ L := hpL.minimalPeriod_dvd
  have hm : f^[Function.minimalPeriod f s] s = s := Function.isPeriodicPt_minimalPeriod f s
  exact hd _ (Finset.mem_erase.mpr ⟨by omega, Nat.mem_divisors.mpr ⟨hmL, by omega⟩⟩) hm

/-! ## LexCycle 4 (10 vertices, graph6 `I?otTalMw`) -/

def E4 : List (ℕ × ℕ) := [(0,4),(0,6),(0,7),(0,8),(1,4),(2,5),(2,6),(2,7),(2,8),(2,9),(3,5),(3,7),(3,9),(4,6),(4,8),(4,9),(5,8),(6,9),(7,8),(7,9),(8,9)]
def s4 : List ℕ := [1, 4, 6, 0, 9, 8, 2, 7, 3, 5]
def par4 : List ℕ := [0, 4, 6, 7, 0, 8, 0, 0, 0, 4]
def dep4 : List ℕ := [0, 2, 2, 2, 1, 2, 1, 1, 1, 2]

set_option maxRecDepth 100000 in
theorem cocomp4 : Cocomp E4 s4 ∧ s4.Perm (List.range 10) := by decide +kernel

set_option maxRecDepth 100000 in
theorem tree4 : treeOK E4 10 par4 dep4 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem per4 : (lexPlus E4 10)^[4] s4 = s4 := by decide +kernel

set_option maxRecDepth 100000 in
theorem div4 : ∀ d ∈ (Nat.divisors 4).erase 4, (lexPlus E4 10)^[d] s4 ≠ s4 := by
  decide +kernel

/-- Connected cocomparability graph whose LexBFS⁺ sweeps from `s4` have least period 4. -/
theorem main4 : (G E4 10).Connected ∧ (Cocomp E4 s4 ∧ s4.Perm (List.range 10)) ∧
    (lexPlus E4 10)^[4] s4 = s4 ∧
    ∀ k, 0 < k → k < 4 → (lexPlus E4 10)^[k] s4 ≠ s4 :=
  ⟨connected_of_tree E4 10 (by norm_num) par4 dep4 tree4, cocomp4, per4,
    least_period _ _ 4 (by norm_num) per4 div4⟩

/-! ## LexCycle 6 (12 vertices, graph6 `KwC[i\rjzv{J`) -/

def E6 : List (ℕ × ℕ) := [(0,1),(0,2),(0,6),(0,9),(0,11),(1,2),(1,7),(1,8),(1,10),(1,11),(2,8),(2,9),(2,10),(2,11),(3,4),(3,5),(3,6),(3,8),(3,10),(4,5),(4,7),(4,9),(4,10),(5,6),(5,7),(5,9),(6,7),(6,8),(6,9),(6,10),(7,8),(7,9),(7,10),(7,11),(8,9),(8,10),(9,10),(9,11),(10,11)]
def s6 : List ℕ := [5, 4, 3, 7, 9, 6, 10, 8, 11, 1, 0, 2]
def par6 : List ℕ := [0, 0, 0, 6, 9, 6, 0, 1, 1, 0, 1, 0]
def dep6 : List ℕ := [0, 1, 1, 2, 2, 2, 1, 2, 2, 1, 2, 1]

set_option maxRecDepth 100000 in
theorem cocomp6 : Cocomp E6 s6 ∧ s6.Perm (List.range 12) := by decide +kernel

set_option maxRecDepth 100000 in
theorem tree6 : treeOK E6 12 par6 dep6 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem per6 : (lexPlus E6 12)^[6] s6 = s6 := by decide +kernel

set_option maxRecDepth 100000 in
theorem div6 : ∀ d ∈ (Nat.divisors 6).erase 6, (lexPlus E6 12)^[d] s6 ≠ s6 := by
  decide +kernel

/-- Connected cocomparability graph whose LexBFS⁺ sweeps from `s6` have least period 6. -/
theorem main6 : (G E6 12).Connected ∧ (Cocomp E6 s6 ∧ s6.Perm (List.range 12)) ∧
    (lexPlus E6 12)^[6] s6 = s6 ∧
    ∀ k, 0 < k → k < 6 → (lexPlus E6 12)^[k] s6 ≠ s6 :=
  ⟨connected_of_tree E6 12 (by norm_num) par6 dep6 tree6, cocomp6, per6,
    least_period _ _ 6 (by norm_num) per6 div6⟩

/-! ## LexCycle 8 (15 vertices, graph6 `NKYRPcNs[^i~N~z^lU?`) -/

def E8 : List (ℕ × ℕ) := [(0,3),(0,5),(0,9),(0,10),(0,13),(1,2),(1,4),(1,6),(1,9),(1,11),(1,13),(1,14),(2,4),(2,6),(2,7),(2,12),(2,13),(2,14),(3,5),(3,7),(3,9),(3,11),(3,12),(4,6),(4,8),(4,10),(4,12),(4,13),(4,14),(5,8),(5,10),(5,11),(5,12),(5,13),(6,7),(6,8),(6,10),(6,11),(6,12),(6,14),(7,8),(7,9),(7,10),(7,11),(7,12),(7,13),(8,9),(8,10),(8,11),(8,12),(8,13),(8,14),(9,10),(9,11),(9,12),(9,13),(9,14),(10,11),(10,12),(10,13),(11,12),(11,13),(12,13)]
def s8 : List ℕ := [3, 0, 5, 9, 11, 12, 7, 10, 13, 8, 1, 14, 6, 2, 4]
def par8 : List ℕ := [0, 9, 13, 0, 10, 0, 10, 3, 5, 0, 0, 3, 3, 0, 9]
def dep8 : List ℕ := [0, 2, 2, 1, 2, 1, 2, 2, 2, 1, 1, 2, 2, 1, 2]

set_option maxRecDepth 100000 in
theorem cocomp8 : Cocomp E8 s8 ∧ s8.Perm (List.range 15) := by decide +kernel

set_option maxRecDepth 100000 in
theorem tree8 : treeOK E8 15 par8 dep8 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem per8 : (lexPlus E8 15)^[8] s8 = s8 := by decide +kernel

set_option maxRecDepth 100000 in
theorem div8 : ∀ d ∈ (Nat.divisors 8).erase 8, (lexPlus E8 15)^[d] s8 ≠ s8 := by
  decide +kernel

/-- Connected cocomparability graph whose LexBFS⁺ sweeps from `s8` have least period 8. -/
theorem main8 : (G E8 15).Connected ∧ (Cocomp E8 s8 ∧ s8.Perm (List.range 15)) ∧
    (lexPlus E8 15)^[8] s8 = s8 ∧
    ∀ k, 0 < k → k < 8 → (lexPlus E8 15)^[k] s8 ≠ s8 :=
  ⟨connected_of_tree E8 15 (by norm_num) par8 dep8 tree8, cocomp8, per8,
    least_period _ _ 8 (by norm_num) per8 div8⟩

/-! ## LexCycle 10 (16 vertices, graph6 `OQUaqsp`yN|FJ^fne~}pv`) -/

def E10 : List (ℕ × ℕ) := [(0,2),(0,5),(0,9),(0,11),(0,13),(0,15),(1,3),(1,4),(1,6),(1,7),(1,10),(1,11),(1,15),(2,5),(2,8),(2,11),(2,12),(2,14),(3,4),(3,6),(3,7),(3,8),(3,13),(3,14),(3,15),(4,6),(4,7),(4,11),(4,12),(4,13),(4,15),(5,9),(5,10),(5,12),(5,13),(5,14),(6,7),(6,9),(6,10),(6,13),(6,14),(7,8),(7,9),(7,10),(7,12),(7,14),(8,9),(8,10),(8,11),(8,12),(8,13),(8,14),(8,15),(9,10),(9,11),(9,12),(9,13),(9,14),(9,15),(10,11),(10,12),(10,13),(10,14),(10,15),(11,12),(11,13),(11,14),(12,13),(12,14),(12,15),(13,14),(13,15),(14,15)]
def s10 : List ℕ := [6, 3, 7, 1, 4, 14, 13, 10, 9, 8, 15, 12, 11, 5, 2, 0]
def par10 : List ℕ := [0, 11, 0, 13, 11, 0, 9, 9, 2, 0, 5, 0, 2, 0, 2, 0]
def dep10 : List ℕ := [0, 2, 1, 2, 2, 1, 2, 2, 2, 1, 2, 1, 2, 1, 2, 1]

set_option maxRecDepth 100000 in
theorem cocomp10 : Cocomp E10 s10 ∧ s10.Perm (List.range 16) := by decide +kernel

set_option maxRecDepth 100000 in
theorem tree10 : treeOK E10 16 par10 dep10 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem per10 : (lexPlus E10 16)^[10] s10 = s10 := by decide +kernel

set_option maxRecDepth 100000 in
theorem div10 : ∀ d ∈ (Nat.divisors 10).erase 10, (lexPlus E10 16)^[d] s10 ≠ s10 := by
  decide +kernel

/-- Connected cocomparability graph whose LexBFS⁺ sweeps from `s10` have least period 10. -/
theorem main10 : (G E10 16).Connected ∧ (Cocomp E10 s10 ∧ s10.Perm (List.range 16)) ∧
    (lexPlus E10 16)^[10] s10 = s10 ∧
    ∀ k, 0 < k → k < 10 → (lexPlus E10 16)^[k] s10 ≠ s10 :=
  ⟨connected_of_tree E10 16 (by norm_num) par10 dep10 tree10, cocomp10, per10,
    least_period _ _ 10 (by norm_num) per10 div10⟩

/-! ## LexCycle 12 (17 vertices, graph6 `PwCWw|]`zFmrvFM~tnzr~gHc`) -/

def E12 : List (ℕ × ℕ) := [(0,1),(0,2),(0,9),(0,12),(0,14),(0,16),(1,2),(1,8),(1,10),(1,11),(1,12),(1,15),(2,10),(2,11),(2,13),(2,14),(2,15),(2,16),(3,4),(3,5),(3,6),(3,7),(3,8),(3,11),(3,12),(3,13),(3,15),(4,5),(4,6),(4,7),(4,8),(4,12),(4,13),(4,14),(4,15),(5,6),(5,7),(5,8),(5,9),(5,11),(5,12),(5,14),(6,7),(6,8),(6,9),(6,10),(6,11),(6,13),(7,9),(7,10),(7,13),(7,14),(7,15),(8,9),(8,10),(8,13),(8,14),(8,15),(8,16),(9,10),(9,11),(9,12),(9,13),(9,14),(9,15),(10,11),(10,12),(10,13),(10,14),(10,15),(11,12),(11,13),(11,14),(11,15),(11,16),(12,13),(12,14),(12,15),(12,16),(13,14),(13,15),(14,15),(15,16)]
def s12 : List ℕ := [6, 7, 3, 4, 5, 13, 9, 10, 8, 11, 15, 14, 12, 2, 0, 1, 16]
def par12 : List ℕ := [0, 0, 0, 12, 12, 9, 9, 9, 1, 0, 1, 1, 0, 2, 0, 1, 0]
def dep12 : List ℕ := [0, 1, 1, 2, 2, 2, 2, 2, 2, 1, 2, 2, 1, 2, 1, 2, 1]

set_option maxRecDepth 100000 in
theorem cocomp12 : Cocomp E12 s12 ∧ s12.Perm (List.range 17) := by decide +kernel

set_option maxRecDepth 100000 in
theorem tree12 : treeOK E12 17 par12 dep12 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem per12 : (lexPlus E12 17)^[12] s12 = s12 := by decide +kernel

set_option maxRecDepth 100000 in
theorem div12 : ∀ d ∈ (Nat.divisors 12).erase 12, (lexPlus E12 17)^[d] s12 ≠ s12 := by
  decide +kernel

/-- Connected cocomparability graph whose LexBFS⁺ sweeps from `s12` have least period 12. -/
theorem main12 : (G E12 17).Connected ∧ (Cocomp E12 s12 ∧ s12.Perm (List.range 17)) ∧
    (lexPlus E12 17)^[12] s12 = s12 ∧
    ∀ k, 0 < k → k < 12 → (lexPlus E12 17)^[k] s12 ≠ s12 :=
  ⟨connected_of_tree E12 17 (by norm_num) par12 dep12 tree12, cocomp12, per12,
    least_period _ _ 12 (by norm_num) per12 div12⟩

/-! ## LexCycle 14 (17 vertices, graph6 `PwCWw|]bZRfNtfZfs~zf~mn{`) -/

def E14 : List (ℕ × ℕ) := [(0,1),(0,2),(0,9),(0,12),(0,14),(0,16),(1,2),(1,8),(1,10),(1,12),(1,13),(1,15),(2,10),(2,11),(2,13),(2,14),(2,15),(2,16),(3,4),(3,5),(3,6),(3,7),(3,8),(3,11),(3,12),(3,15),(3,16),(4,5),(4,6),(4,7),(4,8),(4,9),(4,10),(4,11),(4,13),(4,16),(5,6),(5,7),(5,8),(5,9),(5,12),(5,13),(5,14),(6,7),(6,8),(6,12),(6,13),(6,14),(6,15),(6,16),(7,9),(7,10),(7,11),(7,14),(7,15),(8,9),(8,10),(8,11),(8,14),(8,15),(8,16),(9,10),(9,11),(9,12),(9,13),(9,14),(9,15),(9,16),(10,11),(10,12),(10,13),(10,14),(10,15),(10,16),(11,12),(11,13),(11,14),(11,15),(11,16),(12,13),(12,14),(12,15),(12,16),(13,14),(13,15),(13,16),(14,15),(14,16),(15,16)]
def s14 : List ℕ := [0, 1, 2, 12, 14, 16, 9, 13, 10, 15, 8, 11, 6, 5, 3, 7, 4]
def par14 : List ℕ := [0, 0, 0, 12, 9, 9, 12, 9, 1, 0, 1, 2, 0, 1, 0, 1, 0]
def dep14 : List ℕ := [0, 1, 1, 2, 2, 2, 2, 2, 2, 1, 2, 2, 1, 2, 1, 2, 1]

set_option maxRecDepth 100000 in
theorem cocomp14 : Cocomp E14 s14 ∧ s14.Perm (List.range 17) := by decide +kernel

set_option maxRecDepth 100000 in
theorem tree14 : treeOK E14 17 par14 dep14 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem per14 : (lexPlus E14 17)^[14] s14 = s14 := by decide +kernel

set_option maxRecDepth 100000 in
theorem div14 : ∀ d ∈ (Nat.divisors 14).erase 14, (lexPlus E14 17)^[d] s14 ≠ s14 := by
  decide +kernel

/-- Connected cocomparability graph whose LexBFS⁺ sweeps from `s14` have least period 14. -/
theorem main14 : (G E14 17).Connected ∧ (Cocomp E14 s14 ∧ s14.Perm (List.range 17)) ∧
    (lexPlus E14 17)^[14] s14 = s14 ∧
    ∀ k, 0 < k → k < 14 → (lexPlus E14 17)^[k] s14 ≠ s14 :=
  ⟨connected_of_tree E14 17 (by norm_num) par14 dep14 tree14, cocomp14, per14,
    least_period _ _ 14 (by norm_num) per14 div14⟩

/-! ## LexCycle 16 (18 vertices, graph6 `QwCWw|]bZRfNtfZfs~zf~mn|V|g`) -/

def E16 : List (ℕ × ℕ) := [(0,1),(0,2),(0,9),(0,12),(0,14),(0,16),(1,2),(1,8),(1,10),(1,12),(1,13),(1,15),(1,17),(2,10),(2,11),(2,13),(2,14),(2,15),(2,16),(3,4),(3,5),(3,6),(3,7),(3,8),(3,11),(3,12),(3,15),(3,16),(3,17),(4,5),(4,6),(4,7),(4,8),(4,9),(4,10),(4,11),(4,13),(4,16),(5,6),(5,7),(5,8),(5,9),(5,12),(5,13),(5,14),(5,17),(6,7),(6,8),(6,12),(6,13),(6,14),(6,15),(6,16),(6,17),(7,9),(7,10),(7,11),(7,14),(7,15),(7,17),(8,9),(8,10),(8,11),(8,14),(8,15),(8,16),(8,17),(9,10),(9,11),(9,12),(9,13),(9,14),(9,15),(9,16),(9,17),(10,11),(10,12),(10,13),(10,14),(10,15),(10,16),(10,17),(11,12),(11,13),(11,14),(11,15),(11,16),(11,17),(12,13),(12,14),(12,15),(12,16),(13,14),(13,15),(13,16),(13,17),(14,15),(14,16),(14,17),(15,16),(16,17)]
def s16 : List ℕ := [4, 3, 7, 5, 6, 11, 8, 16, 9, 10, 13, 17, 15, 12, 14, 2, 1, 0]
def par16 : List ℕ := [0, 0, 0, 12, 9, 9, 12, 9, 1, 0, 1, 2, 0, 1, 0, 1, 0, 1]
def dep16 : List ℕ := [0, 1, 1, 2, 2, 2, 2, 2, 2, 1, 2, 2, 1, 2, 1, 2, 1, 2]

set_option maxRecDepth 100000 in
theorem cocomp16 : Cocomp E16 s16 ∧ s16.Perm (List.range 18) := by decide +kernel

set_option maxRecDepth 100000 in
theorem tree16 : treeOK E16 18 par16 dep16 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem per16 : (lexPlus E16 18)^[16] s16 = s16 := by decide +kernel

set_option maxRecDepth 100000 in
theorem div16 : ∀ d ∈ (Nat.divisors 16).erase 16, (lexPlus E16 18)^[d] s16 ≠ s16 := by
  decide +kernel

/-- Connected cocomparability graph whose LexBFS⁺ sweeps from `s16` have least period 16. -/
theorem main16 : (G E16 18).Connected ∧ (Cocomp E16 s16 ∧ s16.Perm (List.range 18)) ∧
    (lexPlus E16 18)^[16] s16 = s16 ∧
    ∀ k, 0 < k → k < 16 → (lexPlus E16 18)^[k] s16 ≠ s16 :=
  ⟨connected_of_tree E16 18 (by norm_num) par16 dep16 tree16, cocomp16, per16,
    least_period _ _ 16 (by norm_num) per16 div16⟩

/-! ## LexCycle 18 (19 vertices, graph6 `RwCWw|]bZRfNtfZfs~zf~mn|V|kr~w`) -/

def E18 : List (ℕ × ℕ) := [(0,1),(0,2),(0,9),(0,12),(0,14),(0,16),(0,18),(1,2),(1,8),(1,10),(1,12),(1,13),(1,15),(1,17),(2,10),(2,11),(2,13),(2,14),(2,15),(2,16),(3,4),(3,5),(3,6),(3,7),(3,8),(3,11),(3,12),(3,15),(3,16),(3,17),(3,18),(4,5),(4,6),(4,7),(4,8),(4,9),(4,10),(4,11),(4,13),(4,16),(4,18),(5,6),(5,7),(5,8),(5,9),(5,12),(5,13),(5,14),(5,17),(6,7),(6,8),(6,12),(6,13),(6,14),(6,15),(6,16),(6,17),(7,9),(7,10),(7,11),(7,14),(7,15),(7,17),(7,18),(8,9),(8,10),(8,11),(8,14),(8,15),(8,16),(8,17),(8,18),(9,10),(9,11),(9,12),(9,13),(9,14),(9,15),(9,16),(9,17),(9,18),(10,11),(10,12),(10,13),(10,14),(10,15),(10,16),(10,17),(10,18),(11,12),(11,13),(11,14),(11,15),(11,16),(11,17),(11,18),(12,13),(12,14),(12,15),(12,16),(12,18),(13,14),(13,15),(13,16),(13,17),(13,18),(14,15),(14,16),(14,17),(14,18),(15,16),(15,18),(16,17),(16,18),(17,18)]
def s18 : List ℕ := [4, 3, 7, 5, 6, 11, 18, 8, 16, 9, 10, 13, 17, 15, 12, 14, 2, 0, 1]
def par18 : List ℕ := [0, 0, 0, 12, 9, 9, 12, 9, 1, 0, 1, 2, 0, 1, 0, 1, 0, 1, 0]
def dep18 : List ℕ := [0, 1, 1, 2, 2, 2, 2, 2, 2, 1, 2, 2, 1, 2, 1, 2, 1, 2, 1]

set_option maxRecDepth 100000 in
theorem cocomp18 : Cocomp E18 s18 ∧ s18.Perm (List.range 19) := by decide +kernel

set_option maxRecDepth 100000 in
theorem tree18 : treeOK E18 19 par18 dep18 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem per18 : (lexPlus E18 19)^[18] s18 = s18 := by decide +kernel

set_option maxRecDepth 100000 in
theorem div18 : ∀ d ∈ (Nat.divisors 18).erase 18, (lexPlus E18 19)^[d] s18 ≠ s18 := by
  decide +kernel

/-- Connected cocomparability graph whose LexBFS⁺ sweeps from `s18` have least period 18. -/
theorem main18 : (G E18 19).Connected ∧ (Cocomp E18 s18 ∧ s18.Perm (List.range 19)) ∧
    (lexPlus E18 19)^[18] s18 = s18 ∧
    ∀ k, 0 < k → k < 18 → (lexPlus E18 19)^[k] s18 ≠ s18 :=
  ⟨connected_of_tree E18 19 (by norm_num) par18 dep18 tree18, cocomp18, per18,
    least_period _ _ 18 (by norm_num) per18 div18⟩

/-! ## LexCycle 20 (23 vertices, graph6 `VwCWw|]bZRfNtfZfs~zf~mn|V|kr~~@]hl~}WCir?dU?`) -/

def E20 : List (ℕ × ℕ) := [(0,1),(0,2),(0,9),(0,12),(0,14),(0,16),(0,18),(0,19),(1,2),(1,8),(1,10),(1,12),(1,13),(1,15),(1,17),(1,19),(1,20),(1,21),(1,22),(2,10),(2,11),(2,13),(2,14),(2,15),(2,16),(2,19),(2,20),(2,21),(2,22),(3,4),(3,5),(3,6),(3,7),(3,8),(3,11),(3,12),(3,15),(3,16),(3,17),(3,18),(4,5),(4,6),(4,7),(4,8),(4,9),(4,10),(4,11),(4,13),(4,16),(4,18),(4,20),(5,6),(5,7),(5,8),(5,9),(5,12),(5,13),(5,14),(5,17),(5,20),(6,7),(6,8),(6,12),(6,13),(6,14),(6,15),(6,16),(6,17),(7,9),(7,10),(7,11),(7,14),(7,15),(7,17),(7,18),(7,20),(8,9),(8,10),(8,11),(8,14),(8,15),(8,16),(8,17),(8,18),(8,19),(8,20),(9,10),(9,11),(9,12),(9,13),(9,14),(9,15),(9,16),(9,17),(9,18),(9,20),(9,21),(9,22),(10,11),(10,12),(10,13),(10,14),(10,15),(10,16),(10,17),(10,18),(10,19),(10,20),(11,12),(11,13),(11,14),(11,15),(11,16),(11,17),(11,18),(11,19),(11,20),(12,13),(12,14),(12,15),(12,16),(12,18),(12,19),(12,20),(12,21),(12,22),(13,14),(13,15),(13,16),(13,17),(13,18),(13,19),(13,20),(14,15),(14,16),(14,17),(14,18),(14,20),(14,21),(14,22),(15,16),(15,18),(15,19),(15,20),(16,17),(16,18),(16,20),(16,21),(16,22),(17,18),(17,19),(17,20),(18,20),(18,21),(18,22),(19,21),(19,22)]
def s20 : List ℕ := [4, 7, 5, 3, 6, 9, 20, 11, 18, 10, 8, 13, 16, 17, 14, 15, 12, 0, 22, 21, 2, 1, 19]
def par20 : List ℕ := [0, 0, 0, 12, 9, 9, 12, 9, 1, 0, 1, 2, 0, 1, 0, 1, 0, 1, 0, 0, 1, 1, 1]
def dep20 : List ℕ := [0, 1, 1, 2, 2, 2, 2, 2, 2, 1, 2, 2, 1, 2, 1, 2, 1, 2, 1, 1, 2, 2, 2]

set_option maxRecDepth 100000 in
theorem cocomp20 : Cocomp E20 s20 ∧ s20.Perm (List.range 23) := by decide +kernel

set_option maxRecDepth 100000 in
theorem tree20 : treeOK E20 23 par20 dep20 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem per20 : (lexPlus E20 23)^[20] s20 = s20 := by decide +kernel

set_option maxRecDepth 100000 in
theorem div20 : ∀ d ∈ (Nat.divisors 20).erase 20, (lexPlus E20 23)^[d] s20 ≠ s20 := by
  decide +kernel

/-- Connected cocomparability graph whose LexBFS⁺ sweeps from `s20` have least period 20. -/
theorem main20 : (G E20 23).Connected ∧ (Cocomp E20 s20 ∧ s20.Perm (List.range 23)) ∧
    (lexPlus E20 23)^[20] s20 = s20 ∧
    ∀ k, 0 < k → k < 20 → (lexPlus E20 23)^[k] s20 ≠ s20 :=
  ⟨connected_of_tree E20 23 (by norm_num) par20 dep20 tree20, cocomp20, per20,
    least_period _ _ 20 (by norm_num) per20 div20⟩

/-! ## LexCycle 22 (23 vertices, graph6 `VwCWw|]bZRfNtfZfs~zf~mn|V|kr~~@]hl~}wIt}Z^|?`) -/

def E22 : List (ℕ × ℕ) := [(0,1),(0,2),(0,9),(0,12),(0,14),(0,16),(0,18),(0,19),(0,21),(0,22),(1,2),(1,8),(1,10),(1,12),(1,13),(1,15),(1,17),(1,19),(1,20),(1,21),(1,22),(2,10),(2,11),(2,13),(2,14),(2,15),(2,16),(2,19),(2,20),(2,21),(3,4),(3,5),(3,6),(3,7),(3,8),(3,11),(3,12),(3,15),(3,16),(3,17),(3,18),(4,5),(4,6),(4,7),(4,8),(4,9),(4,10),(4,11),(4,13),(4,16),(4,18),(4,20),(4,22),(5,6),(5,7),(5,8),(5,9),(5,12),(5,13),(5,14),(5,17),(5,20),(5,22),(6,7),(6,8),(6,12),(6,13),(6,14),(6,15),(6,16),(6,17),(7,9),(7,10),(7,11),(7,14),(7,15),(7,17),(7,18),(7,20),(7,22),(8,9),(8,10),(8,11),(8,14),(8,15),(8,16),(8,17),(8,18),(8,19),(8,20),(8,21),(8,22),(9,10),(9,11),(9,12),(9,13),(9,14),(9,15),(9,16),(9,17),(9,18),(9,20),(10,11),(10,12),(10,13),(10,14),(10,15),(10,16),(10,17),(10,18),(10,19),(10,20),(10,21),(10,22),(11,12),(11,13),(11,14),(11,15),(11,16),(11,17),(11,18),(11,19),(11,20),(11,22),(12,13),(12,14),(12,15),(12,16),(12,18),(12,19),(12,20),(12,21),(12,22),(13,14),(13,15),(13,16),(13,17),(13,18),(13,19),(13,20),(13,21),(13,22),(14,15),(14,16),(14,17),(14,18),(14,20),(14,22),(15,16),(15,18),(15,19),(15,20),(15,21),(15,22),(16,17),(16,18),(16,20),(16,22),(17,18),(17,19),(17,20),(17,21),(17,22),(18,20),(18,21),(18,22),(19,21),(20,21),(20,22)]
def s22 : List ℕ := [4, 7, 3, 6, 5, 11, 18, 9, 20, 22, 10, 8, 16, 13, 17, 15, 14, 12, 2, 19, 0, 21, 1]
def par22 : List ℕ := [0, 0, 0, 12, 9, 9, 12, 9, 1, 0, 1, 2, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 0]
def dep22 : List ℕ := [0, 1, 1, 2, 2, 2, 2, 2, 2, 1, 2, 2, 1, 2, 1, 2, 1, 2, 1, 1, 2, 1, 1]

set_option maxRecDepth 100000 in
theorem cocomp22 : Cocomp E22 s22 ∧ s22.Perm (List.range 23) := by decide +kernel

set_option maxRecDepth 100000 in
theorem tree22 : treeOK E22 23 par22 dep22 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem per22 : (lexPlus E22 23)^[22] s22 = s22 := by decide +kernel

set_option maxRecDepth 100000 in
theorem div22 : ∀ d ∈ (Nat.divisors 22).erase 22, (lexPlus E22 23)^[d] s22 ≠ s22 := by
  decide +kernel

/-- Connected cocomparability graph whose LexBFS⁺ sweeps from `s22` have least period 22. -/
theorem main22 : (G E22 23).Connected ∧ (Cocomp E22 s22 ∧ s22.Perm (List.range 23)) ∧
    (lexPlus E22 23)^[22] s22 = s22 ∧
    ∀ k, 0 < k → k < 22 → (lexPlus E22 23)^[k] s22 ≠ s22 :=
  ⟨connected_of_tree E22 23 (by norm_num) par22 dep22 tree22, cocomp22, per22,
    least_period _ _ 22 (by norm_num) per22 div22⟩

/-! ## LexCycle 24 (23 vertices, graph6 `VwCWw|]bZRfNtfZfs~zf~mn|V|kr~~@]hl~}wC_qV~~_`) -/

def E24 : List (ℕ × ℕ) := [(0,1),(0,2),(0,9),(0,12),(0,14),(0,16),(0,18),(0,19),(0,21),(1,2),(1,8),(1,10),(1,12),(1,13),(1,15),(1,17),(1,19),(1,20),(1,21),(1,22),(2,10),(2,11),(2,13),(2,14),(2,15),(2,16),(2,19),(2,20),(2,21),(3,4),(3,5),(3,6),(3,7),(3,8),(3,11),(3,12),(3,15),(3,16),(3,17),(3,18),(4,5),(4,6),(4,7),(4,8),(4,9),(4,10),(4,11),(4,13),(4,16),(4,18),(4,20),(4,22),(5,6),(5,7),(5,8),(5,9),(5,12),(5,13),(5,14),(5,17),(5,20),(6,7),(6,8),(6,12),(6,13),(6,14),(6,15),(6,16),(6,17),(6,22),(7,9),(7,10),(7,11),(7,14),(7,15),(7,17),(7,18),(7,20),(7,22),(8,9),(8,10),(8,11),(8,14),(8,15),(8,16),(8,17),(8,18),(8,19),(8,20),(8,22),(9,10),(9,11),(9,12),(9,13),(9,14),(9,15),(9,16),(9,17),(9,18),(9,20),(9,21),(9,22),(10,11),(10,12),(10,13),(10,14),(10,15),(10,16),(10,17),(10,18),(10,19),(10,20),(10,22),(11,12),(11,13),(11,14),(11,15),(11,16),(11,17),(11,18),(11,19),(11,20),(11,22),(12,13),(12,14),(12,15),(12,16),(12,18),(12,19),(12,20),(12,21),(12,22),(13,14),(13,15),(13,16),(13,17),(13,18),(13,19),(13,20),(13,22),(14,15),(14,16),(14,17),(14,18),(14,20),(14,22),(15,16),(15,18),(15,19),(15,20),(15,22),(16,17),(16,18),(16,20),(16,22),(17,18),(17,19),(17,20),(17,22),(18,20),(18,21),(18,22),(19,21),(19,22),(20,22),(21,22)]
def s24 : List ℕ := [4, 3, 7, 5, 6, 11, 18, 8, 16, 20, 9, 22, 10, 13, 17, 15, 12, 14, 19, 2, 0, 21, 1]
def par24 : List ℕ := [0, 0, 0, 12, 9, 9, 12, 9, 1, 0, 1, 2, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1]
def dep24 : List ℕ := [0, 1, 1, 2, 2, 2, 2, 2, 2, 1, 2, 2, 1, 2, 1, 2, 1, 2, 1, 1, 2, 1, 2]

set_option maxRecDepth 100000 in
theorem cocomp24 : Cocomp E24 s24 ∧ s24.Perm (List.range 23) := by decide +kernel

set_option maxRecDepth 100000 in
theorem tree24 : treeOK E24 23 par24 dep24 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem per24 : (lexPlus E24 23)^[24] s24 = s24 := by decide +kernel

set_option maxRecDepth 100000 in
theorem div24 : ∀ d ∈ (Nat.divisors 24).erase 24, (lexPlus E24 23)^[d] s24 ≠ s24 := by
  decide +kernel

/-- Connected cocomparability graph whose LexBFS⁺ sweeps from `s24` have least period 24. -/
theorem main24 : (G E24 23).Connected ∧ (Cocomp E24 s24 ∧ s24.Perm (List.range 23)) ∧
    (lexPlus E24 23)^[24] s24 = s24 ∧
    ∀ k, 0 < k → k < 24 → (lexPlus E24 23)^[k] s24 ≠ s24 :=
  ⟨connected_of_tree E24 23 (by norm_num) par24 dep24 tree24, cocomp24, per24,
    least_period _ _ 24 (by norm_num) per24 div24⟩

/-! ## LexCycle 90 (36 vertices, union of the 18 and 10 examples plus a universal vertex) -/

def E90 : List (ℕ × ℕ) := [(0,1),(0,2),(0,9),(0,12),(0,14),(0,16),(0,18),(0,35),(1,2),(1,8),(1,10),(1,12),(1,13),(1,15),(1,17),(1,35),(2,10),(2,11),(2,13),(2,14),(2,15),(2,16),(2,35),(3,4),(3,5),(3,6),(3,7),(3,8),(3,11),(3,12),(3,15),(3,16),(3,17),(3,18),(3,35),(4,5),(4,6),(4,7),(4,8),(4,9),(4,10),(4,11),(4,13),(4,16),(4,18),(4,35),(5,6),(5,7),(5,8),(5,9),(5,12),(5,13),(5,14),(5,17),(5,35),(6,7),(6,8),(6,12),(6,13),(6,14),(6,15),(6,16),(6,17),(6,35),(7,9),(7,10),(7,11),(7,14),(7,15),(7,17),(7,18),(7,35),(8,9),(8,10),(8,11),(8,14),(8,15),(8,16),(8,17),(8,18),(8,35),(9,10),(9,11),(9,12),(9,13),(9,14),(9,15),(9,16),(9,17),(9,18),(9,35),(10,11),(10,12),(10,13),(10,14),(10,15),(10,16),(10,17),(10,18),(10,35),(11,12),(11,13),(11,14),(11,15),(11,16),(11,17),(11,18),(11,35),(12,13),(12,14),(12,15),(12,16),(12,18),(12,35),(13,14),(13,15),(13,16),(13,17),(13,18),(13,35),(14,15),(14,16),(14,17),(14,18),(14,35),(15,16),(15,18),(15,35),(16,17),(16,18),(16,35),(17,18),(17,35),(18,35),(19,21),(19,24),(19,28),(19,30),(19,32),(19,34),(19,35),(20,22),(20,23),(20,25),(20,26),(20,29),(20,30),(20,34),(20,35),(21,24),(21,27),(21,30),(21,31),(21,33),(21,35),(22,23),(22,25),(22,26),(22,27),(22,32),(22,33),(22,34),(22,35),(23,25),(23,26),(23,30),(23,31),(23,32),(23,34),(23,35),(24,28),(24,29),(24,31),(24,32),(24,33),(24,35),(25,26),(25,28),(25,29),(25,32),(25,33),(25,35),(26,27),(26,28),(26,29),(26,31),(26,33),(26,35),(27,28),(27,29),(27,30),(27,31),(27,32),(27,33),(27,34),(27,35),(28,29),(28,30),(28,31),(28,32),(28,33),(28,34),(28,35),(29,30),(29,31),(29,32),(29,33),(29,34),(29,35),(30,31),(30,32),(30,33),(30,35),(31,32),(31,33),(31,34),(31,35),(32,33),(32,34),(32,35),(33,34),(33,35),(34,35)]
def s90 : List ℕ := [1, 0, 2, 35, 12, 15, 13, 10, 8, 17, 14, 16, 9, 18, 11, 6, 3, 5, 7, 4, 22, 26, 25, 20, 23, 33, 27, 32, 34, 29, 28, 31, 30, 21, 24, 19]
def par90 : List ℕ := [0, 0, 0, 12, 9, 9, 12, 9, 1, 0, 1, 2, 0, 1, 0, 1, 0, 1, 0, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 35, 0]
def dep90 : List ℕ := [0, 1, 1, 2, 2, 2, 2, 2, 2, 1, 2, 2, 1, 2, 1, 2, 1, 2, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1]

set_option maxRecDepth 100000 in
theorem cocomp90 : Cocomp E90 s90 ∧ s90.Perm (List.range 36) := by decide +kernel

set_option maxRecDepth 100000 in
theorem tree90 : treeOK E90 36 par90 dep90 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem per90 : (lexPlus E90 36)^[90] s90 = s90 := by decide +kernel

set_option maxRecDepth 100000 in
theorem div90 : ∀ d ∈ (Nat.divisors 90).erase 90, (lexPlus E90 36)^[d] s90 ≠ s90 := by
  decide +kernel

/-- Connected cocomparability graph whose LexBFS⁺ sweeps from `s90` have least period 90. -/
theorem main90 : (G E90 36).Connected ∧ (Cocomp E90 s90 ∧ s90.Perm (List.range 36)) ∧
    (lexPlus E90 36)^[90] s90 = s90 ∧
    ∀ k, 0 < k → k < 90 → (lexPlus E90 36)^[k] s90 ≠ s90 :=
  ⟨connected_of_tree E90 36 (by norm_num) par90 dep90 tree90, cocomp90, per90,
    least_period _ _ 90 (by norm_num) per90 div90⟩

end LongCycles

#print axioms LongCycles.main4
#print axioms LongCycles.main6
#print axioms LongCycles.main8
#print axioms LongCycles.main10
#print axioms LongCycles.main12
#print axioms LongCycles.main14
#print axioms LongCycles.main16
#print axioms LongCycles.main18
#print axioms LongCycles.main20
#print axioms LongCycles.main22
#print axioms LongCycles.main24
#print axioms LongCycles.main90
