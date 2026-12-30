import HeitzigNN.HZData
set_option maxRecDepth 100000
namespace Heitzig

def allLt : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | n+1, f => allLt n f && f n

def fld (N j : Nat) : Nat := (N >>> (18*j)) % 262144
def rec (s k : Nat) : Nat := (recs s).getD k 0
def ntr (s : Nat) : Nat := (recs s).length
def tsz (s k : Nat) : Nat := fld (rec s k) 0
def tp (s k i : Nat) : Nat := fld (rec s k) (1+i)
def tc (s k i c : Nat) : Int := (fld (rec s k) (1+s+3*i+c) : Int) - 131072
def sqd (s k i j : Nat) : Int :=
  (tc s k i 0 - tc s k j 0)*(tc s k i 0 - tc s k j 0) +
  (tc s k i 1 - tc s k j 1)*(tc s k i 1 - tc s k j 1) +
  (tc s k i 2 - tc s k j 2)*(tc s k i 2 - tc s k j 2)
/-- adjacency in a parent array -/
def adjP (p : Nat → Nat) (i j : Nat) : Bool :=
  (decide (0 < i) && p i == j) || (decide (0 < j) && p j == i)

def placeOK (s k : Nat) : Bool :=
  tsz s k == s && tp s k 0 == 0 &&
  allLt s (fun i => decide (i = 0) || decide (tp s k i < i)) &&
  allLt s (fun i => allLt s (fun j => decide (i = j) ||
    (if adjP (tp s k) i j then decide (99940009 ≤ sqd s k i j) && decide (sqd s k i j ≤ 100060009)
     else decide (106090000 ≤ sqd s k i j))))

def cfl (C j : Nat) : Nat := (C >>> (11*j)) % 2048
def crt (s k l : Nat) : Nat := ((certs s).getD k []).getD l 0
def ctg (s k l : Nat) : Nat := cfl (crt s k l) 0
def cpi (s k l i : Nat) : Nat := cfl (crt s k l) (1+i)
def csg (s k l i : Nat) : Nat := cfl (crt s k l) (1+(s+1)+i)
/-- parent array after adding a leaf (vertex s) at l -/
def ext (p : Nat → Nat) (s l : Nat) (i : Nat) : Nat := if i < s then p i else l

def certOK (s k l : Nat) : Bool :=
  decide (ctg s k l < ntr (s+1)) &&
  allLt (s+1) (fun i => decide (cpi s k l i < s+1) && decide (csg s k l i < s+1) &&
     csg s k l (cpi s k l i) == i && cpi s k l (csg s k l i) == i) &&
  allLt (s+1) (fun i => decide (i = 0) ||
     adjP (tp (s+1) (ctg s k l)) (cpi s k l i) (cpi s k l (ext (tp s k) s l i))) &&
  allLt (s+1) (fun j => decide (j = 0) ||
     adjP (ext (tp s k) s l) (csg s k l j) (csg s k l (tp (s+1) (ctg s k l) j)))

def treeOK (s k : Nat) : Bool := placeOK s k && (decide (13 ≤ s) || allLt s (certOK s k))

def chunkOK (s a b : Nat) : Bool := allLt b (fun k => decide (k < a) || treeOK s k)


theorem allLt_iff (n : Nat) (f : Nat → Bool) : allLt n f = true ↔ ∀ i, i < n → f i = true := by
  induction n with
  | zero => simp [allLt]
  | succ n ih =>
    simp only [allLt, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h1, h2⟩ i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | h
      · exact h1 i h
      · subst h; exact h2
    · intro h; exact ⟨fun i hi => h i (Nat.lt_succ_of_lt hi), h n (Nat.lt_succ_self n)⟩

theorem chunk_spec {s a b : Nat} (h : chunkOK s a b = true) (k : Nat) (ha : a ≤ k) (hb : k < b) :
    treeOK s k = true := by
  have := (allLt_iff b _).mp h k hb
  simpa [Nat.not_lt.mpr ha] using this

theorem c1_0 : chunkOK 1 0 1 = true := by decide +kernel
theorem ntr1 : ntr 1 = 1 := by decide +kernel
theorem c2_0 : chunkOK 2 0 1 = true := by decide +kernel
theorem ntr2 : ntr 2 = 1 := by decide +kernel
theorem c3_0 : chunkOK 3 0 1 = true := by decide +kernel
theorem ntr3 : ntr 3 = 1 := by decide +kernel
theorem c4_0 : chunkOK 4 0 2 = true := by decide +kernel
theorem ntr4 : ntr 4 = 2 := by decide +kernel
theorem c5_0 : chunkOK 5 0 3 = true := by decide +kernel
theorem ntr5 : ntr 5 = 3 := by decide +kernel
theorem c6_0 : chunkOK 6 0 6 = true := by decide +kernel
theorem ntr6 : ntr 6 = 6 := by decide +kernel
theorem c7_0 : chunkOK 7 0 11 = true := by decide +kernel
theorem ntr7 : ntr 7 = 11 := by decide +kernel
theorem c8_0 : chunkOK 8 0 23 = true := by decide +kernel
theorem ntr8 : ntr 8 = 23 := by decide +kernel
theorem c9_0 : chunkOK 9 0 47 = true := by decide +kernel
theorem ntr9 : ntr 9 = 47 := by decide +kernel
theorem c10_0 : chunkOK 10 0 106 = true := by decide +kernel
theorem ntr10 : ntr 10 = 106 := by decide +kernel
theorem c11_0 : chunkOK 11 0 235 = true := by decide +kernel
theorem ntr11 : ntr 11 = 235 := by decide +kernel
theorem c12_0 : chunkOK 12 0 150 = true := by decide +kernel
theorem c12_150 : chunkOK 12 150 300 = true := by decide +kernel
theorem c12_300 : chunkOK 12 300 450 = true := by decide +kernel
theorem c12_450 : chunkOK 12 450 551 = true := by decide +kernel
theorem ntr12 : ntr 12 = 551 := by decide +kernel
theorem c13_0 : chunkOK 13 0 150 = true := by decide +kernel
theorem c13_150 : chunkOK 13 150 300 = true := by decide +kernel
theorem c13_300 : chunkOK 13 300 450 = true := by decide +kernel
theorem c13_450 : chunkOK 13 450 600 = true := by decide +kernel
theorem c13_600 : chunkOK 13 600 750 = true := by decide +kernel
theorem c13_750 : chunkOK 13 750 900 = true := by decide +kernel
theorem c13_900 : chunkOK 13 900 1050 = true := by decide +kernel
theorem c13_1050 : chunkOK 13 1050 1200 = true := by decide +kernel
theorem c13_1200 : chunkOK 13 1200 1301 = true := by decide +kernel
theorem ntr13 : ntr 13 = 1301 := by decide +kernel

theorem all_ok (s k : Nat) (h1 : 1 ≤ s) (h2 : s ≤ 13) (hk : k < ntr s) : treeOK s k = true := by
  match s, h1, h2 with
  | 1, _, _ =>
    rw [ntr1] at hk
    exact chunk_spec c1_0 k (by omega) hk
  | 2, _, _ =>
    rw [ntr2] at hk
    exact chunk_spec c2_0 k (by omega) hk
  | 3, _, _ =>
    rw [ntr3] at hk
    exact chunk_spec c3_0 k (by omega) hk
  | 4, _, _ =>
    rw [ntr4] at hk
    exact chunk_spec c4_0 k (by omega) hk
  | 5, _, _ =>
    rw [ntr5] at hk
    exact chunk_spec c5_0 k (by omega) hk
  | 6, _, _ =>
    rw [ntr6] at hk
    exact chunk_spec c6_0 k (by omega) hk
  | 7, _, _ =>
    rw [ntr7] at hk
    exact chunk_spec c7_0 k (by omega) hk
  | 8, _, _ =>
    rw [ntr8] at hk
    exact chunk_spec c8_0 k (by omega) hk
  | 9, _, _ =>
    rw [ntr9] at hk
    exact chunk_spec c9_0 k (by omega) hk
  | 10, _, _ =>
    rw [ntr10] at hk
    exact chunk_spec c10_0 k (by omega) hk
  | 11, _, _ =>
    rw [ntr11] at hk
    exact chunk_spec c11_0 k (by omega) hk
  | 12, _, _ =>
    rw [ntr12] at hk
    if h0 : k < 150 then exact chunk_spec c12_0 k (by omega) h0 else
    if h150 : k < 300 then exact chunk_spec c12_150 k (by omega) h150 else
    if h300 : k < 450 then exact chunk_spec c12_300 k (by omega) h300 else
    exact chunk_spec c12_450 k (by omega) hk
  | 13, _, _ =>
    rw [ntr13] at hk
    if h0 : k < 150 then exact chunk_spec c13_0 k (by omega) h0 else
    if h150 : k < 300 then exact chunk_spec c13_150 k (by omega) h150 else
    if h300 : k < 450 then exact chunk_spec c13_300 k (by omega) h300 else
    if h450 : k < 600 then exact chunk_spec c13_450 k (by omega) h450 else
    if h600 : k < 750 then exact chunk_spec c13_600 k (by omega) h600 else
    if h750 : k < 900 then exact chunk_spec c13_750 k (by omega) h750 else
    if h900 : k < 1050 then exact chunk_spec c13_900 k (by omega) h900 else
    if h1050 : k < 1200 then exact chunk_spec c13_1050 k (by omega) h1050 else
    exact chunk_spec c13_1200 k (by omega) hk

end Heitzig