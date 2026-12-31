import KnuthLeaper.NatTour

/-! An explicit closed leaper tour on the 12k × (2k+1) board, k ≥ 3. -/

namespace KL

open List

/-- Upward zigzag: rows y0, y0+1, …, y0+m-1, columns alternating xa, xb. -/
def zu (xa xb y0 m : ℕ) : List (ℕ × ℕ) := (range m).map (fun i => (if i % 2 = 0 then xa else xb, y0 + i))
/-- Downward zigzag: rows y0, y0-1, …, y0-m+1. -/
def zd (xa xb y0 m : ℕ) : List (ℕ × ℕ) := (range m).map (fun i => (if i % 2 = 0 then xa else xb, y0 - i))

lemma mem_zu {xa xb y0 m : ℕ} {p : ℕ × ℕ} : p ∈ zu xa xb y0 m ↔
    y0 ≤ p.2 ∧ p.2 < y0 + m ∧ (((p.2 - y0) % 2 = 0 ∧ p.1 = xa) ∨ ((p.2 - y0) % 2 = 1 ∧ p.1 = xb)) := by
  obtain ⟨x, y⟩ := p
  simp only [zu, mem_map, mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨i, hi, h1, h2⟩; subst h2; split_ifs at h1 <;> omega
  · intro h; refine ⟨y - y0, by omega, ?_, by omega⟩; split_ifs <;> omega

lemma mem_zd {xa xb y0 m : ℕ} (hm : m ≤ y0 + 1) {p : ℕ × ℕ} : p ∈ zd xa xb y0 m ↔
    p.2 ≤ y0 ∧ y0 < p.2 + m ∧ (((y0 - p.2) % 2 = 0 ∧ p.1 = xa) ∨ ((y0 - p.2) % 2 = 1 ∧ p.1 = xb)) := by
  obtain ⟨x, y⟩ := p
  simp only [zd, mem_map, mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨i, hi, h1, h2⟩; subst h2; split_ifs at h1 <;> omega
  · intro h; refine ⟨y0 - y, by omega, ?_, by omega⟩; split_ifs <;> omega

/-- Points along a row-0/row-q sweep: x = x0 + i (dir up) with row r0 at even i. -/
def sweepU (x0 r0 r1 m : ℕ) : List (ℕ × ℕ) := (range m).map (fun i => (x0 + i, if i % 2 = 0 then r0 else r1))
def sweepD (x0 r0 r1 m : ℕ) : List (ℕ × ℕ) := (range m).map (fun i => (x0 - i, if i % 2 = 0 then r0 else r1))

lemma mem_sweepU {x0 r0 r1 m : ℕ} {p : ℕ × ℕ} : p ∈ sweepU x0 r0 r1 m ↔
    x0 ≤ p.1 ∧ p.1 < x0 + m ∧ (((p.1 - x0) % 2 = 0 ∧ p.2 = r0) ∨ ((p.1 - x0) % 2 = 1 ∧ p.2 = r1)) := by
  obtain ⟨x, y⟩ := p
  simp only [sweepU, mem_map, mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨i, hi, h1, h2⟩; subst h1; split_ifs at h2 <;> omega
  · intro h; refine ⟨x - x0, by omega, by omega, ?_⟩; split_ifs <;> omega

lemma mem_sweepD {x0 r0 r1 m : ℕ} (hm : m ≤ x0 + 1) {p : ℕ × ℕ} : p ∈ sweepD x0 r0 r1 m ↔
    p.1 ≤ x0 ∧ x0 < p.1 + m ∧ (((x0 - p.1) % 2 = 0 ∧ p.2 = r0) ∨ ((x0 - p.1) % 2 = 1 ∧ p.2 = r1)) := by
  obtain ⟨x, y⟩ := p
  simp only [sweepD, mem_map, mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨i, hi, h1, h2⟩; subst h1; split_ifs at h2 <;> omega
  · intro h; refine ⟨x0 - x, by omega, by omega, ?_⟩; split_ifs <;> omega

section pieces
variable (q : ℕ)

def unitV (c : ℕ) : List (ℕ × ℕ) :=
  zd (3*q+c) (2*q+c) q 2 ++ zd (q+c) c q (q+1) ++ zu (2*q+c) (3*q+c) 1 (q-2) ++
    zd (4*q+c) (5*q+c) (q-1) (q-1) ++ [(3*q+c, 0)]

def unitW (c : ℕ) : List (ℕ × ℕ) :=
  zd (2*q+c) (q+c) q 2 ++ zd c (q+c) (q-2) (q-2) ++ zu (2*q+c) (3*q+c) 2 (q-2) ++
    zd (4*q+c) (5*q+c) q (q+1) ++ zd (3*q+c) (2*q+c) 1 2

def blockV : List (ℕ × ℕ) := (range (q-2)).flatMap (fun i => unitV q (i+1))
def blockW : List (ℕ × ℕ) := (range (q-2)).flatMap (fun i => unitW q (i+1))

def partA : List (ℕ × ℕ) :=
  zu 0 q 0 (q+1) ++ sweepU 1 0 q (q-1) ++ zd q 0 q (q+1) ++ zu (2*q) (3*q) 1 q ++
  zu (3*q-1) (4*q-1) 0 2 ++ zu (5*q-1) (6*q-1) 0 (q+1) ++ sweepU (5*q) 0 q (q-1) ++
  zd (6*q-1) (5*q-1) q (q+1) ++ sweepD (6*q-2) q 0 (q-2) ++ zd (5*q) (4*q) q q ++ [(3*q, 0)]

def partB : List (ℕ × ℕ) :=
  [(4*q-1, q)] ++ zu (4*q) (5*q) 0 (q+1) ++ zu (4*q-1) (3*q-1) 0 q ++ zd (2*q-1) (q-1) q (q+1) ++
  zd (2*q) (3*q) q (q+1)

def partC : List (ℕ × ℕ) :=
  zd (3*q-1) (4*q-1) q (q-1) ++ zu (2*q-1) (q-1) 1 q ++ sweepD (q-2) 0 q (q-2)

def tourList : List (ℕ × ℕ) := partA q ++ blockV q ++ partB q ++ blockW q ++ partC q

end pieces

end KL
