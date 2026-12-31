exec(open('mk.py').read())
c=Case(typeA(3),1,['r1','r3','r1⁻¹','r3⁻¹'])
hdr="""/-- Type `A₃` realised as `S₄` with the adjacent transpositions `s₁, s₂, s₃`; the
distinguished generator is the middle node `s₀ := s₂` (not evenly-laced). -/
abbrev G := Perm (Fin 4)
def s1 : G := swap 0 1
def s2 : G := swap 1 2
def s3 : G := swap 2 3
def s0 : G := s2
/-- Bourbaki's generators `r_s = s₀ s` of the alternating subgroup. -/
def r1 : G := s0 * s1
def r3 : G := s0 * s3"""
out=common(c,'A3',hdr)
Gs=c.G; Lw=c.L
x=mul(Gs[3],Gs[0]); top=c.Wp[-1]
dl=lambda w:[mul(inv(g),w) for g in Gs if Lw[mul(inv(g),w)]==Lw[w]-1]
dr=lambda w:[mul(w,inv(g)) for g in Gs if Lw[mul(w,inv(g))]==Lw[w]-1]
Dx=downset(c,x,dl); Dt=downset(c,top,dl); Dr=downset(c,top,dr)
assert x not in Dt and x not in Dr
n=c.name
out+=f"""
/-- `x = r₁⁻¹ r₃ = r₃⁻¹ r₁` and the top element `r₁ r₃ r₁ = r₃ r₁ r₃`. -/
theorem x_eq : r1⁻¹ * r3 = {n(x)} ∧ r3⁻¹ * r1 = {n(x)} := by decide
theorem top_eq : r1 * r3 * r1 = {n(top)} ∧ r3 * r1 * r3 = {n(top)} := by decide

theorem down_x {{z : G}} (h : leLW gens ell z {n(x)}) : z ∈ {L(c,Dx)} :=
  downL gens ell _ (by decide +kernel) (by decide) h
theorem down_top {{z : G}} (h : leLW gens ell z {n(top)}) : z ∈ {L(c,Dt)} :=
  downL gens ell _ (by decide +kernel) (by decide) h
theorem down_r1 {{z : G}} (h : leLW gens ell z r1) : z ∈ [1, r1] :=
  downL gens ell _ (by decide +kernel) (by decide) h
theorem down_r3 {{z : G}} (h : leLW gens ell z r3) : z ∈ [1, r3] :=
  downL gens ell _ (by decide +kernel) (by decide) h
theorem down_one {{z : G}} (h : leLW gens ell z 1) : z ∈ [(1 : G)] :=
  downL gens ell _ (by decide +kernel) (by decide) h

theorem r1_x : leLW gens ell r1 {n(x)} := ReflTransGen.single ⟨r3⁻¹, by decide, by decide, by decide⟩
theorem r3_x : leLW gens ell r3 {n(x)} := ReflTransGen.single ⟨r1⁻¹, by decide, by decide, by decide⟩
theorem r1_top : leLW gens ell r1 {n(top)} :=
  ReflTransGen.head (b := r3 * r1) ⟨r3, by decide, by decide, by decide⟩
    (ReflTransGen.single ⟨r1, by decide, by decide, by decide⟩)
theorem r3_top : leLW gens ell r3 {n(top)} :=
  ReflTransGen.head (b := r1 * r3) ⟨r1, by decide, by decide, by decide⟩
    (ReflTransGen.single ⟨r3, by decide, by decide, by decide⟩)

/-- **Question 2.6.4 has a negative answer.** For `A₃` with `s₀` the middle node, the left weak
order on `W⁺` is not a meet semilattice: `r₁⁻¹ r₃` and `r₁ r₃ r₁` have no greatest lower bound
(their common lower bounds are `e, r₁, r₃`). -/
theorem not_meet_semilattice :
    ¬ ∃ m, leLW gens ell m (r1⁻¹ * r3) ∧ leLW gens ell m (r1 * r3 * r1) ∧
      ∀ z, leLW gens ell z (r1⁻¹ * r3) → leLW gens ell z (r1 * r3 * r1) → leLW gens ell z m := by
  rw [x_eq.1, top_eq.1]
  rintro ⟨m, hmx, hmt, hmax⟩
  have h1 := hmax r1 r1_x r1_top
  have h3 := hmax r3 r3_x r3_top
  have hm := down_x hmx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · have := down_one h1; revert this; decide
  · have := down_r1 h3; revert this; decide
  · have := down_r3 h1; revert this; decide
  · have := down_top hmt; revert this; decide

theorem rdown_top {{z : G}} (h : leRW gens ell z {n(top)}) : z ∈ {L(c,Dr)} :=
  downR gens ell _ (by decide +kernel) (by decide) h

/-- **Question 2.6.2 has a negative answer** (same example): `P_L(r₁⁻¹ r₃) ⊆ P_L(r₁ r₃ r₁)`, but
`r₁⁻¹ r₃` is not below `r₁ r₃ r₁` in the right weak order. -/
theorem q262_false :
    PL gens ell (r1⁻¹ * r3) ⊆ PL gens ell (r1 * r3 * r1) ∧ ¬ leRW gens ell (r1⁻¹ * r3) (r1 * r3 * r1) := by
  rw [x_eq.1, top_eq.1]
  refine ⟨fun p ⟨hp, hl⟩ => ⟨hp, ?_⟩, fun h => ?_⟩
  · have hm := mem_of_pal p hp
    have key : ∀ q ∈ Pl, ell (q * {n(x)}) < ell {n(x)} → ell (q * {n(top)}) < ell {n(top)} := by
      decide +kernel
    exact key p hm hl
  · have := rdown_top h; revert this; decide

end A3
"""
open('lean/A3.lean','w').write(out)
