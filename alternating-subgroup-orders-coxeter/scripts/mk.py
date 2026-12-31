exec(open('gen.py').read())
def common(c, ns, header):
    gn=c.gn
    pal_cases=[]
    for p in c.P:
        word=c.palword(p)
        if len(word)==1: lst='[%s]'%gn[word[0]]
        else:
            a=gn[word[0]]; inner=', '.join(gn[i] for i in word[1:-1])
            lst='%s :: ([%s] ++ [%s])'%(a,inner,a)
        pal_cases.append('⟨%s, by decide +kernel, %s, by decide +kernel⟩'%(lst,c.palproof(p)))
    n=len(c.P)
    s=f"""
namespace {ns}
open Equiv BRR Relation
{header}
def gens : List G := [{', '.join(gn)}]
{c.lean_elems()}

theorem tt1 : (1 : G) ∈ Wp := by decide
theorem tt0 : ell 1 = 0 := by decide
theorem tstep : ∀ w ∈ Wp, ∀ g ∈ gens, g * w ∈ Wp ∧ ell (g * w) ≤ ell w + 1 := by decide +kernel
theorem tdown : ∀ w ∈ Wp, w ≠ 1 → ∃ g ∈ gens, ∃ v ∈ Wp, w = g * v ∧ ell w = ell v + 1 := by
  decide +kernel

/-- `ell` is the length function `ℓ_{{R ∪ R⁻¹}}` on `W⁺`, and `Wp` lists `W⁺`. -/
theorem ell_spec : (∀ w ∈ Wp, IsWordLen gens w (ell w)) ∧
    ∀ w, w ∈ Wp ↔ ∃ l : List G, (∀ x ∈ l, x ∈ gens) ∧ l.prod = w :=
  len_spec gens ell Wp tt1 tt0 tstep tdown

/-- `Pl` lists exactly the palindromes. -/
theorem pal_of_mem : ∀ p ∈ Pl, Palindrome gens p := by
  intro p hp
  simp only [Pl, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with {'|'.join(['rfl']*n)}
  exacts [{', '.join(pal_cases)}]

theorem mem_of_pal : ∀ p, Palindrome gens p → p ∈ Pl := fun _ hp =>
  pal_mem gens Pl (by decide) (by decide +kernel) hp

theorem pal_iff (p : G) : Palindrome gens p ↔ p ∈ Pl := ⟨mem_of_pal p, pal_of_mem p⟩
"""
    return s
def L(c,ws): return '['+', '.join(c.name(w) for w in ws)+']'
def downset(c,x,step):
    S={x}; ch=True
    while ch:
        ch=False
        for w in list(S):
            for z in step(w):
                if z not in S: S.add(z); ch=True
    return sorted(S,key=lambda w:c.Wp.index(w))
