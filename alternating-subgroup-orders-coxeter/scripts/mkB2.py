exec(open('mk2.py').read())
c=Case(typeB(3),2,['a','b','a⁻¹','b⁻¹'])
hdr="""/-- Type `B₃` realised as the signed permutations of `{±1, ±2, ±3}`, i.e. permutations of
`Fin 6` (`i` stands for `+(i+1)`, `i+3` for `-(i+1)`): `t₀` changes the sign of the first
coordinate, `t₁, t₂` swap neighbouring coordinates, so `m(t₀,t₁) = 4`, `m(t₁,t₂) = 3`,
`m(t₀,t₂) = 2`. The distinguished generator is the end node `s₀ := t₂` (`m(t₁,t₂) = 3`, so
it is not evenly-laced). -/
abbrev G := Perm (Fin 6)
def t0 : G := swap 0 3
def t1 : G := swap 0 1 * swap 3 4
def t2 : G := swap 1 2 * swap 4 5
def s0 : G := t2
/-- Bourbaki's generators `r_s = s₀ s` of the alternating subgroup. -/
def a : G := s0 * t0
def b : G := s0 * t1"""
out=common(c,'B3',hdr)
E=Emit(c,None)
p257=q257(E,'B3'); p264=q264(E,'B3'); p262=q262(E,'B3')
res={o:E.notgraded(o,'B3') for o in 'LRS'}
# jump cover in strong order
cov=E.covers('S'); jc=[(w,y) for w in c.Wp for y in cov[w] if c.L[y]>=c.L[w]+2][0]
jn=E.coverproof('S',*jc)
n=c.name
body='\n\n'.join(E.out)
nm={o:res[o] for o in 'LRS'}
fin=f"""

/-- **Question 2.6.3: no.** Each of the three orders has maximal chains of two different
lengths, and the strong order has a cover along which `ℓ` rises by `{c.L[jc[1]]-c.L[jc[0]]}`. -/
theorem q263_false_B3 :
    (IsMaxChain (leLW gens ell) {nm['L'][0]} ∧ IsMaxChain (leLW gens ell) {nm['L'][1]} ∧ {nm['L'][0]}.length ≠ {nm['L'][1]}.length) ∧
    (IsMaxChain (leRW gens ell) {nm['R'][0]} ∧ IsMaxChain (leRW gens ell) {nm['R'][1]} ∧ {nm['R'][0]}.length ≠ {nm['R'][1]}.length) ∧
    (IsMaxChain (leLS gens ell) {nm['S'][0]} ∧ IsMaxChain (leLS gens ell) {nm['S'][1]} ∧ {nm['S'][0]}.length ≠ {nm['S'][1]}.length) ∧
    IsCover (leLS gens ell) {n(jc[0])} {n(jc[1])} ∧ ell {n(jc[1])} = ell {n(jc[0])} + {c.L[jc[1]]-c.L[jc[0]]} :=
  ⟨⟨{nm['L'][0]}_max, {nm['L'][1]}_max, by decide⟩, ⟨{nm['R'][0]}_max, {nm['R'][1]}_max, by decide⟩,
    ⟨{nm['S'][0]}_max, {nm['S'][1]}_max, by decide⟩, {jn}, by decide⟩

/-- **All four questions fail for one Coxeter system and one choice of `s₀`:** `B₃` with `s₀` the
end node joined to its neighbour by `m = 3`. -/
theorem all_four_B3 :
    ({n(p257[0])} ≠ {n(p257[1])} ∧ PL gens ell {n(p257[0])} = PL gens ell {n(p257[1])}) ∧
    (PL gens ell {n(p262[0])} ⊆ PL gens ell {n(p262[1])} ∧ ¬ leRW gens ell {n(p262[0])} {n(p262[1])}) ∧
    (IsMaxChain (leLS gens ell) {nm['S'][0]} ∧ IsMaxChain (leLS gens ell) {nm['S'][1]} ∧ {nm['S'][0]}.length ≠ {nm['S'][1]}.length) ∧
    (¬ ∃ m, leLW gens ell m {n(p264[0])} ∧ leLW gens ell m {n(p264[1])} ∧
      ∀ z, leLW gens ell z {n(p264[0])} → leLW gens ell z {n(p264[1])} → leLW gens ell z m) :=
  ⟨q257_false_B3, q262_false_B3, q263_false_B3.2.2.1, q264_false_B3⟩

end B3
"""
words=lambda w:' '.join(c.gn[i] for i in c.wd[w]) or 'e'
print('257',words(p257[0]),'|',words(p257[1]));print('262',words(p262[0]),'|',words(p262[1]));print('264',words(p264[0]),'|',words(p264[1]))
print('chains',{o:(res[o][2],res[o][3]) for o in 'LRS'},'jump',words(jc[0]),'->',words(jc[1]),c.L[jc[0]],c.L[jc[1]])
gl='\n'.join(f'-- {n(w)} = {words(w)}' for w in c.Wp)
open('lean/B3b.lean','w').write(out+'\n'+body+fin)
