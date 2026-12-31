exec(open('mk2.py').read())
c=Case(typeA(3),1,['r1','r3','r1⁻¹','r3⁻¹'])
hdr=open('mkA.py').read().split('hdr="""')[1].split('"""')[0]
out=common(c,'A3',hdr)
E=Emit(c,None)
x,y=q264(E,'A3'); v,u=q262(E,'A3')
res={o:E.notgraded(o,'A3') for o in 'LRS'}
body='\n\n'.join(E.out)
n=c.name
names={o:res[o] for o in 'LRS'}
head=f"""
theorem names_A3 : r1⁻¹ * r3 = r3⁻¹ * r1 ∧ r1 * r3 * r1 = r3 * r1 * r3 ∧ {n(c.Wp[-1])} = r1 * r3 * r1 := by decide
"""
fin=f"""

/-- **Question 2.6.3: no**, already in `A₃` (middle `s₀`): each of the left weak, right weak and
left strong orders has maximal chains of two different lengths. -/
theorem q263_false_A3 :
    (IsMaxChain (leLW gens ell) {names['L'][0]} ∧ IsMaxChain (leLW gens ell) {names['L'][1]} ∧ {names['L'][0]}.length ≠ {names['L'][1]}.length) ∧
    (IsMaxChain (leRW gens ell) {names['R'][0]} ∧ IsMaxChain (leRW gens ell) {names['R'][1]} ∧ {names['R'][0]}.length ≠ {names['R'][1]}.length) ∧
    (IsMaxChain (leLS gens ell) {names['S'][0]} ∧ IsMaxChain (leLS gens ell) {names['S'][1]} ∧ {names['S'][0]}.length ≠ {names['S'][1]}.length) :=
  ⟨⟨{names['L'][0]}_max, {names['L'][1]}_max, by decide⟩, ⟨{names['R'][0]}_max, {names['R'][1]}_max, by decide⟩,
    ⟨{names['S'][0]}_max, {names['S'][1]}_max, by decide⟩⟩

end A3
"""
open('lean/A3b.lean','w').write(out+head+'\n'+body+fin)
print('A3 pairs: meet',n(x),n(y),'262',n(v),n(u),'chains',{o:(res[o][2],res[o][3]) for o in 'LRS'})
print({w:c.wd[w] for w in [x,y,v,u]})
