import json
CL=['A','B','C','D','f','g']
cands=json.load(open('cands.json'))
def arg(c,v): return '' if c in 'fg' else ' '+v
def pat(c,v): return f'{c}{arg(c,v)}'
# adjacency, linear conditions; nxc(i,j) means i = nx j
def nxc(i,j): return f'({i} = {j} + 1 ∧ {j} + 1 ≠ k ∨ {i} = 0 ∧ {j} + 1 = k)'
def adcond(c,d,i,j):
    s=(c,d)
    if c==d and c in 'ABCD': return f'{i} ≠ {j}'
    if s in [('A','B'),('A','C')]: return nxc(i,j)
    if s in [('B','A'),('C','A')]: return nxc(j,i)
    if s in [('A','g'),('g','A'),('B','g'),('g','B'),('B','C'),('C','B'),('f','g'),('g','f')]: return 'True'
    if s in [('B','D'),('D','B')]: return f'{i} = {j}'
    if s==('C','D'): return f'({j} = {i} ∨ {j} = {i} + 1 ∧ {i} + 1 ≠ k ∨ {j} = 0 ∧ {i} + 1 = k)'
    if s==('D','C'): return f'({i} = {j} ∨ {i} = {j} + 1 ∧ {j} + 1 ≠ k ∨ {i} = 0 ∧ {j} + 1 = k)'
    return 'False'
out=[]
out.append('/-- Adjacency in `G_k`. -/\ndef ad : Vx → Vx → Bool')
for c in CL:
    for d in CL:
        out.append(f'  | {pat(c,"i")}, {pat(d,"j")} => decide ({adcond(c,d,"i","j")})')
def Skeys(al,rh): return {'A':f'2 + {al} k i','B':f'2 + k + {rh} k i','C':f'2 + 2 * k + {rh} k i','D':f'2 + 3 * k + {rh} k i','f':'0','g':'1'}
KEYS={'SE':Skeys('r1','r1n'),'SO':Skeys('rm1','rm1n'),'SSH':Skeys('r1n','r1nn')}
def Rkeys(rh,p):
    return {'D':f'k - 1 - {rh} k i','C':f'{p}C k i','B':f'{p}B k i','A':f'{p}A k i','f':'4 * k + 1','g':'3 * k + 2'}
KEYS['RE']=Rkeys('r1n','re')
KEYS['RO']=Rkeys('rm1n','ro')
DOC={'SE':'The ordering `S(1/4)` as positions.','SO':'The ordering `S(-1/4)`.','SSH':'`S(1/4)` after the shift `X_i ↦ X_{i+1}`.',
     'RE':'The ordering `R(1/4)`.','RO':'The ordering `R(-1/4)`.'}
for nm in ['SE','RE','SO','RO','SSH']:
    out.append(f'\n/-- {DOC[nm]} -/\ndef {nm} : Vx → ℤ')
    for c in CL: out.append(f'  | {pat(c,"i")} => {KEYS[nm][c]}')
out.append('''
/-- Key form of the LexBFS⁺ certificate for one pair `a` (earlier) and `b`. -/
def KBp (ks kt : Vx → ℤ) (a b : Vx) : Prop :=
  kt a < kt b →
  (∀ d, Val k d → kt d < kt a → ad k d b = true → ad k d a = false →
      ∃ e, Val k e ∧ kt e < kt d ∧ ad k e a = true ∧ ad k e b = false) ∧
  ((∀ d, Val k d → kt d < kt a → ad k d a = ad k d b) → ks b < ks a)

def KB (ks kt : Vx → ℤ) : Prop := ∀ a b, Val k a → Val k b → KBp k ks kt a b
''')
CLAIMS={'C1e':('(SE k)','(RE k)'),'C2e':('(RE k)','(SO k)'),'C1o':('(SO k)','(RO k)'),'C2o':('(RO k)','(SSH k)')}
SIMP='simp only [Val, ad, SE, SO, SSH, RE, RO, decide_eq_true_eq, decide_eq_false_iff_not, Bool.decide_iff_dist, decide_eq_decide, true_and, and_true, true_iff, iff_true, false_iff, iff_false, true_or, or_true, false_or, or_false, not_true_eq_false, not_false_eq_true, true_implies, Int.reduceLT, Int.reduceLE, imp_false, not_true, implies_true] at *'
FIN=f'{SIMP} <;> addspecs <;> omega'
def term(c,e):
    if c in 'fg': return c
    e=e.replace('pr ','pr k ').replace('nx ','nx k ')
    if e=='k-1': e='k - 1'
    if e=='k-2': e='k - 2'
    if e=='k-3': e='k - 3'
    return f'({c} ({e}))'
for cn,(ks,kt) in CLAIMS.items():
    for ca in CL:
        for cb in CL:
            hyp=[]
            if ca in 'ABCD': hyp.append('(i : ℤ) (hi : 0 ≤ i ∧ i < k)')
            if cb in 'ABCD': hyp.append('(l : ℤ) (hl : 0 ≤ l ∧ l < k)')
            a=pat(ca,'i'); b=pat(cb,'l')
            L=[f'\nset_option maxHeartbeats 0 in\ntheorem {cn}_{ca}{cb} (hk : 3 ≤ k) {" ".join(hyp)} : KBp k {ks} {kt} ({a}) ({b}) := by',
               '  intro hab','  refine ⟨?_, ?_⟩','  · intro d hd hkd hdb hda','    cases d with']
            for cd in CL:
                key=f'{cn}|{ca}|{cb}|{cd}'
                L.append(f'    | {pat(cd,"j")} =>')
                cs=cands.get(key)
                if cs:
                    L.append('      by_contra H')
                    for n_,(c,e) in enumerate(cs):
                        t=term(c,e)
                        L.append(f'      have h{n_} : ¬ (Val k {t} ∧ {kt} {t} < {kt} ({pat(cd,"j")}) ∧ ad k {t} ({a}) = true ∧ ad k {t} ({b}) = false) := fun h => H ⟨{t}, h⟩')
                    L.append('      clear H')
                L.append(f'      {FIN}')
            L.append('  · intro H')
            cs=cands.get(f'{cn}|{ca}|{cb}|tie')
            if cs:
                for n_,(c,e) in enumerate(cs):
                    t=term(c,e)
                    L.append(f'    have h{n_} : Val k {t} → {kt} {t} < {kt} ({a}) → ad k {t} ({a}) = ad k {t} ({b}) := H _')
            L.append('    clear H')
            L.append(f'    {FIN}')
            out+=L
    # main
    L=[f'\ntheorem {cn} (hk : 3 ≤ k) : KB k {CLAIMS[cn][0]} {CLAIMS[cn][1]} := by','  intro a b ha hb','  match a, b, ha, hb with']
    for ca in CL:
        for cb in CL:
            args=' '.join((['i','ha'] if ca in 'ABCD' else [])+(['l','hb'] if cb in 'ABCD' else []))
            L.append(f'  | {pat(ca,"i")}, {pat(cb,"l")}, ha, hb => exact {cn}_{ca}{cb} k hk {args}')
    out+=L
import sys
open('body.lean','w').write('\n'.join(out)+'\n')
