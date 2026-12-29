import json,sys

from frac import frac,o
k=int(sys.argv[1]); N=2*k
Q=o[str(k)]
D,y,ok=frac(k); assert ok
b=lambda x:'true' if x else 'false'
P=',\n    '.join('![%s]'%', '.join(b(Q[v][d]) for d in range(k)) for v in range(N))
Y=',\n    '.join('![%s]'%', '.join('![%s]'%', '.join(map(str,y[i][j])) for j in range(k)) for i in range(k))
def okr(i,j,d): return Q[i][d]!=Q[k+j][d]
cnt=[]
for i in range(k):
    c=[0]
    def bt(j,used):
        if j==k: c[0]+=1; return
        for d in range(k):
            if d not in used and okr(i,j,d): bt(j+1,used|{d})
    bt(0,frozenset()); cnt.append(c[0])
order=sorted(range(k),key=lambda i:cnt[i])
g=''
for t in range(k):
    cond=' && '.join(['decide (Plays i %d a%d)'%(t,t)]+['decide (a%d ≠ a%d)'%(u,t) for u in range(t)])
    g+='(List.finRange %d).flatMap fun a%d => if %s then\n    '%(k,t,cond)
g+='[[%s]]'%', '.join('a%d'%t for t in range(k))+' else []'*k
s=''
for idx,i in enumerate(order):
    prev=order[:idx]
    if idx==0: s+='(cand %d).all fun r%d =>\n    '%(i,i)
    elif idx<k-1: s+='(cand %d).all fun r%d => !(%s) ||\n    '%(i,i,' && '.join('compat r%d r%d'%(p,i) for p in prev))
    else: s+='(cand %d).all fun r%d => !(%s)'%(i,i,' && '.join('compat r%d r%d'%(p,i) for p in prev))
# no_latin chain
nl=''
for idx,i in enumerate(order):
    prev=order[:idx]
    if idx==0: continue
    rw=', '.join('c %d %d (by decide)'%(p,i) for p in prev)
    src='hs _ (m %d)'%order[0] if idx==1 else 'h%d'%(idx-1)
    if idx<k-1:
        nl+='  have h%d := (%s _ (m %d)).resolve_left (by rw [%s]; decide)\n'%(idx,src,i,rw)
    else:
        nl+='  have hl := %s _ (m %d)\n  rw [%s] at hl\n  revert hl; decide\n'%(src,i,rw)
lean=f'''import Mathlib

/-!
# A home-away table for `K_{{{k},{k}}}` with a fractional schedule but no schedule

**AI-assisted proof (Claude)**

Same statements as `HAPBipartite.lean`, for {k} teams on each side.
-/

namespace HAP{k}

open Finset

def P : Fin {N} → Fin {k} → Bool :=
  ![{P}]

def L (i : Fin {k}) : Fin {N} := ⟨i.val, by omega⟩
def R (j : Fin {k}) : Fin {N} := ⟨j.val + {k}, by omega⟩

theorem balanced : ∀ d : Fin {k}, (univ.filter (fun v : Fin {N} => P v d = true)).card = {k} := by
  decide

def Plays (i j d : Fin {k}) : Prop := P (L i) d ≠ P (R j) d

instance (i j d : Fin {k}) : Decidable (Plays i j d) := by unfold Plays; infer_instance

/-- `{D}` times the fractional point. -/
def y : Fin {k} → Fin {k} → Fin {k} → ℕ :=
  ![{Y}]

lemma y_zero : ∀ i j d, ¬ Plays i j d → y i j d = 0 := by decide +kernel
lemma y_game : ∀ i j, ∑ d, y i j d = {D} := by decide +kernel
lemma y_left : ∀ i d, ∑ j, y i j d = {D} := by decide +kernel
lemma y_right : ∀ j d, ∑ i, y i j d = {D} := by decide +kernel

def x (i j d : Fin {k}) : ℚ := (y i j d : ℚ) / {D}

theorem frac_feasible :
    (∀ i j d, 0 ≤ x i j d) ∧ (∀ i j d, ¬ Plays i j d → x i j d = 0) ∧
    (∀ i j, ∑ d, x i j d = 1) ∧ (∀ i d, ∑ j, x i j d = 1) ∧ (∀ j d, ∑ i, x i j d = 1) := by
  refine ⟨fun i j d => by unfold x; positivity, fun i j d h => by simp [x, y_zero i j d h],
    fun i j => ?_, fun i d => ?_, fun j d => ?_⟩
  · simp only [x, ← Finset.sum_div, ← Nat.cast_sum, y_game]; norm_num
  · simp only [x, ← Finset.sum_div, ← Nat.cast_sum, y_left]; norm_num
  · simp only [x, ← Finset.sum_div, ← Nat.cast_sum, y_right]; norm_num

/-- Rows of a schedule for left team `i`: injective, allowed days. -/
def cand (i : Fin {k}) : List (List (Fin {k})) :=
  {g}

def compat (a b : List (Fin {k})) : Bool :=
  (List.finRange {k}).all fun j => decide (a.getD j.val 0 ≠ b.getD j.val 0)

def search : Bool :=
  {s}

theorem search_true : search = true := by decide +kernel

lemma getD_ofFn (f : Fin {k} → Fin {k}) (j : Fin {k}) : (List.ofFn f).getD j.val 0 = f j := by
  fin_cases j <;> rfl

lemma mem_cand (i : Fin {k}) (f : Fin {k} → Fin {k}) (hf : Function.Injective f)
    (hp : ∀ j, Plays i j (f j)) : List.ofFn f ∈ cand i := by
  have : List.ofFn f = [{', '.join('f %d'%t for t in range(k))}] := by simp [List.ofFn_succ]
  rw [this]
  simp [cand, List.mem_flatMap, hp, hf.ne_iff]

lemma compat_ofFn (f g : Fin {k} → Fin {k}) (h : ∀ j, f j ≠ g j) :
    compat (List.ofFn f) (List.ofFn g) = true := by
  simp only [compat, List.all_eq_true, decide_eq_true_eq, getD_ofFn]
  exact fun j _ => h j

theorem no_latin : ¬ ∃ D : Fin {k} → Fin {k} → Fin {k}, (∀ i j, Plays i j (D i j)) ∧
    (∀ i, Function.Injective (D i)) ∧ (∀ j, Function.Injective (fun i => D i j)) := by
  rintro ⟨D, hp, hr, hc⟩
  have hs := search_true
  have cd : ∀ i k, i ≠ k → ∀ j, D i j ≠ D k j := fun i k hik j h => hik (hc j h)
  have m : ∀ i, List.ofFn (D i) ∈ cand i := fun i => mem_cand i _ (hr i) (hp i)
  have c : ∀ i k, i ≠ k → compat (List.ofFn (D i)) (List.ofFn (D k)) = true :=
    fun i k h => compat_ofFn _ _ (cd i k h)
  simp only [search, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    Bool.and_eq_false_iff] at hs
{nl}
lemma exists_one {{f : Fin {k} → ℕ}} (h : ∑ d, f d = 1) : ∃ d, f d = 1 := by
  by_contra hne
  push Not at hne
  have hle : ∀ d, f d ≤ 1 := fun d => h ▸ Finset.single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ d)
  have : ∀ d, f d = 0 := fun d => by have := hle d; have := hne d; omega
  simp [this] at h

lemma two_le {{f : Fin {k} → ℕ}} {{a b : Fin {k}}} (hab : a ≠ b) (ha : f a = 1) (hb : f b = 1) :
    2 ≤ ∑ d, f d := by
  have : ∑ d ∈ ({{a, b}} : Finset (Fin {k})), f d ≤ ∑ d, f d :=
    Finset.sum_le_sum_of_subset (subset_univ _)
  rw [Finset.sum_pair hab, ha, hb] at this
  exact this

/-- **No integral point**: the home-away table admits no schedule of `K_{{{k},{k}}}`. -/
theorem no_integral : ¬ ∃ z : Fin {k} → Fin {k} → Fin {k} → ℕ,
    (∀ i j d, ¬ Plays i j d → z i j d = 0) ∧ (∀ i j, ∑ d, z i j d = 1) ∧
    (∀ i d, ∑ j, z i j d = 1) ∧ (∀ j d, ∑ i, z i j d = 1) := by
  rintro ⟨z, h0, hg, hl, hr⟩
  choose D hD using fun i j => exists_one (hg i j)
  apply no_latin
  refine ⟨D, fun i j => ?_, fun i j j' h => ?_, fun j i i' h => ?_⟩
  · by_contra hn; have := h0 i j _ hn; rw [hD i j] at this; exact one_ne_zero this
  · by_contra hne
    have := two_le (f := fun j'' => z i j'' (D i j)) hne (hD i j) (by show z i j' (D i j) = 1; rw [h]; exact hD i j')
    rw [hl] at this; omega
  · by_contra hne
    simp only at h
    have := two_le (f := fun i'' => z i'' j (D i j)) hne (hD i j) (by show z i' j (D i j) = 1; rw [h]; exact hD i' j)
    rw [hr] at this; omega

end HAP{k}

#print axioms HAP{k}.balanced
#print axioms HAP{k}.frac_feasible
#print axioms HAP{k}.no_integral
'''
open('HAP%d.lean'%k,'w').write(lean)
