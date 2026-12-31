import pickle,sympy as sp
Jf,W,Bm,Lm,M,P,c,k=pickle.load(open('lyap.pkl','rb'))
rk=['a1E','b1E','c1E','a2E','b2E','c2E','a1F','b1F','c1F','a2F','b2F','c2F']
def q(x):
    x=sp.Rational(x)
    return f'({x.p}:ℝ)' if x.q==1 else f'(({x.p}:ℝ)/{x.q})'
names='E F1 F2 S0 P0 X1 X2 S1 P1 Y1 Y2'.split()
reac=[('S0 E','X1'),('X1','S0 E'),('X1','S1 E'),('P0 S1','X2'),('X2','P0 S1'),('X2','P1 S1'),
      ('S1 F1','Y1'),('Y1','S1 F1'),('Y1','S0 F1'),('P1 F2','Y2'),('Y2','P1 F2'),('Y2','P0 F2')]
cases=[]
lem=[]
for j,(l,r) in enumerate(reac):
    sps=[names.index(s) for s in l.split()]
    K=q(k[rk[j]])
    if len(sps)==2:
        fn=f"fun y : Fin 11 → ℝ => {K} * (y {sps[0]} * y {sps[1]})"
        h=f"((hasFDerivAt_apply (𝕜 := ℝ) ({sps[0]} : Fin 11) c).mul (hasFDerivAt_apply (𝕜 := ℝ) ({sps[1]} : Fin 11) c)).const_mul {K}"
    else:
        fn=f"fun y : Fin 11 → ℝ => {K} * y {sps[0]}"
        h=f"(hasFDerivAt_apply (𝕜 := ℝ) ({sps[0]} : Fin 11) c).const_mul {K}"
    lem.append(f"""lemma r{j} : HasFDerivAt (fun x => rate x {j}) ((ContinuousLinearMap.proj ({j} : Fin 12)).comp (clm Dr)) c := by
  have e : (fun x => rate x {j}) = ({fn}) := rfl
  rw [e]
  refine HasFDerivAt.congr_fderiv ({h}) ?_
  ext v
  simp [Dr, c, clm_apply, mulVec, dotProduct, Fin.sum_univ_succ] <;> ring
""")
body="  exacts ["+", ".join(f"r{j}" for j in range(12))+"]"
lemmas="\n".join(lem)

out=f"""import Mathlib
import Cs.Lyap
import Cs.Data

open Matrix Filter Topology

set_option linter.unusedSimpArgs false

namespace CascData

/-- the continuous linear map of a matrix -/
noncomputable def clm {{p q : ℕ}} (A : Matrix (Fin p) (Fin q) ℝ) : (Fin q → ℝ) →L[ℝ] (Fin p → ℝ) :=
  LinearMap.toContinuousLinearMap (Matrix.mulVecLin A)

lemma clm_apply {{p q : ℕ}} (A : Matrix (Fin p) (Fin q) ℝ) (v : Fin q → ℝ) : clm A v = A *ᵥ v := rfl

{lemmas}
lemma rate_deriv : HasFDerivAt rate (clm Dr) c := by
  rw [hasFDerivAt_pi']
  intro k
  fin_cases k
{body}

set_option maxHeartbeats 4000000 in
lemma WN : W * N = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [W, N, Matrix.mul_apply, Fin.sum_univ_succ]

lemma cons_law (x : Fin 11 → ℝ) : W *ᵥ f x = 0 := by
  simp [f, mulVec_mulVec, WN]

set_option maxHeartbeats 4000000 in
lemma hJ : N * Dr = J := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [J, N, Dr, Matrix.mul_apply, Fin.sum_univ_succ]

lemma f_deriv : HasFDerivAt f (clm J) c := by
  have h := (clm N).hasFDerivAt.comp c rate_deriv
  refine HasFDerivAt.congr_fderiv h ?_
  ext1 v
  simp [clm_apply, mulVec_mulVec, hJ]

set_option maxHeartbeats 4000000 in
lemma steady : f c = 0 := by
  ext i; fin_cases i <;> norm_num [f, N, rate, c, mulVec, dotProduct, Fin.sum_univ_succ]

lemma c_pos (i : Fin 11) : 0 < c i := by
  fin_cases i <;> norm_num [c]

lemma WJ : W * J = 0 := by rw [← hJ, ← Matrix.mul_assoc, WN, Matrix.zero_mul]

set_option maxHeartbeats 4000000 in
lemma hM : L * J * B = M := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [L, J, B, M, Matrix.mul_apply, Fin.sum_univ_succ]

set_option maxHeartbeats 8000000 in
lemma hLy : (L * J * B)ᵀ * P + P * (L * J * B) = 1 := by
  rw [hM]
  ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [M, P, Matrix.mul_apply, Matrix.add_apply, Matrix.one_apply, Fin.sum_univ_succ]

set_option maxHeartbeats 4000000 in
lemma WB : W * B = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [W, B, Matrix.mul_apply, Fin.sum_univ_succ]

set_option maxHeartbeats 4000000 in
lemma LB : L * B = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [L, B, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_succ]

set_option maxHeartbeats 4000000 in
lemma hBL (y : Fin 11 → ℝ) (hy : W *ᵥ y = 0) : B *ᵥ (L *ᵥ y) = y := by
  have h : ∀ i, (W *ᵥ y) i = 0 := fun i => by rw [hy]; rfl
  have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3; have h4 := h 4
  simp [W, mulVec, dotProduct, Fin.sum_univ_succ] at h0 h1 h2 h3 h4
  ext i; fin_cases i <;> simp [B, L, mulVec, dotProduct, Fin.sum_univ_succ] <;> linarith

lemma hpos : 0 < z0 ⬝ᵥ (P *ᵥ z0) := by
  norm_num [z0, P, mulVec, dotProduct, Fin.sum_univ_succ]

set_option maxHeartbeats 4000000 in
lemma hw0 : N *ᵥ w0 = B *ᵥ z0 := by
  ext i; fin_cases i <;> norm_num [N, B, w0, z0, mulVec, dotProduct, Fin.sum_univ_succ]

/-- **Main theorem.** For the explicit rate constants of `rate`, the positive point `c` is a steady
state of the mass-action system `f` of Feliu–Wiuf's Motif (j); `W` gives its five conservation laws;
`J` is the derivative of `f` at `c`; and there is a perturbation `y0 = N w0` in the stoichiometric
subspace such that no solution of the linearised system `y' = J y` starting at `y0` tends to `0`.
So the steady state is linearly unstable on its stoichiometric class. -/
theorem motif_j_unstable :
    (∀ i, 0 < c i) ∧ f c = 0 ∧ (∀ x, W *ᵥ f x = 0) ∧ HasFDerivAt f (clm J) c ∧
    ∃ w : Fin 12 → ℝ, ∀ y : ℝ → Fin 11 → ℝ, y 0 = N *ᵥ w →
      (∀ t, HasDerivAt y (J *ᵥ y t) t) → ¬ Tendsto y atTop (𝓝 0) := by
  refine ⟨c_pos, steady, cons_law, f_deriv, w0, fun y h0 hy => ?_⟩
  have hy0 : W *ᵥ (B *ᵥ z0) = 0 := by rw [mulVec_mulVec, WB, zero_mulVec]
  have hL : L *ᵥ (B *ᵥ z0) = z0 := by rw [mulVec_mulVec, LB, one_mulVec]
  refine CascLyap.not_tendsto J W B L P WJ hBL (by
      ext i j; fin_cases i <;> fin_cases j <;> norm_num [P]) hLy (B *ᵥ z0) hy0 ?_ y
    (by rw [h0, hw0]) hy
  rw [hL]; exact hpos

end CascData
"""
open('../lean/Main.lean','w').write(out)
