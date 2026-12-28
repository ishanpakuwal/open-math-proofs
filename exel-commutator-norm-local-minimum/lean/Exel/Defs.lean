import Mathlib
open Matrix Complex

noncomputable section
namespace Exel

def s3 : ℝ := Real.sqrt 3
lemma s3_sq : s3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
lemma s3_pos : 0 < s3 := Real.sqrt_pos.2 (by norm_num)

/-- `ω = e^{2πi/3}` in coordinates. -/
def ω : ℂ := ⟨-1/2, s3/2⟩

def cc (r : ℝ) : ℝ := (1 - r^2) / (1 + r^2)
def ss (r : ℝ) : ℝ := 2*r / (1 + r^2)
def C2 (r : ℝ) : ℝ := cc r ^ 2 - ss r ^ 2
def S2 (r : ℝ) : ℝ := 2 * cc r * ss r
def pr (r : ℝ) : ℝ := (1 - r^4) / (1 + r^4)
def pim (r : ℝ) : ℝ := 2 * r^2 / (1 + r^4)
def pp (r : ℝ) : ℂ := ⟨pr r, pim r⟩

/-- The perturbed first unitary (Voiculescu's `Ω₃ ⊕ 1` at `r = 0`). -/
def U (r : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  !![(cc r : ℂ) * star (pp r), 0, 0, -(ss r : ℂ);
     0, ω * pp r, 0, 0;
     0, 0, ω ^ 2, 0;
     (ss r : ℂ) * star (pp r), 0, 0, (cc r : ℂ)]

/-- The perturbed second unitary (the shift `S₃ ⊕ 1` at `r = 0`). -/
def V (r : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  !![0, 0, 1, 0;
     (C2 r : ℂ), 0, 0, I * (S2 r : ℂ);
     0, 1, 0, 0;
     I * (S2 r : ℂ), 0, 0, (C2 r : ℂ)]

def X (r : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  (U r * V r) * (V r * U r)ᴴ + (V r * U r) * (U r * V r)ᴴ + 1

def q00 (r : ℝ) : ℝ := -2*(r^2*s3 - r^2 - s3 - 1)/((r^2 + 1)*(r^4 + 1))
def q01re (r : ℝ) : ℝ := 4*(r^10 + 7*r^8 - 32*r^6 + 64*r^4 - 25*r^2 + 1)/((r^2 + 1)^5*(r^4 + 1))
def q01im (r : ℝ) : ℝ := 16*r^4*(r - 1)^2*(r + 1)^2*(r^2 - 7)/((r^2 + 1)^5*(r^4 + 1))
def q03re (r : ℝ) : ℝ := (3*r^12 + 2*r^10*s3 - 56*r^10 + 8*r^8*s3 + 231*r^8 + 12*r^6*s3 - 192*r^6 + 8*r^4*s3 + 25*r^4 + 2*r^2*s3 - 8*r^2 - 3)/((r^2 + 1)^5*(r^4 + 1))
def q03im (r : ℝ) : ℝ := (r^12*s3 + 4*r^10*s3 - 2*r^10 + 5*r^8*s3 + 56*r^8 - 236*r^6 - 5*r^4*s3 + 184*r^4 - 4*r^2*s3 - 34*r^2 - s3)/((r^2 + 1)^5*(r^4 + 1))
def q11 (r : ℝ) : ℝ := 2*(r^14 - 2*r^12*s3 - 13*r^12 + 44*r^10*s3 + 57*r^10 - 166*r^8*s3 - r^8 + 136*r^6*s3 - 153*r^6 + 34*r^4*s3 + 157*r^4 - 52*r^2*s3 - 17*r^2 + 6*s3 + 1)/((r^2 + 1)^4*(r^4 + 1)^2)
def q13re (r : ℝ) : ℝ := (4*r^16*s3 + r^16 - 28*r^14*s3 + 20*r^14 + 28*r^12*s3 - 172*r^12 + 148*r^10*s3 + 292*r^10 - 100*r^8*s3 - 94*r^8 - 116*r^6*s3 + 156*r^6 + 68*r^4*s3 - 212*r^4 - 4*r^2*s3 + 76*r^2 - 3)/((r^2 + 1)^5*(r^4 + 1)^2)
def q13im (r : ℝ) : ℝ := (r^16*s3 - 4*r^16 - 8*r^14*s3 + 52*r^14 + 96*r^12*s3 - 172*r^12 - 88*r^10*s3 + 404*r^10 - 162*r^8*s3 - 348*r^8 + 88*r^6*s3 + 60*r^6 + 32*r^4*s3 + 12*r^4 - 24*r^2*s3 - 4*r^2 + s3)/((r^2 + 1)^5*(r^4 + 1)^2)
def q22 (r : ℝ) : ℝ := 2*(r^2 + s3)/(r^4 + 1)
def q33 (r : ℝ) : ℝ := (3*r^14 - 57*r^12 + 297*r^10 - 403*r^8 + 237*r^6 - 23*r^4 + 7*r^2 + 3)/((r^2 + 1)^5*(r^4 + 1))

def Qm (r : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  !![⟨q00 r, 0⟩, ⟨q01re r, q01im r⟩, 0, ⟨q03re r, q03im r⟩;
     ⟨q01re r, -q01im r⟩, ⟨q11 r, 0⟩, 0, ⟨q13re r, q13im r⟩;
     0, 0, ⟨q22 r, 0⟩, 0;
     ⟨q03re r, -q03im r⟩, ⟨q13re r, -q13im r⟩, 0, ⟨q33 r, 0⟩]

def dd (r : ℝ) (i : Fin 4) : ℂ := if i = 3 then 1 else (r : ℂ)

end Exel
