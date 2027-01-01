import TB.Dcat

namespace TB

/-! Kernel evaluation (`decide +kernel`, no `native_decide`) of `|H_{(0,1,…,1,2)}(231)|` for
small `n`, with the parabolic condition in its window form `π(n-1) < π(n)`. -/

/-- `H_α(231)` with the parabolic condition read on the window -/
def PaperDw (n : ℕ) : Finset (List ℤ) :=
  (Lists n n).filter (fun w => SPw n w ∧ Pw w ((n:ℤ) - 1) < Pw w n ∧ ¬ SplitPatD n w)

theorem PaperD_eq_window {n : ℕ} (hn : 2 ≤ n) : PaperD n = PaperDw n := by
  ext w
  simp only [PaperD, PaperDw, Finset.mem_filter]
  have e : ∀ hS : SPw n w, Fw n w ((n:ℤ) - 1) = Pw w ((n:ℤ) - 1) ∧ Fw n w n = Pw w n := fun _ => by
    simp only [Fw]; rw [if_pos (by unfold inR; omega), if_pos (by unfold inR; omega)]; simp
  constructor
  · rintro ⟨hL, hS, hH, hN⟩
    have := (HparD_iff hn (Fw_SPf hS)).mp hH
    rw [(e hS).1, (e hS).2] at this
    exact ⟨hL, hS, this, hN⟩
  · rintro ⟨hL, hS, hA, hN⟩
    refine ⟨hL, hS, (HparD_iff hn (Fw_SPf hS)).mpr ?_, hN⟩
    rw [(e hS).1, (e hS).2]; exact hA

theorem check_2 : (PaperDw 2).card = 4 := by decide +kernel
theorem check_3 : (PaperDw 3).card = 14 := by decide +kernel

/-- the type-D Catalan numbers `(3n-2)/n · C(2n-2,n-1)` at `n = 2, 3` are `4, 14` -/
example : (3 * 2 - 2) * (2 * 1).choose 1 = 2 * 4 ∧ (3 * 3 - 2) * (2 * 2).choose 2 = 3 * 14 := by
  decide

end TB

#print axioms TB.fang_muhle_novelli_type_D_catalan
#print axioms TB.card_PaperD
#print axioms TB.check_3
