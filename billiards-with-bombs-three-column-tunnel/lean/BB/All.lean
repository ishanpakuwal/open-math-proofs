import BB.R0
import BB.R2
import BB.R8
import BB.Q5.Main
import BB.Q6.Main
import BB.Q7.Main
import BB.Q3.Main

/-!
# Slope 11: starting locations proved in Lean

For each starting location `p` below, `Tunnel p T a b o₁ o₂ o₃ o₄ c σ` holds (see `BB/Generic.lean`):
from encounter `T` on the motion repeats every 336 encounters (50 collisions) moved by `(a, b)`,
and in every period `n` the ball erases walls in columns `c + n a`, then `c + n a + 2σ`, then
`c + n a + σ`, then `c + n a` again, where `σ = -a/2` points back along the tunnel.
-/

namespace BB

theorem slope11_tunnels (p : ℕ) (hp : p ∈ [0, 2, 3, 5, 6, 7, 8]) :
    ∃ (T : ℕ) (a b : ℤ) (o₁ o₂ o₃ o₄ : ℕ) (c σ : ℤ), (a = 2 ∨ a = -2) ∧ (b = 6 ∨ b = -6) ∧
      σ * a = -2 ∧ Tunnel p T a b o₁ o₂ o₃ o₄ c σ := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨403504, 2, -6, 152, 222, 240, 257, 58, -1, by norm_num, by norm_num, by norm_num, BB.R0.tunnel⟩
  · exact ⟨14510, -2, -6, 152, 222, 240, 257, -13, 1, by norm_num, by norm_num, by norm_num, BB.R2.tunnel⟩
  · exact ⟨1624089, 2, 6, 72, 142, 160, 177, 77, -1, by norm_num, by norm_num, by norm_num, BB.Q3.tunnel⟩
  · exact ⟨1557683, -2, -6, 152, 222, 240, 257, -69, 1, by norm_num, by norm_num, by norm_num, BB.Q5.tunnel⟩
  · exact ⟨1507726, 2, -6, 152, 222, 240, 257, 61, -1, by norm_num, by norm_num, by norm_num, BB.Q6.tunnel⟩
  · exact ⟨1382393, -2, 6, 60, 107, 131, 162, -46, 1, by norm_num, by norm_num, by norm_num, BB.Q7.tunnel⟩
  · exact ⟨594548, -2, 6, 152, 222, 240, 257, -60, 1, by norm_num, by norm_num, by norm_num, BB.R8.tunnel⟩

end BB
