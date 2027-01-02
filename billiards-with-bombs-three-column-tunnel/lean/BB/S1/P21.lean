import BB.S1.KA
namespace BB.Q1
open BB
set_option maxRecDepth 100000 in
theorem s21 : crun B 25000 k20 = some k21 := by decide +kernel
end BB.Q1
