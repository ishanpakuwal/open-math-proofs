import BB.S4.KA
namespace BB.Q4
open BB
set_option maxRecDepth 100000 in
theorem s21 : crun B 25000 k20 = some k21 := by decide +kernel
end BB.Q4
