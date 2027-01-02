import BB.S10.KA
namespace BB.Q10
open BB
set_option maxRecDepth 100000 in
theorem s5 : crun B 25000 k4 = some k5 := by decide +kernel
end BB.Q10
