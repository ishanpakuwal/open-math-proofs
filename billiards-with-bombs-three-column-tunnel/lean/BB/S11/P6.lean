import BB.S11.KA
namespace BB.Q11
open BB
set_option maxRecDepth 100000 in
theorem s6 : crun B 25000 k5 = some k6 := by decide +kernel
end BB.Q11
