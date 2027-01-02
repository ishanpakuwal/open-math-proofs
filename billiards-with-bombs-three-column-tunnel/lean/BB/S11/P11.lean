import BB.S11.KA
namespace BB.Q11
open BB
set_option maxRecDepth 100000 in
theorem s11 : crun B 25000 k10 = some k11 := by decide +kernel
end BB.Q11
