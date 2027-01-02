import BB.S11.KA
namespace BB.Q11
open BB
set_option maxRecDepth 100000 in
theorem s2 : crun B 25000 k1 = some k2 := by decide +kernel
end BB.Q11
