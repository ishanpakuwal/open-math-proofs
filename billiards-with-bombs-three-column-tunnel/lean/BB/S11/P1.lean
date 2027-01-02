import BB.S11.KA
namespace BB.Q11
open BB
set_option maxRecDepth 100000 in
theorem s1 : crun B 25000 k0 = some k1 := by decide +kernel
end BB.Q11
