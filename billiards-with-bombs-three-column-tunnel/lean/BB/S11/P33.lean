import BB.S11.KA
namespace BB.Q11
open BB
set_option maxRecDepth 100000 in
theorem s33 : crun B 25000 k32 = some k33 := by decide +kernel
end BB.Q11
