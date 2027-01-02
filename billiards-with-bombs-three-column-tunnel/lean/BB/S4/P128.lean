import BB.S4.KA
namespace BB.Q4
open BB
set_option maxRecDepth 100000 in
theorem s128 : crun B 25000 k127 = some k128 := by decide +kernel
end BB.Q4
