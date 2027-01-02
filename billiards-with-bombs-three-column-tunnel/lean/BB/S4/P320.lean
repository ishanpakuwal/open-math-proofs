import BB.S4.KA
namespace BB.Q4
open BB
set_option maxRecDepth 100000 in
theorem s320 : crun B 25000 k319 = some k320 := by decide +kernel
end BB.Q4
