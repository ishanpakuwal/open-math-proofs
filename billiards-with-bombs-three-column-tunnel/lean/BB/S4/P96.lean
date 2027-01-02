import BB.S4.KA
namespace BB.Q4
open BB
set_option maxRecDepth 100000 in
theorem s96 : crun B 25000 k95 = some k96 := by decide +kernel
end BB.Q4
