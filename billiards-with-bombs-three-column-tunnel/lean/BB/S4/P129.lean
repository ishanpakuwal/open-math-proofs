import BB.S4.KA
namespace BB.Q4
open BB
set_option maxRecDepth 100000 in
theorem s129 : crun B 25000 k128 = some k129 := by decide +kernel
end BB.Q4
