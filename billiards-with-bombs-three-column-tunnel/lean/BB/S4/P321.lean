import BB.S4.KA
namespace BB.Q4
open BB
set_option maxRecDepth 100000 in
theorem s321 : crun B 25000 k320 = some k321 := by decide +kernel
end BB.Q4
