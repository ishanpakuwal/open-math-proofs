import BB.S4.KA
namespace BB.Q4
open BB
set_option maxRecDepth 100000 in
theorem s250 : crun B 25000 k249 = some k250 := by decide +kernel
end BB.Q4
