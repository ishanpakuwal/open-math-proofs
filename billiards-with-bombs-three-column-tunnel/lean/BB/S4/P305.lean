import BB.S4.KA
namespace BB.Q4
open BB
set_option maxRecDepth 100000 in
theorem s305 : crun B 25000 k304 = some k305 := by decide +kernel
end BB.Q4
