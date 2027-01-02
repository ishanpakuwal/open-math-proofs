import BB.S4.KA
namespace BB.Q4
open BB
set_option maxRecDepth 100000 in
theorem s4 : crun B 25000 k3 = some k4 := by decide +kernel
end BB.Q4
