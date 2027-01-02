import BB.S1.KA
namespace BB.Q1
open BB
set_option maxRecDepth 100000 in
theorem s4 : crun B 25000 k3 = some k4 := by decide +kernel
end BB.Q1
