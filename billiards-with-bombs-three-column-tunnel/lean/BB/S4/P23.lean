import BB.S4.KA
namespace BB.Q4
open BB
set_option maxRecDepth 100000 in
theorem s23 : crun B 25000 k22 = some k23 := by decide +kernel
end BB.Q4
