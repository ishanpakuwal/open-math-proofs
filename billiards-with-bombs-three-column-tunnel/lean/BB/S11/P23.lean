import BB.S11.KA
namespace BB.Q11
open BB
set_option maxRecDepth 100000 in
theorem s23 : crun B 25000 k22 = some k23 := by decide +kernel
end BB.Q11
