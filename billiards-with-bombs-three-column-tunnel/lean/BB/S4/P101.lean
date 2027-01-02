import BB.S4.KA
namespace BB.Q4
open BB
set_option maxRecDepth 100000 in
theorem s101 : crun B 25000 k100 = some k101 := by decide +kernel
end BB.Q4
