import BB.S1.KA
namespace BB.Q1
open BB
set_option maxRecDepth 100000 in
theorem s101 : crun B 25000 k100 = some k101 := by decide +kernel
end BB.Q1
