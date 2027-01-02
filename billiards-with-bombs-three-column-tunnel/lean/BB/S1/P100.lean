import BB.S1.KA
namespace BB.Q1
open BB
set_option maxRecDepth 100000 in
theorem s100 : crun B 25000 k99 = some k100 := by decide +kernel
end BB.Q1
