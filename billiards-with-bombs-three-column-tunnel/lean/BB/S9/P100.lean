import BB.S9.KA
namespace BB.Q9
open BB
set_option maxRecDepth 100000 in
theorem s100 : crun B 25000 k99 = some k100 := by decide +kernel
end BB.Q9
