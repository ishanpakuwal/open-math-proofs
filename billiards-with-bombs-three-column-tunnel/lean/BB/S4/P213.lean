import BB.S4.KA
namespace BB.Q4
open BB
set_option maxRecDepth 100000 in
theorem s213 : crun B 25000 k212 = some k213 := by decide +kernel
end BB.Q4
