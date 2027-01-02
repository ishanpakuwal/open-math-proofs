import BB.S4.KA
namespace BB.Q4
open BB
set_option maxRecDepth 100000 in
theorem s16 : crun B 25000 k15 = some k16 := by decide +kernel
end BB.Q4
