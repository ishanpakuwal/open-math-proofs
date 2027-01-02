import BB.S1.KA
namespace BB.Q1
open BB
set_option maxRecDepth 100000 in
theorem s16 : crun B 25000 k15 = some k16 := by decide +kernel
end BB.Q1
