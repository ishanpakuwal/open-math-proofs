import BB.S1.KA
namespace BB.Q1
open BB
set_option maxRecDepth 100000 in
theorem s65 : crun B 25000 k64 = some k65 := by decide +kernel
end BB.Q1
