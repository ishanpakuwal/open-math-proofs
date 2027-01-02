import BB.S1.KA
namespace BB.Q1
open BB
set_option maxRecDepth 100000 in
theorem s13 : crun B 25000 k12 = some k13 := by decide +kernel
end BB.Q1
