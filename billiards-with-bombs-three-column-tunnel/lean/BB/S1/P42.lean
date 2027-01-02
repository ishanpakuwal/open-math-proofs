import BB.S1.KA
namespace BB.Q1
open BB
set_option maxRecDepth 100000 in
theorem s42 : crun B 25000 k41 = some k42 := by decide +kernel
end BB.Q1
