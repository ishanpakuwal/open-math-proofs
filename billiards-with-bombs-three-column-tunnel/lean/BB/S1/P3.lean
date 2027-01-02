import BB.S1.KA
namespace BB.Q1
open BB
set_option maxRecDepth 100000 in
theorem s3 : crun B 25000 k2 = some k3 := by decide +kernel
end BB.Q1
