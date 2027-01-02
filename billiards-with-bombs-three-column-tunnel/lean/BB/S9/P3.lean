import BB.S9.KA
namespace BB.Q9
open BB
set_option maxRecDepth 100000 in
theorem s3 : crun B 25000 k2 = some k3 := by decide +kernel
end BB.Q9
