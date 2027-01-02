import BB.S11.KA
namespace BB.Q11
open BB
set_option maxRecDepth 100000 in
theorem s64 : crun B 25000 k63 = some k64 := by decide +kernel
end BB.Q11
