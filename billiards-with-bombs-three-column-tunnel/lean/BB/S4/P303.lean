import BB.S4.KA
namespace BB.Q4
open BB
set_option maxRecDepth 100000 in
theorem s303 : crun B 25000 k302 = some k303 := by decide +kernel
end BB.Q4
