import BB.S4.KA
namespace BB.Q4
open BB
set_option maxRecDepth 100000 in
theorem s256 : crun B 25000 k255 = some k256 := by decide +kernel
end BB.Q4
