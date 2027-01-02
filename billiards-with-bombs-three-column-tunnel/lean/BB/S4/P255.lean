import BB.S4.KA
namespace BB.Q4
open BB
set_option maxRecDepth 100000 in
theorem s255 : crun B 25000 k254 = some k255 := by decide +kernel
end BB.Q4
