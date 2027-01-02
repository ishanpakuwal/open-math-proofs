import BB.S4.KA
namespace BB.Q4
open BB
set_option maxRecDepth 100000 in
theorem s121 : crun B 25000 k120 = some k121 := by decide +kernel
end BB.Q4
