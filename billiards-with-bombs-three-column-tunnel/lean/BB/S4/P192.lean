import BB.S4.KA
namespace BB.Q4
open BB
set_option maxRecDepth 100000 in
theorem s192 : crun B 25000 k191 = some k192 := by decide +kernel
end BB.Q4
