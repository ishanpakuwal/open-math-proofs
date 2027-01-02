import BB.S4.KA
namespace BB.Q4
open BB
set_option maxRecDepth 100000 in
theorem s32 : crun B 25000 k31 = some k32 := by decide +kernel
end BB.Q4
