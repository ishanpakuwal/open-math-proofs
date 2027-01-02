import BB.S11.KA
namespace BB.Q11
open BB
set_option maxRecDepth 100000 in
theorem s32 : crun B 25000 k31 = some k32 := by decide +kernel
end BB.Q11
