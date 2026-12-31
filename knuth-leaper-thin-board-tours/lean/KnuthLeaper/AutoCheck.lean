import KnuthLeaper.AutoData

namespace KL.Auto

theorem check0 : checkInit T0 = true := by decide +kernel
theorem check1 : checkStep T0 T1 = true := by decide +kernel
theorem check2 : checkStep T1 T2 = true := by decide +kernel
theorem check3 : checkStep T2 T3 = true := by decide +kernel
theorem check4 : checkStep T3 T4 = true := by decide +kernel
theorem check5 : checkStep T4 T5 = true := by decide +kernel
theorem check6 : checkStep T5 T6 = true := by decide +kernel
theorem check7 : checkStep T6 T3 = true := by decide +kernel
theorem checkA3 : checkAcc T3 = true := by decide +kernel
theorem checkA5 : checkAcc T5 = true := by decide +kernel

end KL.Auto
