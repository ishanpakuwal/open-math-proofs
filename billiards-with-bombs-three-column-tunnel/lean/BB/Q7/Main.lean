import BB.Q7.C56
namespace BB.Q7
open BB
set_option maxRecDepth 100000 in
theorem reach : crun B 1382393 ⟨0, 0, true, true, 7, 0⟩ = some k56 := by
  have h := crun_trans (crun_trans (crun_trans (crun_trans (crun_trans (crun_trans (crun_trans (crun_trans (crun_trans (crun_trans (crun_trans (crun_trans (crun_trans (crun_trans (crun_trans (crun_trans (crun_trans (crun_trans (crun_trans (crun_trans (crun_trans (crun_trans (crun_trans (crun_trans (crun_trans (crun_trans (crun_trans (crun_trans (crun_trans (crun_trans (crun_trans (crun_trans (crun_trans (crun_trans (crun_trans (crun_trans (crun_trans (crun_trans (crun_trans (crun_trans (crun_trans (crun_trans (crun_trans (crun_trans (crun_trans (crun_trans (crun_trans (crun_trans (crun_trans (crun_trans (crun_trans (crun_trans (crun_trans (crun_trans (crun_trans (s1) s2) s3) s4) s5) s6) s7) s8) s9) s10) s11) s12) s13) s14) s15) s16) s17) s18) s19) s20) s21) s22) s23) s24) s25) s26) s27) s28) s29) s30) s31) s32) s33) s34) s35) s36) s37) s38) s39) s40) s41) s42) s43) s44) s45) s46) s47) s48) s49) s50) s51) s52) s53) s54) s55) s56
  exact h
set_option maxRecDepth 100000 in
theorem tail : checkTail B k56 (-2) (6) 21 60 107 131 162 (-46) (1) = true := by decide +kernel
theorem tunnel : Tunnel 7 1382393 (-2) (6) 60 107 131 162 (-46) (1) :=
  tunnel_of_check (checkGen_of (by norm_num) reach tail) (by norm_num)
end BB.Q7
