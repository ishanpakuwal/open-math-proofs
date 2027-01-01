import CB.Hexa

namespace CB

/-- The unit cube itself satisfies all hypotheses of `main`. -/
theorem cube_ok : NineDistances cube ∧ PlanarFaces cube ∧ Convex cube := by
  refine ⟨?_, ?_, ?_⟩
  · simp [NineDistances, sqd, dot, cube]; norm_num
  · intro f hf
    simp only [faces, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [orient, det3, cube] <;> norm_num
  · intro f hf v w hv hw
    simp only [faces, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl <;>
      fin_cases v <;> fin_cases w <;> simp_all [OnFace, orient, det3, cube] <;> norm_num

end CB
