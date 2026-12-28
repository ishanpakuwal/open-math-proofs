import Dpt.Sound
import Dpt.Certs
namespace Dpt

lemma all_ok4 : ∀ s ∈ starts 4, ∃ c r, checkStart 4 s c = some r := by
  rw [starts4_eq]
  intro s hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl
  exacts [⟨_, _, ok4_0⟩]

lemma all_ok5 : ∀ s ∈ starts 5, ∃ c r, checkStart 5 s c = some r := by
  rw [starts5_eq]
  intro s hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  exacts [⟨_, _, ok5_0⟩, ⟨_, _, ok5_1⟩, ⟨_, _, ok5_2⟩, ⟨_, _, ok5_3⟩, ⟨_, _, ok5_4⟩, ⟨_, _, ok5_5⟩, ⟨_, _, ok5_6⟩]

lemma all_ok6 : ∀ s ∈ starts 6, ∃ c r, checkStart 6 s c = some r := by
  rw [starts6_eq]
  intro s hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  exacts [⟨_, _, ok6_0⟩, ⟨_, _, ok6_1⟩, ⟨_, _, ok6_2⟩, ⟨_, _, ok6_3⟩, ⟨_, _, ok6_4⟩, ⟨_, _, ok6_5⟩, ⟨_, _, ok6_6⟩, ⟨_, _, ok6_7⟩, ⟨_, _, ok6_8⟩, ⟨_, _, ok6_9⟩, ⟨_, _, ok6_10⟩, ⟨_, _, ok6_11⟩, ⟨_, _, ok6_12⟩, ⟨_, _, ok6_13⟩, ⟨_, _, ok6_14⟩, ⟨_, _, ok6_15⟩, ⟨_, _, ok6_16⟩, ⟨_, _, ok6_17⟩, ⟨_, _, ok6_18⟩, ⟨_, _, ok6_19⟩, ⟨_, _, ok6_20⟩, ⟨_, _, ok6_21⟩, ⟨_, _, ok6_22⟩, ⟨_, _, ok6_23⟩, ⟨_, _, ok6_24⟩, ⟨_, _, ok6_25⟩, ⟨_, _, ok6_26⟩, ⟨_, _, ok6_27⟩, ⟨_, _, ok6_28⟩, ⟨_, _, ok6_29⟩, ⟨_, _, ok6_30⟩, ⟨_, _, ok6_31⟩, ⟨_, _, ok6_32⟩, ⟨_, _, ok6_33⟩, ⟨_, _, ok6_34⟩, ⟨_, _, ok6_35⟩, ⟨_, _, ok6_36⟩, ⟨_, _, ok6_37⟩, ⟨_, _, ok6_38⟩, ⟨_, _, ok6_39⟩, ⟨_, _, ok6_40⟩, ⟨_, _, ok6_41⟩, ⟨_, _, ok6_42⟩, ⟨_, _, ok6_43⟩, ⟨_, _, ok6_44⟩, ⟨_, _, ok6_45⟩, ⟨_, _, ok6_46⟩, ⟨_, _, ok6_47⟩, ⟨_, _, ok6_48⟩]

/-- The finite step: no valid code set contains a canonical starting triple (4, 5 or 6 coordinates). -/
theorem finite_step {m : ℕ} (hm : m = 4 ∨ m = 5 ∨ m = 6) {X : Finset ℕ} (hV : Valid m X)
    {u v w : ℕ} (hu : u ∈ X) (hv : v ∈ X) (hw : w ∈ X) (h1 : startU u = true)
    (h2 : startV v = true) (h3 : startW w = true) (h4 : noFFF m u v w = true) : False := by
  have hs := mem_starts (hV.lt u hu) (hV.lt v hv) (hV.lt w hw) h1 h2 h3 h4
  have hall : ∀ s ∈ starts m, ∃ c r, checkStart m s c = some r := by
    rcases hm with rfl | rfl | rfl
    · exact all_ok4
    · exact all_ok5
    · exact all_ok6
  obtain ⟨c, r, h⟩ := hall _ hs
  exact checkStart_sound h hV hu hv hw

end Dpt
