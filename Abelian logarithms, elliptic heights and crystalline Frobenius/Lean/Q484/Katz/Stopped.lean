import Q484.Katz.ElevenDegree
import Q484.JointCrystal.Unmarked

namespace Q484.Katz.ShortFamily
open Q484.Crystal Q484.JointCrystal

noncomputable section
local instance : Fintype (Col Empty Empty) := colFintype Empty Empty
local instance : DecidableEq (Col Empty Empty) := Classical.typeDecidableEq _
variable {F K : Type} [Field F] [Field K] [Algebra F K] [CharZero K] [CharZero F]
    (D : ShortFamily F K)

def stopped : Prop := ∀ x y, D.admissible x y →
  ∃ U V : Matrix (Fin 2) (Fin 2) ℂ, U.det = V.det ∧ U.det ≠ 0 ∧
    StoppedComparison pureReduction 0 (D.comparison x y) U (unmarkedColumns V U)

theorem degree_of_stopped (h : D.stopped) : D.physicalByDegree := by
  intro x y ha
  obtain ⟨U,V,he,hu,hc⟩ := h x y ha
  exact ⟨U,hu,physical_unmarked _ U V he hu hc⟩

end
end Q484.Katz.ShortFamily
