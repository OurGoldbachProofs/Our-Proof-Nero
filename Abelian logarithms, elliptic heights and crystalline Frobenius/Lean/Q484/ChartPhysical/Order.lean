import Q484.ChartPhysical.PaperRankScale
namespace Q484.ChartPhysical
open Q484.Scales Q484.Smooth
noncomputable def sectionOrder (paper : Bool) (m k : ℕ) : ℕ :=
  if paper then jetOrder m else m * ⌈smoothR m⌉₊^(k+65)
theorem sectionOrder_le (paper : Bool) (m k : ℕ) :
    sectionOrder paper m k ≤ m * ⌈smoothR m⌉₊^(k+65) := by
  cases paper
  · exact le_rfl
  · exact paper_order_le m k
theorem sectionOrder_pos (paper : Bool) (m k : ℕ) (hm : 1 ≤ m) :
    0 < sectionOrder paper m k := by
  have hm' : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m from hm)
  cases paper
  · exact Nat.mul_pos hm (pow_pos (Nat.ceil_pos.mpr (smoothR_pos m)) _)
  · exact Nat.ceil_pos.mpr (mul_pos hm' (pow_pos (smoothR_pos m) 40))
end Q484.ChartPhysical
