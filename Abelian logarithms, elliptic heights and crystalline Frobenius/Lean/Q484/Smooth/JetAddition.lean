import Q484.Smooth.MultiJet
import Q484.Compression.Taylor

namespace Q484.Smooth

theorem jetAddition {d : ℕ} (z w : Fin d → ℂ) (a : Fin d → ℕ) :
    (∑ b ∈ Finset.Iic a,
      (∏ j, z j ^ (a j - b j) / ((a j - b j).factorial : ℂ)) *
      (∏ j, w j ^ b j / ((b j).factorial : ℂ))) =
    ∏ j, (z j + w j) ^ a j / ((a j).factorial : ℂ) := by
  have box : Finset.Iic a = Fintype.piFinset (fun j => Finset.range (a j + 1)) := by
    ext b
    rw [Finset.mem_Iic, Fintype.mem_piFinset]
    simp only [Finset.mem_range, Nat.lt_succ_iff]
    rfl
  have one (j : Fin d) :
      (z j + w j) ^ a j / ((a j).factorial : ℂ) =
        ∑ n ∈ Finset.range (a j + 1),
          z j ^ (a j - n) / ((a j - n).factorial : ℂ) *
            (w j ^ n / (n.factorial : ℂ)) := by
    rw [add_comm (z j), ← Q484.Compression.taylorCoefficient_add]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [box]
  simp only [one]
  rw [Finset.prod_univ_sum]
  exact Finset.sum_congr rfl fun _ _ => (Finset.prod_mul_distrib).symm

end Q484.Smooth
