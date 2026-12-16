import Mathlib

namespace Q484.Main
open MvPolynomial

/-- An integral sample can be fixed before choosing any approximation level.
This applies to arbitrary index sets and every characteristic-zero field. -/
theorem integralAnchor {ι K : Type*} [Field K] [CharZero K]
    (f : MvPolynomial ι ℚ) (hf : f ≠ 0) :
    ∃ a : ι → ℤ, aeval (fun i => (a i : K)) f ≠ 0 := by
  classical
  by_contra! h
  apply hf
  apply MvPolynomial.map_injective (algebraMap ℚ K) (algebraMap ℚ K).injective
  rw [map_zero]
  apply MvPolynomial.funext_set (fun _ => Set.range (fun n : ℤ => (n : K)))
    (fun _ => Set.infinite_range_of_injective Int.cast_injective)
  intro z hz
  have hh : ∀ i, ∃ n : ℤ, (n : K) = z i := fun i => hz i (Set.mem_univ i)
  choose a ha using hh
  rw [map_zero, ← funext ha, eval_map]
  exact h a

end Q484.Main
