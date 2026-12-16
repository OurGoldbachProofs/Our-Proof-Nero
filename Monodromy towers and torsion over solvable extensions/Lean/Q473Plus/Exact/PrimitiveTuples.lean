import Mathlib

namespace Q473Plus.Exact
variable {p : ℕ} [Fact p.Prime] {V I K : Type*} [TopologicalSpace V]
    [Finite I] [Finite K]

def primitiveTuples (C : Set V) (coord : I → K → V → ℚ_[p]) : Set (I → V) :=
  {y | ∀ i, y i ∈ C ∧ ∃ j, ‖coord i j (y i)‖ = 1}

theorem compactPrimitiveTuples (C : Set V) (hc : IsCompact C)
    (coord : I → K → V → ℚ_[p]) (cont : ∀ i j, Continuous (coord i j)) :
    IsCompact (primitiveTuples C coord) := by
  let W := fun i => C ∩ ⋃ j, {x | ‖coord i j x‖ = 1}
  have h (i : I) : IsCompact (W i) :=
    hc.inter_right (isClosed_iUnion_of_finite fun j =>
      isClosed_eq (cont i j).norm continuous_const)
  have eq : primitiveTuples C coord = Set.univ.pi W := by
    ext y
    simp [primitiveTuples,Set.pi,W]
  rw [eq]
  exact isCompact_univ_pi h

end Q473Plus.Exact
