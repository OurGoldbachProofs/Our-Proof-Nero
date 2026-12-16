import Q484.CrystalFull.LocalAction
import Q484.CrystalFull.LocalBase

namespace Q484.CrystalFull
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem localAlgebraicRingStable (g : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)
    (x : localAlgebraicRing p) :
    localClosureMap ℚ_[p] (PadicAlgCl p) g x.val ∈ localAlgebraicRing p := by
  rw [localAlgebraicRing_mem]
  change ‖g x.val.val‖ ≤ 1
  have h : ‖g x.val.val‖ = ‖x.val.val‖ := (spectralNorm_eq_of_equiv g x.val.val).symm
  rw [h]
  exact (localAlgebraicRing_mem p x.val).mp x.property

def localAlgebraicRingAction :
    MulSemiringAction (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) (localAlgebraicRing p) :=
  localRingAction ℚ_[p] (PadicAlgCl p) (localAlgebraicRing p) (localAlgebraicRingStable p)

theorem localAlgebraicRingAction_apply (g : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)
    (x : localAlgebraicRing p) :
    letI := localAlgebraicRingAction p
    (g • x : localAlgebraicRing p).val.val = g x.val.val := rfl

theorem localAlgebraicRingContinuous [TopologicalSpace (localAlgebraicRing p)]
    [DiscreteTopology (localAlgebraicRing p)] :
    letI := localAlgebraicRingAction p
    ContinuousSMul (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) (localAlgebraicRing p) :=
  localRingContinuous ℚ_[p] (PadicAlgCl p) (localAlgebraicRing p) (localAlgebraicRingStable p)

end
end Q484.CrystalFull
