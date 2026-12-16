import Mathlib

namespace Q484.Rank
noncomputable section

variable (p : ℕ) [Fact p.Prime]

theorem complexPadic_dense : Dense {z : ℂ_[p] | IsAlgebraic ℚ_[p] z} := by
  have hd : Dense (Set.range (fun x : PadicAlgCl p => (x : ℂ_[p]))) :=
    UniformSpace.Completion.denseRange_coe
  apply hd.mono
  rintro _ ⟨x, rfl⟩
  exact (Algebra.IsAlgebraic.isAlgebraic (R := ℚ_[p]) x).algHom
    (IsScalarTower.toAlgHom ℚ_[p] (PadicAlgCl p) ℂ_[p])

noncomputable abbrev complexPadicAlgebra : Algebra (AlgebraicClosure ℚ) ℂ_[p] :=
  (IsAlgClosed.lift : AlgebraicClosure ℚ →ₐ[ℚ] ℂ_[p]).toRingHom.toAlgebra

theorem complexPadic_nonempty : Nonempty (Algebra (AlgebraicClosure ℚ) ℂ_[p]) :=
  ⟨complexPadicAlgebra p⟩

example : NontriviallyNormedField ℂ_[p] := inferInstance
example : CharZero ℂ_[p] := inferInstance
example : NormedAlgebra ℚ_[p] ℂ_[p] := inferInstance
example : CompleteSpace ℂ_[p] := inferInstance
example : IsAlgClosed ℂ_[p] := inferInstance
example : Field (AlgebraicClosure ℚ) := inferInstance
example : CharZero (AlgebraicClosure ℚ) := inferInstance
example : IsAlgClosed (AlgebraicClosure ℚ) := inferInstance
example : Algebra.IsAlgebraic ℚ (AlgebraicClosure ℚ) := inferInstance

end
end Q484.Rank
