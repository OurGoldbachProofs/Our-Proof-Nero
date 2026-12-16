import Q484.Spread.NumberField
import Q484.Spread.TransferLog

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Q484.Spread
open Q484.Geometry
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000

variable {F K : Type} [Field F] [Field K] [Algebra F K] [Algebra.IsAlgebraic F K]
  {A : AbelianVariety F} {U : VectorExtension A}
  {ρ : Type} [Fintype ρ] {L : Type} [NontriviallyNormedField L] [CharZero L] [Algebra K L]

def changeChart (T : Type) [Field T] [Algebra F T] [Algebra.IsAlgebraic F T]
    (C : U.parameters ρ) : (baseChangeExtension T U).parameters ρ :=
  vectorChart (U := U) (V := baseChangeExtension T U)
    (baseChangeModel T U.total) (baseChange_respectsAdd T U.total) C

theorem marked_log [IsAlgClosed K] [NumberField F]
    (C : U.parameters ρ) {p : ℕ} (log : (baseChangeExtension K U).points →+ (ρ → L))
    (hl : (baseChangeExtension K U).normalizedLog p (changeChart K C) log)
    (x : (baseChangeExtension K U).points)
    (hd : (baseChangeAbelian K A).cyclicDense
      ((baseChangeExtension K U).project (fieldSource K) x))
    (D : IntermediateField F K) [FiniteDimensional F D] :
    ∃ E : IntermediateField F K, FiniteDimensional F E ∧ NumberField E ∧ D ≤ E ∧
      ∃ (y : (baseChangeExtension E U).points)
        (l : (baseChangeExtension E U).points →+ (ρ → L)),
        markingExtension U E y = x ∧ l y = log x ∧
        DenseRange (fun n : ℤ => pointSupport (baseChangeAbelian E A).variety
          (n • (baseChangeExtension E U).project (fieldSource E) y).toMul) ∧
        ∀ [Algebra E L] [CompatibleScalars E K L],
          (baseChangeExtension E U).normalizedLog p (changeChart E C) l := by
  obtain ⟨E, he, hD, y, hy, hdy⟩ := finite_marked_extension U x hd D
  have nf : NumberField E := NumberField.of_module_finite F E
  refine ⟨E, he, nf, hD, y, log.comp (markingExtension U E), hy,
    congrArg log hy, hdy, ?_⟩
  intro _ _
  exact normalized_transfer (U := U) (V := baseChangeExtension K U)
    (W := baseChangeExtension E U)
    (baseChangeModel K U.total) (baseChange_respectsAdd K U.total) E
    (baseChangeModel E U.total) (baseChange_respectsAdd E U.total) C hl

end
end Q484.Spread

