import Q484.Spread.NumberField

open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Spread
open scoped CategoryTheory.MonObj CategoryTheory.Obj
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000

namespace Q484.Readout

theorem imaginaryField (F Ω : Type*) [Field F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω] :
    ∃ D : IntermediateField F Ω, FiniteDimensional F D ∧
      ∀ E : IntermediateField F Ω, D ≤ E → ∃ i : E, i^2 = -1 := by
  let : IsAlgClosed Ω := IsAlgClosure.isAlgClosed F
  obtain ⟨i, hi⟩ := IsAlgClosed.isSquare (-1 : Ω)
  refine ⟨IntermediateField.adjoin F {i}, IntermediateField.adjoin.finiteDimensional
    (Algebra.IsAlgebraic.isAlgebraic (R := F) i).isIntegral, ?_⟩
  intro E h
  refine ⟨⟨i, h (IntermediateField.mem_adjoin_simple_self F i)⟩, ?_⟩
  apply Subtype.ext
  change i^2 = (-1 : Ω)
  rw [pow_two]
  exact hi.symm

set_option backward.isDefEq.respectTransparency false in
theorem finite_marked_imaginary_extension {F Ω : Type} [Field F] [Field Ω]
    [Algebra F Ω] [IsAlgClosure F Ω]
    {A : AbelianVariety F} (U : VectorExtension A)
    (x : (baseChangeExtension Ω U).points)
    (hd : (baseChangeAbelian Ω A).cyclicDense
      ((baseChangeExtension Ω U).project (fieldSource Ω) x)) :
    ∃ E : IntermediateField F Ω, FiniteDimensional F E ∧ (∃ i : E, i^2 = -1) ∧
      ∃ y : (baseChangeExtension E U).points, markingExtension U E y = x ∧
        DenseRange (fun n : ℤ => pointSupport (baseChangeAbelian E A).variety
          (n • (baseChangeExtension E U).project (fieldSource E) y).toMul) := by
  let : IsAlgClosed Ω := IsAlgClosure.isAlgClosed F
  obtain ⟨D, hD, hi⟩ := imaginaryField F Ω
  obtain ⟨E, hE, h, hy⟩ := finite_marked_extension U x hd D
  exact ⟨E, hE, hi E h, hy⟩

end Q484.Readout

