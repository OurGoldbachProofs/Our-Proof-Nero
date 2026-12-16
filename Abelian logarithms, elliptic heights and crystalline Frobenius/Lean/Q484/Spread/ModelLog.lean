import Q484.Spread.MarkedLog

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Q484.Spread
open Q484.Geometry
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1400000

variable {F K : Type} [Field F] [Field K] [Algebra F K] [Algebra.IsAlgebraic F K]
  {A : AbelianVariety F} {B : AbelianVariety K}
  {U : VectorExtension A} {V : VectorExtension B}
  (M : Model A.variety B.variety) (P : Model U.total V.total)
  (hm : M.respectsAdd) (hp : P.respectsAdd)
  (hK : V.projection.left ≫ M.proj = P.proj ≫ U.projection.left)
  {ρ : Type} [Fintype ρ] {L : Type} [NontriviallyNormedField L] [CharZero L] [Algebra K L]

include hm hK in
theorem model_marked_log [IsAlgClosed K] [NumberField F]
    (C : U.parameters ρ) {p : ℕ} (log : V.points →+ (ρ → L))
    (hl : V.normalizedLog p (vectorChart P hp C) log)
    (x : V.points) (hd : B.cyclicDense (V.project (fieldSource K) x))
    (D : IntermediateField F K) [FiniteDimensional F D] :
    ∃ E : IntermediateField F K, FiniteDimensional F E ∧ NumberField E ∧ D ≤ E ∧
      ∃ (y : (baseChangeExtension E U).points)
        (l : (baseChangeExtension E U).points →+ (ρ → L)),
        P.transfer hp E (baseChangeModel E U.total) (baseChange_respectsAdd E U.total) y = x ∧
        l y = log x ∧
        DenseRange (fun n : ℤ => pointSupport (baseChangeAbelian E A).variety
          (n • (baseChangeExtension E U).project (fieldSource E) y).toMul) ∧
        ∀ [Algebra E L] [CompatibleScalars E K L],
          (baseChangeExtension E U).normalizedLog p (changeChart E C) l := by
  obtain ⟨E, he, hD, h⟩ := finite_dense_marking M P hm hp hK x hd D
  obtain ⟨y, hy, hdy⟩ := h (C := baseChangeAbelian E A) (W := baseChangeExtension E U)
    (baseChangeModel E A.variety) (baseChangeModel E U.total)
    (baseChange_respectsAdd E A.variety) (baseChange_respectsAdd E U.total)
    (baseChange_projection U E)
  refine ⟨E, he, NumberField.of_module_finite F E, hD, y,
    log.comp (P.transfer hp E (baseChangeModel E U.total) (baseChange_respectsAdd E U.total)),
    hy, congrArg log hy, hdy, ?_⟩
  intro _ _
  exact normalized_transfer (W := baseChangeExtension E U) P hp E
    (baseChangeModel E U.total) (baseChange_respectsAdd E U.total) C hl

end
end Q484.Spread

