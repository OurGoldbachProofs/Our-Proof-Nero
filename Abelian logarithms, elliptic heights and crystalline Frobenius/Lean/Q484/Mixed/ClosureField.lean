import Mathlib

namespace Q484.Mixed
noncomputable section

variable {K F L : Type*} [Field K] [Field F] [NormedField L]
  [Algebra K F] [Algebra K L] (σ : F →ₐ[K] L)

def closureField : IntermediateField K L where
  toSubalgebra := σ.fieldRange.toSubalgebra.topologicalClosure
  inv_mem' := fun {_} hx => σ.fieldRange.toSubfield.topologicalClosure.inv_mem hx

theorem closureField_carrier :
    (closureField σ : Set L) = closure (Set.range σ) := rfl

theorem closureField_complete [CompleteSpace L] : CompleteSpace (closureField σ) := by
  have hc : IsClosed (closureField σ : Set L) := by
    rw [closureField_carrier]
    exact isClosed_closure
  exact hc.isComplete.completeSpace_coe

def closureFieldMap : F →ₐ[K] closureField σ :=
  σ.codRestrict (closureField σ).toSubalgebra (fun x => by
    change σ x ∈ closure (Set.range σ)
    exact subset_closure ⟨x, rfl⟩)

@[simp] theorem closureFieldMap_apply (x : F) :
    (closureFieldMap σ x : L) = σ x := rfl

theorem closureFieldMap_comp :
    (closureField σ).val.comp (closureFieldMap σ) = σ :=
  AlgHom.ext fun _ => rfl

theorem closureFieldMap_injective : Function.Injective (closureFieldMap σ) :=
  (closureFieldMap σ).injective

theorem closureFieldMap_dense : DenseRange (closureFieldMap σ) := by
  intro y
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  have hy : (y : L) ∈ closure (Set.range σ) := y.property
  obtain ⟨_, ⟨x, rfl⟩, hx⟩ := Metric.mem_closure_iff.mp hy ε hε
  exact ⟨closureFieldMap σ x, ⟨x, rfl⟩, hx⟩

def closureFieldAlgebra : Algebra F (closureField σ) :=
  (closureFieldMap σ).toRingHom.toAlgebra

theorem closureField_algebraMap_dense :
    letI := closureFieldAlgebra σ
    DenseRange (algebraMap F (closureField σ)) :=
  closureFieldMap_dense σ

theorem closureField_algebraMap_apply (x : F) :
    letI := closureFieldAlgebra σ
    (algebraMap F (closureField σ) x : L) = σ x := rfl

theorem closureField_isometry : Isometry (closureField σ).val :=
  fun _ _ => rfl

def closureFieldInclusion :
    letI := closureFieldAlgebra σ
    letI := σ.toRingHom.toAlgebra
    (closureField σ) →ₐ[F] L := by
  letI := closureFieldAlgebra σ
  letI := σ.toRingHom.toAlgebra
  exact { toRingHom := (closureField σ).val.toRingHom
          commutes' := fun _ => rfl }

theorem closureFieldInclusion_isometry :
    letI := closureFieldAlgebra σ
    letI := σ.toRingHom.toAlgebra
    Isometry (closureFieldInclusion σ) :=
  fun _ _ => rfl

theorem closureFieldInclusion_norm (x : closureField σ) :
    letI := closureFieldAlgebra σ
    letI := σ.toRingHom.toAlgebra
    ‖closureFieldInclusion σ x‖ = ‖x‖ := rfl

theorem closureField_val_norm (x : closureField σ) :
    ‖(closureField σ).val x‖ = ‖x‖ := rfl

theorem closureFieldMap_norm (x : F) :
    ‖closureFieldMap σ x‖ = ‖σ x‖ := rfl

theorem closureField_algebraMap_norm (x : F) :
    letI := closureFieldAlgebra σ
    ‖algebraMap F (closureField σ) x‖ = ‖σ x‖ := rfl

theorem closureField_tower :
    letI := closureFieldAlgebra σ
    IsScalarTower K F (closureField σ) := by
  letI := closureFieldAlgebra σ
  exact IsScalarTower.of_algebraMap_eq fun x => ((closureFieldMap σ).commutes x).symm

end
end Q484.Mixed
