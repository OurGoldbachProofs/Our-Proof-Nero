import Q473Plus.Cad.Ideal

namespace Q473Plus.Cad

variable {k A G : Type*} [NontriviallyNormedField k] [NormedRing A]
  [NormedAlgebra k A] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

def IsTangentIdeal (ρ : G →* Aˣ) (H : Subgroup G) (M : Submodule k A) : Prop :=
  (∀ Y ∈ M, groupTangent k ρ H Y) ∧
  ∀ X Y, groupTangent k ρ ⊤ X → Y ∈ M → X * Y - Y * X ∈ M

noncomputable def tangentCore (k : Type*) [NontriviallyNormedField k] [NormedAlgebra k A]
    (ρ : G →* Aˣ) (H : Subgroup G) : Submodule k A :=
  ⨆ M : {M : Submodule k A // IsTangentIdeal ρ H M}, M.val

theorem le_tangentCore (ρ : G →* Aˣ) (H : Subgroup G) (M : Submodule k A)
    (hm : IsTangentIdeal ρ H M) : M ≤ tangentCore k ρ H :=
  le_iSup (fun T : {T : Submodule k A // IsTangentIdeal ρ H T} => T.val) ⟨M, hm⟩

theorem tangentCore_ideal (ρ : G →* Aˣ) (H : Subgroup G)
    (T : Submodule k A) (ht : ∀ Y, Y ∈ T ↔ groupTangent k ρ H Y) :
    IsTangentIdeal ρ H (tangentCore k ρ H) := by
  constructor
  · have hle : tangentCore k ρ H ≤ T := by
      apply iSup_le
      exact fun M y hy => (ht y).2 (M.property.1 y hy)
    exact fun Y hY => (ht Y).1 (hle hY)
  · intro X Y hx hy
    refine Submodule.iSup_induction
      (motive := fun Z => X * Z - Z * X ∈ tangentCore k ρ H)
      (fun M : {M : Submodule k A // IsTangentIdeal ρ H M} => M.val) hy ?_ ?_ ?_
    · intro M y h
      exact le_tangentCore ρ H M.val M.property (M.property.2 X y hx h)
    · simp
    · intro a b ha hb
      rw [mul_add, add_mul, add_sub_add_comm]
      exact (tangentCore k ρ H).add_mem ha hb

end Q473Plus.Cad
