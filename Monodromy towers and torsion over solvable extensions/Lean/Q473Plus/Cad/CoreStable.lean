import Q473Plus.Cad.Displacement
import Q473Plus.Cad.Core

namespace Q473Plus.Cad

variable {k A G : Type*} [NontriviallyNormedField k] [NormedRing A]
  [NormedAlgebra k A] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

def adjointLinear (k : Type*) [NontriviallyNormedField k] [NormedAlgebra k A]
    (ρ : G →* Aˣ) (g : G) : A →ₗ[k] A where
  toFun := adjointMatrix ρ g
  map_add' := by intros; simp only [adjointMatrix, mul_add, add_mul]
  map_smul' := by intros; simp only [adjointMatrix, mul_smul_comm, smul_mul_assoc, RingHom.id_apply]

theorem core_normalized [CompleteSpace A] (ρ : G →* Aˣ) (H : Subgroup G)
    (T : Submodule k A) (ht : ∀ Y, Y ∈ T ↔ groupTangent k ρ H Y)
    (g : G) (hg : ∀ a ∈ H, g * a * g⁻¹ ∈ H) :
    ∀ Y ∈ tangentCore k ρ H, adjointMatrix ρ g Y ∈ tangentCore k ρ H := by
  have hi := tangentCore_ideal ρ H T ht
  let M := (tangentCore k ρ H).map (adjointLinear k ρ g)
  have hm : IsTangentIdeal ρ H M := by
    constructor
    · rintro _ ⟨Y, hy, rfl⟩
      exact tangent_conjugate ρ H g hg Y (hi.1 Y hy)
    · rintro X _ hx ⟨Y, hy, rfl⟩
      have hx' := tangent_conjugate ρ ⊤ g⁻¹ (fun _ _ => Subgroup.mem_top _) X hx
      refine ⟨_, hi.2 _ Y hx' hy, ?_⟩
      change adjointMatrix ρ g _ = X * adjointMatrix ρ g Y - adjointMatrix ρ g Y * X
      simp [adjointMatrix, map_inv, mul_sub, sub_mul, mul_assoc]
  intro Y hy
  exact le_tangentCore ρ H M hm (show adjointMatrix ρ g Y ∈ M from ⟨Y, hy, rfl⟩)

end Q473Plus.Cad
