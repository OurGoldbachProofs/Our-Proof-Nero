import Q473Plus.Cad.OpenStabilizer
import Q473Plus.Cad.Factors

open LieAlgebra Set

namespace Q473Plus.Cad

variable {k L A G : Type*} [NontriviallyNormedField k] [LieRing L] [LieAlgebra k L]
  [IsSemisimple k L] [Module.Finite k L] [NormedRing A] [NormedAlgebra k A]
  [CompleteSpace A] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

theorem finite_core_orbit (ρ : G →* Aˣ) (H : Subgroup G)
    (T : Submodule k A) (ht : ∀ Y, Y ∈ T ↔ groupTangent k ρ H Y)
    (f : L →ₗ[k] A) (hb : ∀ x y, f ⁅x,y⁆ = f x * f y - f y * f x)
    (he : ∀ X, X ∈ LinearMap.range f ↔ groupTangent k ρ ⊤ X) :
    (Set.range fun g => (tangentCore k ρ H).map (adjointLinear k ρ g)).Finite := by
  have hi := tangentCore_ideal ρ H T ht
  refine ((finite_ideals (k := k) (L := L)).image
    (fun I : LieIdeal k L => I.toSubmodule.map f)).subset ?_
  rintro _ ⟨g, rfl⟩
  let M := (tangentCore k ρ H).map (adjointLinear k ρ g)
  have hr : M ≤ LinearMap.range f := by
    rintro _ ⟨Y, hy, rfl⟩
    apply (he _).2
    apply tangent_conjugate ρ ⊤ g (fun _ _ => Subgroup.mem_top _) Y
    obtain ⟨u, hu, hc, _, hd⟩ := hi.1 Y hy
    exact ⟨u, hu, hc, Filter.Eventually.of_forall (fun _ => Subgroup.mem_top _), hd⟩
  let I : LieIdeal k L :=
    { M.comap f with
      lie_mem := by
        intro x y hy
        change f ⁅x,y⁆ ∈ M
        rw [hb]
        obtain ⟨Y, hY, hfy⟩ := (show f y ∈ M from hy)
        rw [← hfy]
        have hx := (he (f x)).1 ⟨x, rfl⟩
        have hx' := tangent_conjugate ρ ⊤ g⁻¹ (fun _ _ => Subgroup.mem_top _) (f x) hx
        refine ⟨_, hi.2 _ Y hx' hY, ?_⟩
        change adjointMatrix ρ g _ = f x * adjointMatrix ρ g Y - adjointMatrix ρ g Y * f x
        simp [adjointMatrix, mul_sub, sub_mul, mul_assoc] }
  refine ⟨I, Set.mem_univ _, ?_⟩
  change (M.comap f).map f = M
  exact Submodule.map_comap_eq_of_le hr

end Q473Plus.Cad
