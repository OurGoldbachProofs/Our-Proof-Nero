import Q473Plus.Cad.FiniteOrbit
import Q473Plus.Cad.TangentSpace
import Q473Plus.Cad.Tower

open Set LieAlgebra

namespace Q473Plus.Cad

variable {k L A G : Type*} [NontriviallyNormedField k] [CompleteSpace k]
  [LieRing L] [LieAlgebra k L] [IsSemisimple k L] [Module.Finite k L]
  [NormedRing A] [NormedAlgebra k A] [FiniteDimensional k A] [CompleteSpace A]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]

theorem stable_level (ρ : G →* Aˣ) (hc : Continuous fun g => (ρ g : A))
    (H : Subgroup G) (f : L →ₗ[k] A)
    (hb : ∀ x y, f ⁅x,y⁆ = f x * f y - f y * f x)
    (he : ∀ X, X ∈ LinearMap.range f ↔ groupTangent k ρ ⊤ X)
    (T : ℕ → Set G) (ht : ∀ j, IsClosed (T j)) (hm : Antitone T)
    (hi : (⋂ j, T j) = (H : Set G)) :
    ∃ b, ∀ j ≥ b, ∀ g ∈ T j, ∀ Y ∈ tangentCore k ρ H,
      adjointMatrix ρ g Y ∈ tangentCore k ρ H := by
  let N := tangentCore k ρ H
  have hf := finite_core_orbit ρ H (curveSpace k ρ H) (fun _ => Iff.rfl) f hb he
  have ho := open_adjoint_stabilizer ρ hc N hf
    (fun g => (N.map (adjointLinear k ρ g)).isClosed_of_finiteDimensional)
  have hnorm (g : G) (hg : g ∈ H) (Y : A) (hy : Y ∈ N) : adjointMatrix ρ g Y ∈ N :=
    core_normalized ρ H (curveSpace k ρ H) (fun _ => Iff.rfl) g
      (fun _ h => H.mul_mem (H.mul_mem hg h) (H.inv_mem hg)) Y hy
  have hsub (g : G) (hg : g ∈ H) : N.map (adjointLinear k ρ g) = N := by
    apply le_antisymm
    · rintro _ ⟨Y, hY, rfl⟩
      exact hnorm g hg Y hY
    · intro Y hY
      refine ⟨_, hnorm _ (H.inv_mem hg) Y hY, ?_⟩
      change adjointMatrix ρ g (adjointMatrix ρ g⁻¹ Y) = Y
      simp [adjointMatrix, mul_assoc]
  obtain ⟨b, h⟩ := tower_avoid T ht hm _ ho.isClosed_compl (by
    rw [hi]
    exact fun g hg hg' => hg (hsub g hg'))
  refine ⟨b, fun j hj g hg Y hY => ?_⟩
  have heq : N.map (adjointLinear k ρ g) = N := not_not.mp (h j hj g hg)
  exact (show N.map (adjointLinear k ρ g) ≤ N from heq.le)
    (show adjointMatrix ρ g Y ∈ N.map (adjointLinear k ρ g) from ⟨Y, hY, rfl⟩)

end Q473Plus.Cad
