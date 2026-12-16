import Q473Plus.Cad.CoreStable

open Set

namespace Q473Plus.Cad

variable {k A G : Type*} [NontriviallyNormedField k] [NormedRing A]
  [NormedAlgebra k A] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

theorem open_adjoint_stabilizer (ρ : G →* Aˣ) (hc : Continuous fun g => (ρ g : A))
    (N : Submodule k A)
    (hfin : (Set.range fun g => N.map (adjointLinear k ρ g)).Finite)
    (hclosed : ∀ g, IsClosed ((N.map (adjointLinear k ρ g)) : Set A)) :
    IsOpen {g | N.map (adjointLinear k ρ g) = N} := by
  let F := fun g => N.map (adjointLinear k ρ g)
  have hone : F 1 = N := by
    ext x
    change (∃ y ∈ N, adjointMatrix ρ 1 y = x) ↔ x ∈ N
    simp [adjointMatrix]
  have hn : IsClosed (N : Set A) := hone ▸ (show IsClosed (F 1 : Set A) from hclosed 1)
  have hf (M : Submodule k A) (hm : M ∈ Set.range F) : IsClosed {g | F g = M} := by
    obtain ⟨a, rfl⟩ := hm
    have he : {g | F g = F a} =
        (⋂ x : N, {g | adjointMatrix ρ g x.val ∈ F a}) ∩
        (⋂ y : F a, {g | adjointMatrix ρ g⁻¹ y.val ∈ N}) := by
      ext g
      simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter]
      constructor
      · intro h
        constructor
        · intro x
          rw [← h]
          exact ⟨x.val, x.property, rfl⟩
        · intro y
          obtain ⟨x, hx, he⟩ := (show y.val ∈ F g from h.symm ▸ y.property)
          change adjointMatrix ρ g x = y.val at he
          rw [← he]
          simpa [adjointMatrix, mul_assoc] using hx
      · rintro ⟨h₁, h₂⟩
        apply le_antisymm
        · rintro _ ⟨x, hx, rfl⟩
          exact h₁ ⟨x, hx⟩
        · intro y hy
          refine ⟨_, h₂ ⟨y, hy⟩, ?_⟩
          change adjointMatrix ρ g (adjointMatrix ρ g⁻¹ y) = y
          simp [adjointMatrix, mul_assoc]
    rw [he]
    have hcont (x : A) : Continuous fun g => adjointMatrix ρ g x :=
      (hc.mul continuous_const).mul (hc.comp continuous_inv)
    exact (isClosed_iInter fun x : N => (hclosed a).preimage (hcont x.val)).inter
      (isClosed_iInter fun y : F a => hn.preimage ((hcont y.val).comp continuous_inv))
  have he : {g | F g = N}ᶜ = ⋃ M ∈ Set.range F \ {N}, {g | F g = M} := by
    ext g
    simp only [mem_compl_iff, mem_ofPred_eq, mem_iUnion, mem_sdiff, mem_singleton_iff]
    exact ⟨fun h => ⟨F g, ⟨⟨g, rfl⟩, h⟩, rfl⟩, by rintro ⟨_, ⟨_, h⟩, rfl⟩; exact h⟩
  apply isClosed_compl_iff.mp
  rw [show {g | N.map (adjointLinear k ρ g) = N}ᶜ = _ from he]
  exact hfin.sdiff.isClosed_biUnion fun M hM => hf M hM.1

end Q473Plus.Cad
