import Q473Plus.Cad.SmallGenerators

open Filter Topology NormedSpace Set

namespace Q473Plus.Cad

variable {p : ℕ} [Fact p.Prime] {A G : Type*} [NormedRing A]
  [NormedAlgebra ℚ_[p] A] [CompleteSpace A] [FiniteDimensional ℚ_[p] A]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]

theorem dense_generators (hr : 0 < (expSeries ℚ_[p] A).radius) (ρ : G →* Aˣ)
    (he : IsEmbedding (fun g => (ρ g : A))) :
    ∃ S : Finset G, Dense (Subgroup.closure (S : Set G) : Set G) := by
  classical
  obtain ⟨S, ho⟩ := small_generators hr ρ he
  let H := (Subgroup.closure (S : Set G)).topologicalClosure
  let V := fun g : G => {x | g⁻¹ * x ∈ H}
  have hV (g : G) : IsOpen (V g) :=
    ho.preimage (show Continuous (fun x : G => g⁻¹ * x) by fun_prop)
  have hcover : (univ : Set G) ⊆ ⋃ g, V g := by
    intro x _
    exact mem_iUnion.mpr ⟨x, show x⁻¹ * x ∈ H by simp⟩
  obtain ⟨T, hT⟩ := isCompact_univ.elim_finite_subcover V hV hcover
  let K := (Subgroup.closure ((↑(S ∪ T)) : Set G)).topologicalClosure
  have hle : H ≤ K := Subgroup.topologicalClosure_mono
    (Subgroup.closure_mono (by simp))
  refine ⟨S ∪ T, fun x => ?_⟩
  obtain ⟨g,hg⟩ := mem_iUnion.mp (hT (mem_univ x))
  obtain ⟨hgt,hgx⟩ := mem_iUnion.mp hg
  have hgK : g ∈ K := (Subgroup.le_topologicalClosure _)
    (Subgroup.subset_closure (Finset.mem_union_right _ hgt))
  change x ∈ K
  simpa using K.mul_mem hgK (hle (show g⁻¹ * x ∈ H from hgx))

end Q473Plus.Cad
