import Q473Plus.Cad.CongruenceImages
import Q473Plus.Cad.DenseGenerators

open Topology NormedSpace Set

namespace Q473Plus.Cad

variable {p : ℕ} [Fact p.Prime] {A G : Type*} [NormedRing A]
  [NormedAlgebra ℚ_[p] A] [CompleteSpace A] [FiniteDimensional ℚ_[p] A]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {K : ℕ → Type*} [∀ k, Group (K k)] [∀ k, Finite (K k)]

theorem matrix_isolation (hr : 0 < (expSeries ℚ_[p] A).radius) (ρ : G →* Aˣ)
    (he : IsEmbedding (fun g => (ρ g : A))) (π : ∀ j, G →* K j)
    (hm : Antitone fun j => (π j).ker)
    (hf : ∀ j y, IsClosed {x | π j x = y})
    (hs : ∀ x : G, (∀ j, π j x = 1) → x = 1)
    (hp : ∀ i, 0 < i → ∀ j, IsPGroup p ((π j).comp (π i).ker.subtype).range)
    (H : Subgroup G) (hc : IsClosed (H : Set G)) (hn : H.index ≠ 0) :
    ∃ j, ∀ L : Subgroup G, IsClosed (L : Set G) → L.map (π j) = H.map (π j) → L = H := by
  refine isolate_congruence_images π hm hf hs ?_ hp H hc hn
  intro i _
  have ht : IsClosed ((π i).ker : Set G) := hf i 1
  haveI : CompactSpace (π i).ker := isCompact_iff_compactSpace.mp ht.isCompact
  exact dense_generators hr (ρ.comp (π i).ker.subtype) (he.comp IsEmbedding.subtypeVal)

end Q473Plus.Cad
