import Q473Plus.Cad.MatrixIsolation
import Q473Plus.Cad.RationalImages

open Filter Topology NormedSpace Set

namespace Q473Plus.Cad

variable {p : ℕ} [Fact p.Prime] {A G : Type*} [NormedRing A]
  [NormedAlgebra ℚ_[p] A] [CompleteSpace A] [FiniteDimensional ℚ_[p] A]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {K : ℕ → Type*} [∀ k, Group (K k)] [∀ k, Finite (K k)]

theorem matrix_rational_images {X : Type*} (hr : 0 < (expSeries ℚ_[p] A).radius) (ρ : G →* Aˣ) (he : IsEmbedding (fun g => (ρ g : A))) (π : ∀ j, G →* K j)
    (hf : ∀ j y, IsClosed {x | π j x = y})
    (hker : Antitone (fun j => (π j).ker))
    (hsep : ∀ x : G, (∀ j, π j x = 1) → x = 1)
    (hp : ∀ i, 0 < i → ∀ j, IsPGroup p ((π j).comp (π i).ker.subtype).range)
    (D : Subgroup G) (hd : IsClosed (D : Set G))
    (L : X → Subgroup G) (hc : ∀ x, IsClosed (L x : Set G))
    (hs : ∀ x g, ∃ y ∈ L x, y⁻¹ * g ∈ D)
    (Z : ℕ → Set X) (hz : Monotone Z)
    (geometric : ∀ T : ℕ → Subgroup G, Antitone T →
      (∀ j, IsClosed (T j : Set G)) → (∀ j, (T j).FiniteIndex) →
      (∀ j, ∀ g : G, ∃ y ∈ T j, y⁻¹ * g ∈ D) →
      Tendsto (fun j => ((T j).comap D.subtype).index) atTop atTop →
      ∃ j n, ∀ x, L x ≤ T j → x ∈ Z n) :
    ∃ n, (∀ x ∉ Z n, IsOpen (L x : Set G) ∧ (L x).index ≤ n) ∧
      (L '' (Z n)ᶜ).Finite := by
  obtain ⟨S,hS⟩ := dense_generators hr ρ he
  exact rational_images π hf hker (matrix_isolation hr ρ he π hker hf hsep hp)
    D hd L hc hs Z hz S hS geometric

end Q473Plus.Cad
