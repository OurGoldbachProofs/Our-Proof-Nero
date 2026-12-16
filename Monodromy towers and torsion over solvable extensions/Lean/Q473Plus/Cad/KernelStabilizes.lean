import Q473Plus.Cad.RetainedKernel
import Q473Plus.Cad.Kernel
open NormedSpace
open Set Filter LieAlgebra
namespace Q473Plus.Cad
variable {p : ℕ} [Fact p.Prime] {G A L V : Type} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [NormedRing A] [NormedAlgebra ℚ_[p] A]
  [CompleteSpace A] [FiniteDimensional ℚ_[p] A]
  [LieRing L] [LieAlgebra ℚ L] [IsSemisimple ℚ L]
  [Algebra ℚ A] [IsScalarTower ℚ ℚ_[p] A]
  [LieRing V] [LieAlgebra ℚ_[p] V] [IsSemisimple ℚ_[p] V] [Module.Finite ℚ_[p] V]

theorem kernel_stabilizes (ρ : G →* Aˣ) (he : Topology.IsEmbedding (fun g => (ρ g : A)))
    (hr : 0 < (expSeries ℚ_[p] A).radius)
    (H : Subgroup G) (T : ℕ → Subgroup G) (op : ∀ j, IsOpen (T j : Set G))
    (anti : Antitone T) (eq : (⋂ j, (T j : Set G)) = (H : Set G))
    (u : V →ₗ[ℚ_[p]] A) (br : ∀ x y, u ⁅x,y⁆ = u x * u y - u y * u x)
    (range : LinearMap.range u = curveSpace ℚ_[p] ρ ⊤)
    (f : L →ₗ[ℚ] A) (hbr : ∀ x y, f ⁅x,y⁆ = f x * f y - f y * f x)
    (span : Submodule.span ℚ_[p] (Set.range f) = curveSpace ℚ_[p] ρ ⊤) :
    ∀ᶠ j in atTop, ∀ g ∈ retainedKernel ρ f (rationalCore p ρ H f hbr span),
      g ∈ T j → g ∈ H := by
  let D := rationalCore p ρ H f hbr span
  let N := retainedKernel ρ f D
  have hn := retainedKernel_closed ρ he.continuous f D
  have closed : ∀ i, IsClosed (T i : Set G) := fun i => (T i).isClosed_of_isOpen (op i)
  have hh := isClosed_iInter closed
  rw [eq] at hh
  obtain ⟨b,h⟩ := fixed_stage ρ he.continuous H N hn _
    (matrix_chart hr ρ he N hn.isCompact) (matrix_chart hr ρ he H hh.isCompact)
    f D (rationalCore_mem ρ H f hbr span) span (fun _ h => h) u range br
    (fun j => (T j : Set G)) closed (fun _ _ h => anti h) eq
  filter_upwards [eventually_ge_atTop b] with j hj
  intro g hg hgj
  exact (show g ∈ (N : Set G) ∩ H by rw [← (h j hj).2]; exact ⟨hg,hgj⟩).2
end Q473Plus.Cad
