import Q473Plus.Cad.PadicFixed
open MeasureTheory Set Filter Topology NormedSpace

namespace Q473Plus.Cad

variable {p : ℕ} [Fact p.Prime] [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]]
  [SecondCountableTopology ℚ_[p]] {G A : Type*} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [MeasurableMul₂ G] [NormedRing A] [NormedAlgebra ℚ_[p] A]
  [CompleteSpace A] [FiniteDimensional ℚ_[p] A]

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] [LieAlgebra.IsSemisimple ℚ L]
  [Algebra ℚ A] [IsScalarTower ℚ ℚ_[p] A]

theorem normalized_fixed_power (hr : 0 < (expSeries ℚ_[p] A).radius)
    [ZeroDimensionalSpace G] (ρ : G →* Aˣ)
    (he : IsEmbedding (fun g => (ρ g : A))) (γ : G) (H : Subgroup G) (hc : IsClosed (H : Set G))
    (hst : ∀ g : G, ∀ Y ∈ tangentCore ℚ_[p] ρ H, adjointMatrix ρ g Y ∈ tangentCore ℚ_[p] ρ H)
    (f : L →ₗ[ℚ] A) (hbr : ∀ x y, f ⁅x,y⁆ = f x * f y - f y * f x)
    (htop : ∀ x, groupTangent ℚ_[p] ρ ⊤ (f x))
    (D : LieIdeal ℚ L) (hd : ∀ x, x ∈ D ↔ f x ∈ tangentCore ℚ_[p] ρ H)
    (action : L → L) (hact : ∀ x, f (action x) = adjointMatrix ρ γ (f x))
    (P : Equiv.Perm (retainedSum D)) (hT : ∀ x, (P x).val = action x.val)
    (a : ℕ) (hne : P ^ a ≠ 1)
    (T : ℕ → Subgroup G) [∀ j, Fintype (G ⧸ T j)]
    (hclosed : ∀ j, IsClosed (T j : Set G)) (ht : Antitone T)
    (heq : (⋂ j, (T j : Set G)) = (H : Set G))
 :
    Tendsto (fun j => ((Q473Plus.Volume.fixedSheets
      (MulAction.toPermHom G (G ⧸ T j) γ) a).card : ℝ) / Fintype.card (G ⧸ T j))
      atTop (𝓝 0) := by
  haveI : T2Space G := he.t2Space
  let U : TopologicalSpace.PositiveCompacts G :=
    ⟨⟨Set.univ,isCompact_univ⟩,by change (interior (Set.univ : Set G)).Nonempty; simp⟩
  let μ := Measure.haarMeasure U
  letI : IsProbabilityMeasure μ := ⟨Measure.haarMeasure_self (K₀ := U)⟩
  exact padic_fixed_power hr ρ he γ H hc hst f hbr htop D hd action hact P hT a hne
    μ (measure_preimage_mul μ) T hclosed ht heq (Measure.addHaar : Measure ℚ_[p])
end Q473Plus.Cad
