import Q473Plus.Cad.BoundaryPower
import Q473Plus.Cad.PadicInterior

open MeasureTheory Set Filter Topology NormedSpace

namespace Q473Plus.Cad

variable {p : ℕ} [Fact p.Prime] [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]]
  [SecondCountableTopology ℚ_[p]] {G A : Type*} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [MeasurableMul₂ G] [NormedRing A] [NormedAlgebra ℚ_[p] A]
  [CompleteSpace A] [FiniteDimensional ℚ_[p] A]

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] [LieAlgebra.IsSemisimple ℚ L]
  [Algebra ℚ A] [IsScalarTower ℚ ℚ_[p] A]

theorem padic_fixed_power (hr : 0 < (expSeries ℚ_[p] A).radius)
    [ZeroDimensionalSpace G] (ρ : G →* Aˣ)
    (he : IsEmbedding (fun g => (ρ g : A))) (γ : G) (H : Subgroup G) (hc : IsClosed (H : Set G))
    (hst : ∀ g : G, ∀ Y ∈ tangentCore ℚ_[p] ρ H, adjointMatrix ρ g Y ∈ tangentCore ℚ_[p] ρ H)
    (f : L →ₗ[ℚ] A) (hbr : ∀ x y, f ⁅x,y⁆ = f x * f y - f y * f x)
    (htop : ∀ x, groupTangent ℚ_[p] ρ ⊤ (f x))
    (D : LieIdeal ℚ L) (hd : ∀ x, x ∈ D ↔ f x ∈ tangentCore ℚ_[p] ρ H)
    (action : L → L) (hact : ∀ x, f (action x) = adjointMatrix ρ γ (f x))
    (P : Equiv.Perm (retainedSum D)) (hT : ∀ x, (P x).val = action x.val)
    (a : ℕ) (hne : P ^ a ≠ 1)
    (μ : Measure G) [IsProbabilityMeasure μ] [Measure.IsMulLeftInvariant μ]
    (hi : ∀ a : G, ∀ S : Set G, μ ((fun x => a * x) ⁻¹' S) = μ S)
    (T : ℕ → Subgroup G) [∀ j, Fintype (G ⧸ T j)]
    (hclosed : ∀ j, IsClosed (T j : Set G)) (ht : Antitone T)
    (heq : (⋂ j, (T j : Set G)) = (H : Set G))
    (ν : Measure ℚ_[p]) [NullSingletonClass ν] [SigmaFinite ν]
    [∀ n : ℕ, Measure.IsAddLeftInvariant (Measure.pi (fun _ : Fin n => ν))]
    [∀ n : ℕ, Measure.IsOpenPosMeasure (Measure.pi (fun _ : Fin n => ν))] :
    Tendsto (fun j => ((Q473Plus.Volume.fixedSheets
      (MulAction.toPermHom G (G ⧸ T j) γ) a).card : ℝ) / Fintype.card (G ⧸ T j))
      atTop (𝓝 0) := by
  have hb : ∀ V ∈ 𝓝 (1 : G), ∃ U : Subgroup G, IsOpen (U : Set G) ∧ (U : Set G) ⊆ V := by
    intro V hv
    obtain ⟨W, hsub, ho, hw⟩ := mem_nhds_iff.mp hv
    obtain ⟨U, hu⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one ho hw
    exact ⟨U.toOpenSubgroup.toSubgroup, U.toOpenSubgroup.isOpen, hu.trans hsub⟩
  have hempty := loop_power_obstruction ρ (fun K _ => closed_curve_space ℚ_[p] ρ K) hb
    γ H hc hst f hbr htop D hd action hact P hT a hne
  have hzero : μ (conjugacyEvent (γ ^ a) H) = 0 := by
    by_contra hpos
    exact hempty (padic_interior hr ρ he H hc.isCompact (γ ^ a) μ ν hpos)
  have hlim := volume_sheet_limit μ hi T hclosed ht γ a
  rw [heq, hzero, ENNReal.toReal_zero] at hlim
  exact hlim

end Q473Plus.Cad
