import Q473Plus.Cad.LoopPower
import Q473Plus.Cad.Vanish
import Q473Plus.Cad.TangentSpace

open MeasureTheory Set Filter Topology

namespace Q473Plus.Cad

variable {k A G L : Type*} [NontriviallyNormedField k] [Algebra ℚ k]
  [NormedRing A] [NormedAlgebra k A] [Algebra ℚ A] [IsScalarTower ℚ k A]
  [CompleteSpace A] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [LieRing L] [LieAlgebra ℚ L]
  [LieAlgebra.IsSemisimple ℚ L]

variable {ι : Type*} [MeasurableSpace k] [SecondCountableTopology k]

theorem boundary_fixed_power [CompleteSpace k] [FiniteDimensional k A]
    [CompactSpace G] [ZeroDimensionalSpace G] (ρ : G →* Aˣ)
    (γ : G) (H : Subgroup G) (hc : IsClosed (H : Set G))
    (hst : ∀ g : G, ∀ Y ∈ tangentCore k ρ H, adjointMatrix ρ g Y ∈ tangentCore k ρ H)
    (f : L →ₗ[ℚ] A) (hbr : ∀ x y, f ⁅x,y⁆ = f x * f y - f y * f x)
    (htop : ∀ x, groupTangent k ρ ⊤ (f x))
    (D : LieIdeal ℚ L) (hd : ∀ x, x ∈ D ↔ f x ∈ tangentCore k ρ H)
    (action : L → L) (hact : ∀ x, f (action x) = adjointMatrix ρ γ (f x))
    (P : Equiv.Perm (retainedSum D)) (hT : ∀ x, (P x).val = action x.val)
    (a : ℕ) (hne : P ^ a ≠ 1)
    (μ : Measure G) [IsProbabilityMeasure μ]
    (hi : ∀ a : G, ∀ S : Set G, μ ((fun x => a * x) ⁻¹' S) = μ S)
    (T : ℕ → Subgroup G) [∀ j, Fintype (G ⧸ T j)]
    (hclosed : ∀ j, IsClosed (T j : Set G)) (ht : Antitone T)
    (heq : (⋂ j, (T j : Set G)) = (H : Set G))
    (ν : Measure k) [NullSingletonClass ν] [SigmaFinite ν]
    (U : ι → Set G) (ho : ∀ i, IsOpen (U i))
    (hcover : conjugacyEvent (γ ^ a) H ⊆ ⋃ i, U i)
    (n : ι → ℕ) (B : ι → Set k) (chart : ∀ i, (Fin (n i) → k) → G)
    (hs : ∀ i, Set.SurjOn (chart i) (polyBox (B i) (n i)) (U i))
    (hn : ∀ i, ∀ S ⊆ polyBox (B i) (n i),
      Measure.pi (fun _ : Fin (n i) => ν) S = 0 → μ (chart i '' S) = 0)
    {J : ι → Type*} (equations : ∀ i, J i → (Fin (n i) → k) → k)
    (ha : ∀ i j, discSlices (B i) (n i) (equations i j))
    (hm : ∀ i j, MeasurableSet (polyBox (B i) (n i) ∩ {x | equations i j x = 0}))
    (he : ∀ i x, x ∈ polyBox (B i) (n i) →
      (chart i x ∈ conjugacyEvent (γ ^ a) H ↔ ∀ j, equations i j x = 0)) :
    Tendsto (fun j => ((Q473Plus.Volume.fixedSheets
      (MulAction.toPermHom G (G ⧸ T j) γ) a).card : ℝ) / Fintype.card (G ⧸ T j))
      atTop (𝓝 0) := by
  have hb : ∀ V ∈ 𝓝 (1 : G), ∃ U : Subgroup G, IsOpen (U : Set G) ∧ (U : Set G) ⊆ V := by
    intro V hv
    obtain ⟨W, hsub, ho, hw⟩ := mem_nhds_iff.mp hv
    obtain ⟨U, hu⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one ho hw
    exact ⟨U.toOpenSubgroup.toSubgroup, U.toOpenSubgroup.isOpen, hu.trans hsub⟩
  have hz : IsCompact (conjugacyEvent (γ ^ a) H) :=
    (hc.preimage (show Continuous (fun g : G => g⁻¹ * γ ^ a * g) by fun_prop)).isCompact
  have hempty := loop_power_obstruction ρ (fun K _ => closed_curve_space k ρ K) hb
    γ H hc hst f hbr htop D hd action hact P hT a hne
  exact volume_sheet_vanish μ hi T hclosed ht γ a H heq hz hempty ν U ho hcover
    n B chart hs hn equations ha hm he

end Q473Plus.Cad
