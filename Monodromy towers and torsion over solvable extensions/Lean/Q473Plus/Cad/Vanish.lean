import Q473Plus.Cad.ChartInterior
import Q473Plus.Cad.VolumeBridge

open MeasureTheory Filter Set Topology

namespace Q473Plus.Cad

variable {G k ι : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [NontriviallyNormedField k]
  [MeasurableSpace k] [SecondCountableTopology k]

theorem volume_sheet_vanish (μ : Measure G) [IsProbabilityMeasure μ]
    (hi : ∀ a : G, ∀ S : Set G, μ ((fun x => a * x) ⁻¹' S) = μ S)
    (T : ℕ → Subgroup G) [∀ j, Fintype (G ⧸ T j)]
    (hc : ∀ j, IsClosed (T j : Set G)) (ht : Antitone T)
    (γ : G) (a : ℕ) (H : Subgroup G) (heq : (⋂ j, (T j : Set G)) = (H : Set G))
    (hz : IsCompact (conjugacyEvent (γ ^ a) H))
    (hempty : ¬(interior (conjugacyEvent (γ ^ a) H)).Nonempty)
    (ν : Measure k) [NullSingletonClass ν] [SigmaFinite ν]
    (U : ι → Set G) (ho : ∀ i, IsOpen (U i))
    (hcover : conjugacyEvent (γ ^ a) H ⊆ ⋃ i, U i)
    (n : ι → ℕ) (B : ι → Set k) (chart : ∀ i, (Fin (n i) → k) → G)
    (hs : ∀ i, Set.SurjOn (chart i) (polyBox (B i) (n i)) (U i))
    (hn : ∀ i, ∀ S ⊆ polyBox (B i) (n i),
      Measure.pi (fun _ : Fin (n i) => ν) S = 0 → μ (chart i '' S) = 0)
    {J : ι → Type*} (f : ∀ i, J i → (Fin (n i) → k) → k)
    (ha : ∀ i j, discSlices (B i) (n i) (f i j))
    (hm : ∀ i j, MeasurableSet (polyBox (B i) (n i) ∩ {x | f i j x = 0}))
    (he : ∀ i x, x ∈ polyBox (B i) (n i) →
      (chart i x ∈ conjugacyEvent (γ ^ a) H ↔ ∀ j, f i j x = 0)) :
    Tendsto (fun j => ((Q473Plus.Volume.fixedSheets
      (MulAction.toPermHom G (G ⧸ T j) γ) a).card : ℝ) / Fintype.card (G ⧸ T j))
      atTop (𝓝 0) := by
  have hzero : μ (conjugacyEvent (γ ^ a) H) = 0 := by
    by_contra hpos
    exact hempty (analytic_chart_interior ν μ _ hz U ho hcover n B chart hs hn f ha hm he hpos)
  have hlim := volume_sheet_limit μ hi T hc ht γ a
  rw [heq, hzero, ENNReal.toReal_zero] at hlim
  exact hlim

end Q473Plus.Cad
