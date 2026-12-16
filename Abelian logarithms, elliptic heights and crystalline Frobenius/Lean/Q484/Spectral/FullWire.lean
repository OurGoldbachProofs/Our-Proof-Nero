import Q484.Spectral.StationStep
import Q484.Spectral.WireLaw

namespace Q484.Spectral
open scoped Classical

/-- The binary shared-index formula at every positive-scale embedding.
The two legs in wireLaw may occupy the same site. -/
def WholePlane.allWires {Δ : Set (ℝ × ℝ) → ℝ} (G : WholePlane Δ) : Prop :=
  ∀ (S : Type) [Fintype S] (p : S → ℝ × ℝ) (hp : Function.Injective p)
    (ha : 0 < Δ (Set.range p)),
    wireLaw (G.atSites S p hp ha) p (Δ (Set.range p))

theorem StationFamily.wireValues_of_allWires {s : ℕ} {U : ℝ} {Γ : Type*}
    (F : StationFamily s U Γ) (h : ∀ γ, (F.system γ).allWires) : F.wireValues := by
  intro γ
  constructor
  · have hw : wireLaw (F.projected γ) (extendedPosition s U)
        (F.Δ (Set.range (extendedPosition s U))) :=
      h γ _ _ (extendedPosition_injective F.hs F.hu F.hsU) F.extended_pos
    rw [projectedScale F.hs F.hu F.hsU F.hull] at hw
    exact hw
  · intro j hj
    exact h γ (localSites j) (localPosition j U)
      ((extendedPosition_injective F.hs F.hu F.hsU).comp Subtype.val_injective) hj

end Q484.Spectral
