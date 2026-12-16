import Q484.Spectral.LocalPlacement
import Q484.Spectral.StepLength
import Q484.Spectral.PlacedStep
import Q484.Spectral.StationGeometry

namespace Q484.Spectral.StationFamily
open Real
open scoped Classical
noncomputable section
variable {s : ℕ} {U : ℝ} {Γ : Type*} (F : StationFamily s U Γ)

/-- ATG 1.1 with the four legs first grouped at their distinct locations.
The support can have three points at the first step. -/
def localExtension : Prop :=
  ∀ (γ : Γ) (j : Fin s) (h : 0 < F.localScale j)
    (D : Bool × Bool → Type) [∀ i, Fintype (D i)] (T : (∀ i, D i) → ℂ),
    (F.projected γ).placed (stepSite j) D T =
      (F.atStep γ j h).placed (localLeg j) D T ^ (F.localScale j / F.scale)

def wireValues : Prop :=
  ∀ γ, wireLaw (F.projected γ) (extendedPosition s U) F.scale ∧
    ∀ j (h : 0 < F.localScale j), wireLaw (F.atStep γ j h) (localPosition j U) (F.localScale j)

set_option maxHeartbeats 2200000 in
theorem step {C H : Type} [Fintype C] [Fintype H]
    (lower : ∀ p q r v, cartesianLength q r ≤ F.Δ {p,q,r,v})
    (tree : ∀ p q r v, F.Δ {p,q,r,v} ≤
      cartesianLength p q + cartesianLength q r + cartesianLength r v)
    (extn : F.localExtension) (wires : F.wireValues)
    (c h : ℝ) (hc : c ≤ U) (hcard : (Fintype.card C : ℝ) ≤ exp (c * log 2))
    (haux : (Fintype.card H : ℝ) ≤ exp (h * log 2))
    (γ : Γ) (j : Fin s) (L : Bool → Matrix H H ℂ)
    (A B : Matrix (C × H) (C × H) ℂ)
    (hA : (A.rank : ℝ) ≤ (Fintype.card C : ℝ) * Fintype.card H * (U^500)⁻¹)
    (hB : (B.rank : ℝ) ≤ (Fintype.card C : ℝ) * Fintype.card H * (U^500)⁻¹) :
    (F.projected γ).placed (stepSite j) (correctionTarget C H) (actualStep L A B) ≤
      exp (edgeExpense s (stationAbscissa s U) U c h j.rev.val * log 2 / F.scale) := by
  have hu : 8 ≤ U := le_trans (by norm_num) F.hu
  obtain ⟨ha, hs⟩ := F.localBounds j lower tree
  obtain ⟨hl, hp, hd, _⟩ := stationGeometry F.hs hu F.hsU F.Δ lower tree j.rev
  obtain ⟨u, l, left, right⟩ := stepLength j hu F.hsU
  rw [extn γ j ha]
  refine rescaleSpectrum F.bounds.1 ha ((F.atStep γ j ha).placedNonneg _ _ _) ?_
  exact placedStep (F.atStep γ j ha) (localLeg j) (localLeg_surj j) (localPosition j U)
    (F.localScale j) U (stationLength (stationAbscissa s U) (U^20)⁻¹ s j.rev.val)
    (stationProjection (stationAbscissa s U) s j.rev.val) c h ((wires γ).2 j ha)
    (by linarith only [hu]) hl hp hd hc ha hs u l left right hcard haux L A B hA hB

end
end Q484.Spectral.StationFamily
