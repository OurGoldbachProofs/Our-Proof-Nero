import Q484.Spectral.StationPhysical
import Q484.Spectral.StationStep
import Q484.Spectral.StationLast

namespace Q484.Spectral.StationFamily
open Q484.Upper Q484.Criterion Real
open scoped Classical
noncomputable section
variable {s d t A r ρ : ℕ} {U : ℝ} {Γ : Type*} (F : StationFamily s U Γ)
  {I H : Type} [Fintype I] [Fintype H] [DecidableEq I] [DecidableEq H]

set_option maxHeartbeats 1800000 in
def physicalBudget (ω : planeImage F.chain d t) (c h : ℝ) (hr : 0 < r)
    (lower : ∀ p q r v, cartesianLength q r ≤ F.Δ {p,q,r,v})
    (tree : ∀ p q r v, F.Δ {p,q,r,v} ≤
      cartesianLength p q + cartesianLength q r + cartesianLength r v)
    (extn : F.localExtension) (wires : F.wireValues) (hc : c ≤ U)
    (hcard : (Fintype.card (Fin r × I) : ℝ) ≤ exp (c * log 2))
    (haux : (Fintype.card (Fin (packingBound A r s) × H) : ℝ) ≤ exp (h * log 2))
    (hrank : (ρ : ℝ) ≤ (Fintype.card (Fin r × I) : ℝ) *
      Fintype.card (Fin (packingBound A r s) × H) * (U ^ 500)⁻¹) :
    Q484.Tensor.PhysicalSystem s d t A ρ I H (imageSystem F.chain d t ω) F.scale
      (edgeExpense s (stationAbscissa s U) U c h) := by
  refine F.physical (A := A) (I := I) (H := H) (ρ := ρ) ω c h hr ?_ ?_
  · intro γ j M D E hD hE
    exact F.step lower tree extn wires c h hc hcard haux γ j M D E
      ((Nat.cast_le.mpr hD).trans hrank) ((Nat.cast_le.mpr hE).trans hrank)
  · intro γ M R L
    exact F.last γ (wires γ).1 c h hcard haux M R L

end
end Q484.Spectral.StationFamily
