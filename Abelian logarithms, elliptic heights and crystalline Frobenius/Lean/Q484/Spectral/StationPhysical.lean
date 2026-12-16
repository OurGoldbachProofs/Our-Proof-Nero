import Q484.Spectral.PlacedInstance
import Q484.Tensor.PhysicalSystem
import Q484.Spectral.StationNode
import Q484.Spectral.SystemIncidence
import Q484.MovingCompare.SystemPlane

namespace Q484.Spectral.StationFamily
open Q484.Upper Q484.MovingCompare Q484.Criterion Real Matrix
open scoped Classical
noncomputable section
variable {s d t A r ρ : ℕ} {U : ℝ} {Γ : Type*} (F : StationFamily s U Γ)
  {I H : Type} [Fintype I] [Fintype H] [DecidableEq I] [DecidableEq H]

set_option maxHeartbeats 1800000 in
def physical (ω : planeImage F.chain d t) (C B : ℝ) (hr : 0 < r)
    (step : ∀ (γ : Γ) (j : Fin s)
      (M : Bool → Matrix (Fin (packingBound A r s) × H) (Fin (packingBound A r s) × H) ℂ)
      (D E : Matrix ((Fin r × I) × (Fin (packingBound A r s) × H))
        ((Fin r × I) × (Fin (packingBound A r s) × H)) ℂ),
      D.rank ≤ ρ → E.rank ≤ ρ →
      (F.projected γ).placed (stepSite j)
        (correctionTarget (Fin r × I) (Fin (packingBound A r s) × H)) (actualStep M D E) ≤
        exp (edgeExpense s (stationAbscissa s U) U C B j.rev.val * log 2 / F.scale))
    (last : ∀ (γ : Γ) (M : (Fin s → Fin 2) → ℕ →
        Matrix (gaugeRepeatState I H A r s) (gaugeRepeatState I H A r s) ℂ)
      (R : Matrix (gaugeRepeatState I H A r s) (EndIndex s d) ℂ)
      (T : Matrix (EndIndex s d) (gaugeRepeatState I H A r s) ℂ),
      (F.projected γ).value (transferInput s d (Fin r × I) (Fin (packingBound A r s) × H))
        (chainFactor M R T (.inr true)) ≤
        exp (edgeExpense s (stationAbscissa s U) U C B s * log 2 / F.scale)) :
    Q484.Tensor.PhysicalSystem s d t A ρ I H (imageSystem F.chain d t ω) F.scale
      (edgeExpense s (stationAbscissa s U) U C B) where
  E := F.lifted ω
  r := r
  hr := hr
  extend := F.extend ω
  τ := fun j => (F.lifted ω).placed (stepSite j) (correctionTarget (Fin r × I) (Fin (packingBound A r s) × H))
  place := fun j => (F.lifted ω).placeExplicit (stepSite j) (correctionTarget (Fin r × I) (Fin (packingBound A r s) × H)) (transferInput s d (Fin r × I) (Fin (packingBound A r s) × H))
  step := step (planeRepresentative F.chain ω)
  last := last (planeRepresentative F.chain ω)

def assigned {G : OrdinarySystem (ChainSites s)} {a : ℝ} {cost : ℕ → ℝ}
    (P : Q484.Tensor.PhysicalSystem s d t A ρ I H G a cost) :
    AssignedSystem (G.value (siteBasis s d t)) a cost I H A ρ :=
  ordinaryAssigned G P.E a cost P.hr P.extend P.τ P.place P.step P.last

end
end Q484.Spectral.StationFamily

