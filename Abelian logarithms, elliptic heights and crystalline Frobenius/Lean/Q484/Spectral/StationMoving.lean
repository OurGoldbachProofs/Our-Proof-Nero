import Q484.Spectral.StationPhysical
import Q484.Spectral.StationNode
import Q484.Spectral.SystemIncidence
import Q484.MovingCompare.SystemPlane

namespace Q484.Spectral.StationFamily
open Q484.Upper Q484.MovingCompare Q484.Criterion Real Matrix
open scoped Classical
noncomputable section
variable {s d t A r ρ : ℕ} {U : ℝ} {Γ : Type*} (F : StationFamily s U Γ)
  {I H : Type} [Fintype I] [Fintype H] [DecidableEq I] [DecidableEq H]

set_option maxHeartbeats 2600000 in
def moving [Nonempty Γ] (J : Type) [Fintype J] (L : ℕ) (C B : ℝ)
    (hd : 0 < d) (hdU : log d / log 2 ≤ U) (ht : (t : ℝ) ≤ 2 * U ^ 100)
    (diag : F.diagonals d t) (atg : F.comparison d t)
    (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hdim : C + B ≤ (s : ℝ) + log d / log 2 + (U^100)⁻¹)
    (hgap : 1 ≤ (s : ℝ) - 2 * B) (hr : 0 < r)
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
    PlaneSystem J I H s d t L A ρ U := by
  refine planeOfNodes (F.node J L C B hd hdU ht diag atg) F.hs
    (le_trans (by norm_num) F.hu) F.hsU hC hB hdim hgap ?_
  exact fun ω => assigned (F.physical (A := A) (ρ := ρ) (I := I) (H := H)
    (d := d) (t := t) ω C B hr step last)

end
end Q484.Spectral.StationFamily
