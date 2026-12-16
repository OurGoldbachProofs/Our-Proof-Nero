import Q484.Spectral.PlacedInstance
import Q484.Spectral.WireLaw
import Q484.Spectral.PlacedLast
import Q484.Spectral.PlacedMono
import Q484.Spectral.LastGeometry
import Q484.Spectral.StationFamily

namespace Q484.Spectral
open Real
open scoped Classical
noncomputable section
namespace StationFamily
variable {s d : ℕ} {U : ℝ} {Γ : Type*} (F : StationFamily s U Γ)
  {C H : Type} [Fintype C] [Fintype H]

set_option maxHeartbeats 1800000 in
theorem last (γ : Γ) (law : wireLaw (F.projected γ) (extendedPosition s U) F.scale)
    (c h : ℝ) (hc : (Fintype.card C : ℝ) ≤ exp (c * log 2))
    (hh : (Fintype.card H : ℝ) ≤ exp (h * log 2))
    (M : (Fin s → Fin 2) → ℕ → Matrix (C × H) (C × H) ℂ)
    (R : Matrix (C × H) (EndIndex s d) ℂ) (L : Matrix (EndIndex s d) (C × H) ℂ) :
    (F.projected γ).value (transferInput s d C H) (chainFactor M R L (.inr true)) ≤
      exp (edgeExpense s (stationAbscissa s U) U c h s * log 2 / F.scale) := by
  let G := F.projected γ
  obtain ⟨hl,hr,_,hn⟩ := lastGeometry F.hs F.hu F.hsU
  refine lastFactorCost F.hs M R L (G.value (transferInput s d C H))
    (G.placed (lastPlace F.hs) (lastDim C H (EndIndex s d)))
    (G.placed (lastPlace F.hs) (lastDim C H (C × H)))
    (fun A => G.placed (lastLegPlace F.hs false) (fun _ => C) (fun y => A (y false) (y true)))
    (fun B => G.placed (lastLegPlace F.hs true) (fun _ => H) (fun y => B (y false) (y true)))
    (G.placeExplicit _ _ _) (G.placedMono _) (placedLastProduct G F.hs)
    (stationAbscissa s U) U c h F.scale F.bounds.1 hn ?_ ?_
  · rw [← hl]
    exact law.bound F.bounds.1 (lastLegPlace F.hs false) C c hc
  · rw [← hr]
    exact law.bound F.bounds.1 (lastLegPlace F.hs true) H h hh

end StationFamily
end
end Q484.Spectral


