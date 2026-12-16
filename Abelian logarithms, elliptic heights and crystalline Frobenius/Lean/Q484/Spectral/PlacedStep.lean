import Q484.Spectral.PlacedInstance
import Q484.Spectral.EdgeStep
import Q484.Spectral.PlacedOrdinary
import Q484.Spectral.PlacedMain
import Q484.Spectral.PlacedMainWire
import Q484.Spectral.PlacedThree
import Q484.Spectral.WireLaw

namespace Q484.Spectral
open Real
open scoped Classical

set_option maxHeartbeats 2600000 in
theorem placedStep {S C H : Type} [Fintype S] [Fintype C] [Fintype H]
    (G : OrdinarySystem S) (p : Bool × Bool → S) (hp : Function.Surjective p)
    (z : S → ℝ × ℝ) (a U ℓ u c h : ℝ) (law : wireLaw G z a)
    (hu : 4 ≤ U) (hl : (U ^ 4)⁻¹ ≤ ℓ) (hproj : u ≤ ℓ)
    (hd : ℓ - u ≤ 2 * (U ^ 20)⁻¹) (hc : c ≤ U)
    (ha : 0 < a) (hscale : a ≤ 2 * ℓ)
    (horiz : cartesianLength (z (p (false,false))) (z (p (true,true))) = u)
    (incl : cartesianLength (z (p (false,true))) (z (p (true,false))) = ℓ)
    (left : cartesianLength (z (p (false,false))) (z (p (false,true))) ≤ (U^20)⁻¹)
    (right : cartesianLength (z (p (true,false))) (z (p (true,true))) ≤ (U^20)⁻¹)
    (hcard : (Fintype.card C : ℝ) ≤ exp (c * log 2))
    (haux : (Fintype.card H : ℝ) ≤ exp (h * log 2))
    (L : Bool → Matrix H H ℂ) (A B : Matrix (C × H) (C × H) ℂ)
    (hA : (A.rank : ℝ) ≤ (Fintype.card C : ℝ) * Fintype.card H * (U^500)⁻¹)
    (hB : (B.rank : ℝ) ≤ (Fintype.card C : ℝ) * Fintype.card H * (U^500)⁻¹) :
    G.placed p (correctionTarget C H) (actualStep L A B) ≤
      exp ((u*c+ℓ*h+ℓ*(U^100)⁻¹)*log 2/a) := by
  refine stepCostOfEdges L A B (G.placed p (correctionTarget C H))
    (G.placed p (fun i => Bool × correctionTarget C H i))
    (G.placed p (mainSource C H)) (fun r => G.placed p (correctionSource C (Fin r)))
    (G.placedMono p) (G.placedBlock p hp _ Bool) (G.placedMono p) (fun _ => G.placedMono p)
    a U ℓ u c h hu hl hproj hd hc ha hscale
    (G.placed p (mainSource C Unit)) (G.placed p (mainSource Unit H))
    (placedMainProduct G p) ?_ ?_ (G.placedNonneg _ _ _)
    (G.placedMatrix (p (false,false)) (p (false,true)))
    (G.placedMatrix (p (true,false)) (p (true,true)))
    (fun _ => G.placedMatrix (p (false,true)) (p (true,false)))
    (fun _ => G.placedThree p) hcard haux hA hB ?_ ?_ ?_
  · rw [placedMainHorizontal, ← horiz]
    exact (law.bound ha (fun b => p (b,b)) C c hcard).2
  · rw [placedMainInclined, ← incl]
    exact (law.bound ha (fun b => p (b,!b)) H h haux).2
  · exact fun d hD => law.lengthBound ha
      (fun b : Bool => if b then p (false,true) else p (false,false)) C _ left d hD
  · exact fun d hD => law.lengthBound ha
      (fun b : Bool => if b then p (true,true) else p (true,false)) C _ right d hD
  · intro r d hD
    apply law.lengthBound ha
      (fun b : Bool => if b then p (true,false) else p (false,true)) (Fin r) _ incl.le d
    simpa only [Fintype.card_fin] using hD

end Q484.Spectral

