import Q484.Spectral.StationAbscissa
import Q484.Spectral.PlaneSaving
import Q484.Spectral.IdentityEdges

namespace Q484.Spectral
open Real

theorem stationSaving {s d t : ℕ} {Ω : Type*}
    (φ : Ω → SiteTensor s d t → ℝ) (ω : Ω) (a : ℝ) (ha : 0 < a)
    (bit : Fin t → Fin s → (Fin 2 → Fin 2 → Fin 2 → ℂ) → ℝ)
    (data : Fin t → (Fin d → Fin d → ℂ) → ℝ)
    (mult : ∀ B D, φ ω (identityEdgeProduct B D) =
      ∏ k, (∏ i, bit k i (B k i)) * data k (D k))
    (U C H γ v : ℝ) (hpos : 0 < s)
    (hb : ∀ k (i : Fin s), bit k i sharedBit =
      exp (idealStation (U^20)⁻¹ (stationAbscissa s U (i.val+1)) * log 2 / a))
    (hd : ∀ k, data k (sharedData d) = exp (v * log 2 / a))
    (bounded : BddAbove (Set.range fun w =>
      a * (log (φ w (grouped s d t (identityPower s d t))) / log 2)))
    (hU : 8 ≤ U) (hs : (s : ℝ) ≤ U)
    (hg : γ = (sqrt (1 + 4 * ((U ^ 20)⁻¹)^2) - 1) / 2)
    (hdim : C + H ≤ (s : ℝ) + v + (U ^ 100)⁻¹) (hgap : 1 ≤ (s : ℝ) - 2 * H) :
    (t : ℝ) * ((∑ i : Fin (s+1), edgeExpense s (stationAbscissa s U) U C H i.val) + γ / 2) ≤
      planeValue φ a (identityPower s d t) := by
  obtain ⟨h0, hend, hx, _, hm⟩ := stationAbscissa_bounds hpos hU hs
  exact planeSaving φ ω a ha bit data mult (stationAbscissa s U) U C H γ v hb hd bounded
    hU hs hg h0 hend hx hm hdim hgap

end Q484.Spectral
