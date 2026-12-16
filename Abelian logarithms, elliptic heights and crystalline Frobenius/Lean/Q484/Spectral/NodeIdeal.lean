import Q484.Upper.Ideal
import Q484.Spectral.StationSaving

namespace Q484.Spectral
open Q484.Upper Real

variable {s d t : ℕ} {Ω : Type} {φ : Ω → SiteTensor s d t → ℝ}
  {a U C H γ : ℝ} {x : ℕ → ℝ}

private theorem nodeEdgeLog (ha : 0 < a) (v : ℝ) :
    a * (log (exp (v * log 2 / a)) / log 2) = v := by
  have h2 : 0 < log 2 := Real.log_pos (by norm_num)
  rw [Real.log_exp]
  field_simp

def nodeIdealEdges (ha : 0 < a) (ω : Ω)
    (bit : Fin t → Fin s → (Fin 2 → Fin 2 → Fin 2 → ℂ) → ℝ)
    (data : Fin t → (Fin d → Fin d → ℂ) → ℝ)
    (Δ : Set (ℝ × ℝ) → ℝ)
    (pair : ∀ p q, Δ {p,q} = (cartesianLength p q + cartesianLength q p) / 2)
    (triple : ∀ p q r, Δ {p,q,r} =
      (cartesianLength p q + cartesianLength r p + cartesianLength q r) / 2)
    (mult : ∀ B D, φ ω (identityEdgeProduct B D) =
      ∏ k, (∏ i, bit k i (B k i)) * data k (D k))
    (hb : ∀ k i, bit k i sharedBit =
      exp (idealStation (U^20)⁻¹ (x (i.val+1)) * log 2 / a))
    (hd : ∀ k, data k (sharedData d) = exp ((log d / log 2) * log 2 / a))
    (bounded : BddAbove (Set.range fun w =>
      a * (log (φ w (grouped s d t (identityPower s d t))) / log 2))) :
    IdealEdges φ a U x where
  ω := ω
  bit := bit
  data := data
  Δ := Δ
  pair := pair
  triple := triple
  mult := mult
  bounded := bounded
  hbit := by
    intro k i
    rw [hb, nodeEdgeLog ha, (halfPerimeter_values Δ pair triple _ _).2]
    exact ⟨exp_pos _, rfl⟩
  hdata := by
    intro k
    rw [hd, nodeEdgeLog ha, (halfPerimeter_values Δ pair triple 0 0).1, one_mul]
    exact ⟨exp_pos _, rfl⟩

theorem nodeStationSaving (I : IdealEdges φ a U (stationAbscissa s U))
    (ha : 0 < a) (hpos : 0 < s) (hU : 8 ≤ U) (hs : (s : ℝ) ≤ U)
    (hg : γ = (sqrt (1 + 4 * ((U ^ 20)⁻¹)^2) - 1) / 2)
    (hdim : C + H ≤ (s : ℝ) + log d / log 2 + (U ^ 100)⁻¹)
    (hgap : 1 ≤ (s : ℝ) - 2 * H) :
    (t : ℝ) * ((∑ i : Fin (s+1), edgeExpense s (stationAbscissa s U) U C H i.val) + γ / 2) ≤
      planeValue φ a (identityPower s d t) := by
  obtain ⟨hb, hd⟩ := halfPerimeter_edges a ha I.bit I.data (stationAbscissa s U)
    U I.Δ I.pair I.triple I.hbit I.hdata
  exact stationSaving φ I.ω a ha I.bit I.data I.mult U C H γ (log d / log 2)
    hpos hb hd I.bounded hU hs hg hdim hgap

end Q484.Spectral
