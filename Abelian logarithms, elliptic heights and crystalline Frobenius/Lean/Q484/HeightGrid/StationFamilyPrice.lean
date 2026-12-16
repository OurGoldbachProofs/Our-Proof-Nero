import Q484.HeightGrid.StationPrice
import Q484.Spectral.StationBudget

namespace Q484.HeightGrid
open Q484.Upper Q484.Criterion Q484.Tensor Q484.Spectral Real
open scoped Classical

set_option maxHeartbeats 4000000 in
theorem station_family_price {s d t A r ρ : ℕ} {U : ℝ} {Γ : Type*}
    (F : StationFamily s U Γ) {I H : Type} [Fintype I] [Fintype H]
    [DecidableEq I] [DecidableEq H] (ω : planeImage F.chain d t) (c h : ℝ) (hr : 0 < r)
    (lower : ∀ p q r v, cartesianLength q r ≤ F.Δ {p,q,r,v})
    (tree : ∀ p q r v, F.Δ {p,q,r,v} ≤
      cartesianLength p q + cartesianLength q r + cartesianLength r v)
    (extn : F.localExtension) (wires : F.wireValues) (hc : c ≤ U)
    (hcard : (Fintype.card (Fin r × I) : ℝ) ≤ exp (c * log 2))
    (haux : (Fintype.card (Fin (packingBound A r s) × H) : ℝ) ≤ exp (h * log 2))
    (hrank : (ρ : ℝ) ≤ (Fintype.card (Fin r × I) : ℝ) *
      Fintype.card (Fin (packingBound A r s) × H) * (U ^ 500)⁻¹)
    (M : (Fin s → Fin 2) → ℕ →
      Matrix (Fin (packingBound A r s) × H) (Fin (packingBound A r s) × H) ℂ)
    (D : (Fin s → Fin 2) → ℕ →
      Matrix (gaugeRepeatState I H A r s) (gaugeRepeatState I H A r s) ℂ)
    (R : Matrix (gaugeRepeatState I H A r s) (EndIndex s d) ℂ)
    (L : Matrix (EndIndex s d) (gaugeRepeatState I H A r s) ℂ)
    (bit : ∀ (i : Fin s) (w w' : Fin s → Fin 2), w i = w' i →
      M w i.val = M w' i.val ∧ D w i.val = D w' i.val)
    (rank : ∀ w (i : Fin s), (D w i.val).rank ≤ ρ) :
    (imageSystem F.chain d t ω).value (siteBasis s d t) (chainOutput (fun w j =>
      Matrix.kronecker (1 : Matrix (Fin r × I) (Fin r × I) ℂ) (M w j) + D w j) R L) ≤
      exp ((t * ∑ i : Fin (s+1), edgeExpense s (stationAbscissa s U) U c h i.val) *
        log 2 / F.scale) :=
  station_price (F.physicalBudget (A := A) (ρ := ρ) (I := I) (H := H) ω c h hr
    lower tree extn wires hc hcard haux hrank) F.bounds.1 M D R L bit rank

end Q484.HeightGrid
