import Q484.JointCrystal.CurveBoxHProduct
import Q484.HeightGrid.HValue

namespace Q484.JointCrystal
open PowerSeries Q484.Height Q484.HeightGrid
set_option maxHeartbeats 1400000

theorem curveBoxHEval {K V : Type} [NormedField K] [CharZero K] [CompleteSpace K]
    [AddCommGroup V] (x y : V) (s : PowerSeries K) (a H : V → PowerSeries K)
    (b : V → K) (m q : K) (A B : ℝ)
    (hs : s ≠ 0) (hs₀ : constantCoeff s = 0)
    (hl : constantCoeff (a (x+y)) = -1)
    (h₀ : ∀ z, z ≠ 0 → constantCoeff (H z) = 1)
    (hx : x ≠ 0) (hy : y ≠ 0) (hz : x+y ≠ 0)
    (hxy : b (x+y) = b x + b y - m)
    (hd : ∀ z, z ≠ 0 → s * derivative (H z) = (derivative s - s * C (b z) + a z) * H z)
    (hR : s * derivative (-(s * C m + a (x+y))) =
      (derivative s + a x + a y - s * C m - a (x+y)) * (-(s * C m + a (x+y))))
    (hH : ∀ z, z ≠ 0 → ∀ n, ‖(H z).coeff n‖ ≤ A * B^n)
    (hbound : ∀ n, ‖(-(s * C m + a (x+y))).coeff n‖ ≤ A * B^n)
    (hB : 0 ≤ B) (hq : B * ‖q‖ < 1)
    (hn : ∀ z, z ≠ 0 → hValue (H z) q ≠ 0) :
    poincareCocycle (fun z => hValue (H z) q) x y =
      (hValue (-(s * C m + a (x+y))) q)⁻¹ := by
  have prod := curveBoxHProduct hs hs₀ hl (h₀ x hx) (h₀ y hy) (h₀ _ hz) hxy
    (hd x hx) (hd y hy) (hd _ hz) hR
  exact curveBoxCocycle_value (fun z => hValue (H z) q) x y (hn x hx) (hn y hy)
    (hValue_cocycle prod (hH x hx) (hH y hy) hbound (hH _ hz) hB hq)

end Q484.JointCrystal
