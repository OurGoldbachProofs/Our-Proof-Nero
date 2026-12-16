import Q484.Crystal.TraceSlopeSection
import Q484.Crystal.TraceSlopeBound

namespace Q484.Crystal
open IsLocalRing
set_option maxHeartbeats 2400000

theorem trace_slope_power_series {R K F : Type*} [CommRing R] [IsLocalRing R]
    [NormedField K] [CharZero K] [Field F] [CharZero F]
    [DecidableEq (ResidueField (PowerSeries R))]
    (i : R →+* K) (hi : ∀ r, ‖i r‖ ≤ 1) (j : PowerSeries K →+* F)
    (W : WeierstrassCurve.Affine (ResidueField (PowerSeries R))) [W.IsElliptic]
    (N : ℕ) (positive : 0 < N) (unit : IsUnit (N : PowerSeries R))
    (card : Nat.card {P : W.Point // N • P = 0} = N^2)
    (x y : W.Point → PowerSeries R) (d : W.Point → F)
    (red : ∀ P, N • P = 0 → P ≠ 0 → residue _ (x P) = affineCoords W P false)
    (addition : ∀ P Q, N • P = 0 → N • Q = 0 → P ≠ 0 → Q ≠ 0 →
      residue _ (x P) ≠ residue _ (x Q) →
      d (P+Q) = d P + d Q -
        (j ((y P).map i) - j ((y Q).map i))/(j ((x P).map i) - j ((x Q).map i)))
    (T : W.Point) (hT : N • T = 0) (nz : T ≠ 0)
    (a₁ a₃ b₂ : PowerSeries R) (Y b X : F)
    (hY : Y = 2*j ((y T).map i) + j (a₁.map i)*j ((x T).map i) + j (a₃.map i))
    (hb : 2*b = 2*d T + j (a₁.map i))
    (hX : 12*X = 12*j ((x T).map i) + j (b₂.map i)) :
    ∃ U v V : PowerSeries K, j U = Y ∧ j v = b ∧ j V = X ∧
      ∀ n : ℕ, ‖U.coeff n‖ ≤ 1 ∧ ‖v.coeff n‖ ≤ ‖(2 : K)⁻¹‖ ∧
        ‖V.coeff n‖ ≤ ‖(12 : K)⁻¹‖ := by
  obtain ⟨D,hD⟩ := trace_slope_section (j.comp (PowerSeries.map i)) W N positive unit
    card x y d red addition T hT nz
  exact trace_slope_bound_field i hi j (x T) (y T) D a₁ a₃ b₂ Y b X hY
    (by rw [hD]; exact hb) hX

end Q484.Crystal
