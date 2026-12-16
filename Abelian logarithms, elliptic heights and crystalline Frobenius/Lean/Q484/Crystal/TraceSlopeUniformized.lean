import Q484.Crystal.TraceSlopeHorizontal
import Q484.Crystal.TraceSlopePowerSeries

namespace Q484.Crystal
open IsLocalRing
set_option maxHeartbeats 2400000

theorem trace_slope_uniformized {R K F L : Type*} [Field L] [CharZero L] [CommRing R] [IsLocalRing R]
    [NormedField K] [CharZero K] [Field F] [CharZero F]
    [DecidableEq (ResidueField (PowerSeries R))]
    (i : R →+* K) (hi : ∀ r, ‖i r‖ ≤ 1) (j : PowerSeries K →+* F)
    (W : WeierstrassCurve.Affine (ResidueField (PowerSeries R))) [W.IsElliptic]
    (N : ℕ) (positive : 0 < N) (unit : IsUnit (N : PowerSeries R))
    (card : Nat.card {P : W.Point // N • P = 0} = N^2)
    (x y : W.Point → PowerSeries R) (d : W.Point → F)
    (red : ∀ P, N • P = 0 → P ≠ 0 → residue _ (x P) = affineCoords W P false)
    (emb : F →+* L) (E : WeierstrassCurve.Affine F)
    (U₀ V₀ ζ : L → L) (z t : W.Point → L)
    (hx : ∀ P, N • P = 0 → P ≠ 0 → U₀ (z P) = emb (j ((x P).map i)) + (E.map emb).b₂/12)
    (hy : ∀ P, N • P = 0 → P ≠ 0 →
      V₀ (z P) = 2*emb (j ((y P).map i)) + (E.map emb).a₁*emb (j ((x P).map i)) + (E.map emb).a₃)
    (hd : ∀ P, N • P = 0 → P ≠ 0 → emb (d P) = t P - ζ (z P) - (E.map emb).a₁/2)
    (lattice : ∀ P Q, N • P = 0 → N • Q = 0 → P ≠ 0 → Q ≠ 0 →
      U₀ (z P) ≠ U₀ (z Q) →
      emb (d (P+Q)) = t P + t Q - ζ (z P + z Q) - (E.map emb).a₁/2)
    (zeta : ∀ P Q, N • P = 0 → N • Q = 0 → P ≠ 0 → Q ≠ 0 →
      U₀ (z P) ≠ U₀ (z Q) →
      ζ (z P + z Q) - ζ (z P) - ζ (z Q) = (V₀ (z P)-V₀ (z Q))/(2*(U₀ (z P)-U₀ (z Q))))
    (T : W.Point) (hT : N • T = 0) (nz : T ≠ 0)
    (a₁ a₃ b₂ : PowerSeries R) (Y b X : F)
    (hY : Y = 2*j ((y T).map i) + j (a₁.map i)*j ((x T).map i) + j (a₃.map i))
    (hb : 2*b = 2*d T + j (a₁.map i))
    (hX : 12*X = 12*j ((x T).map i) + j (b₂.map i)) :
    ∃ U v V : PowerSeries K, j U = Y ∧ j v = b ∧ j V = X ∧
      ∀ n : ℕ, ‖U.coeff n‖ ≤ 1 ∧ ‖v.coeff n‖ ≤ ‖(2 : K)⁻¹‖ ∧
        ‖V.coeff n‖ ≤ ‖(12 : K)⁻¹‖ := by
  have addition := trace_slope_horizontal (j.comp (PowerSeries.map i)) emb E N x y d
    U₀ V₀ ζ z t hx hy hd lattice zeta
  exact trace_slope_power_series i hi j W N positive unit card x y d red addition
    T hT nz a₁ a₃ b₂ Y b X hY hb hX

end Q484.Crystal
