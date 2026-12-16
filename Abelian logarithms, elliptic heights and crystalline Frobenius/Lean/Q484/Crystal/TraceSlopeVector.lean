import Q484.Crystal.TraceSlopePeriod
import Q484.Crystal.TraceSlopePowerSeries

namespace Q484.Crystal
open IsLocalRing
set_option maxHeartbeats 2400000

theorem trace_slope_vector {R K L : Type*} [Field L] [CharZero L] [CommRing R] [IsLocalRing R]
    [NormedField K] [CharZero K] 
    [DecidableEq (ResidueField (PowerSeries R))]
    (i : R →+* K) (hi : ∀ r, ‖i r‖ ≤ 1) (j : PowerSeries K →+* L)
    (W : WeierstrassCurve.Affine (ResidueField (PowerSeries R))) [W.IsElliptic]
    (N : ℕ) (positive : 0 < N) (unit : IsUnit (N : PowerSeries R))
    (card : Nat.card {P : W.Point // N • P = 0} = N^2)
    (x y : W.Point → PowerSeries R)
    (red : ∀ P, N • P = 0 → P ≠ 0 → residue _ (x P) = affineCoords W P false)
    (E : WeierstrassCurve.Affine L) (a₁ a₃ b₂ : PowerSeries R)
    (e₁ : E.a₁ = j (a₁.map i)) (e₃ : E.a₃ = j (a₃.map i)) (e₂ : E.b₂ = j (b₂.map i))
    (U₀ V₀ ζ : L → L) (z t : W.Point → L)
    (hx : ∀ P, N • P = 0 → P ≠ 0 → U₀ (z P) = j ((x P).map i) + E.b₂/12)
    (hy : ∀ P, N • P = 0 → P ≠ 0 →
      V₀ (z P) = 2*j ((y P).map i) + E.a₁*j ((x P).map i) + E.a₃)
    (Λ : AddSubgroup L) (η : Λ →+ L)
    (period : ∀ P Q, N • P = 0 → N • Q = 0 →
      ∃ w : Λ, z P + z Q = z (P+Q) + w.val ∧ t P + t Q = t (P+Q) + η w)
    (quasi : ∀ P, N • P = 0 → P ≠ 0 → ∀ w : Λ, ζ (z P + w.val) = ζ (z P) + η w)
    (even : ∀ P, N • P = 0 → P ≠ 0 → U₀ (z (-P)) = U₀ (z P))
    (zeta : ∀ P Q, N • P = 0 → N • Q = 0 → P ≠ 0 → Q ≠ 0 →
      U₀ (z P) ≠ U₀ (z Q) →
      ζ (z P + z Q) - ζ (z P) - ζ (z Q) = (V₀ (z P)-V₀ (z Q))/(2*(U₀ (z P)-U₀ (z Q))))
    (T : W.Point) (hT : N • T = 0) (nz : T ≠ 0)
    : ∃ U v V : PowerSeries K, j U = V₀ (z T) ∧ j v = t T - ζ (z T) ∧ j V = U₀ (z T) ∧
      ∀ n : ℕ, ‖U.coeff n‖ ≤ 1 ∧ ‖v.coeff n‖ ≤ ‖(2 : K)⁻¹‖ ∧
        ‖V.coeff n‖ ≤ ‖(12 : K)⁻¹‖ := by
  let d := fun P => t P - ζ (z P) - E.a₁/2
  refine trace_slope_period i hi j W N positive unit card x y d red (RingHom.id L) E
    U₀ V₀ ζ z t hx hy (fun _ _ _ => rfl) Λ η period quasi even zeta T hT nz a₁ a₃ b₂
    _ _ _ ?_ ?_ ?_
  · rw [hy T hT nz,e₁,e₃]
  · unfold d
    rw [e₁]
    ring
  · rw [hx T hT nz,e₂]
    ring

end Q484.Crystal
