import Q484.Crystal.TracePeriodSecant
import Q484.Crystal.TracePeriodPrimitive

namespace Q484.Crystal
open IsLocalRing
open scoped PeriodPair
set_option maxHeartbeats 2400000

theorem trace_slope_period_lattice {R K : Type*} [DecidableEq ℂ] [CommRing R] [IsLocalRing R]
    [NormedField K] [CharZero K] 
    [DecidableEq (ResidueField (PowerSeries R))]
    (i : R →+* K) (hi : ∀ r, ‖i r‖ ≤ 1) (j : PowerSeries K →+* ℂ)
    (W : WeierstrassCurve.Affine (ResidueField (PowerSeries R))) [W.IsElliptic]
    (N : ℕ) (positive : 0 < N) (unit : IsUnit (N : PowerSeries R))
    (card : Nat.card {P : W.Point // N • P = 0} = N^2)
    (x y : W.Point → PowerSeries R)
    (red : ∀ P, N • P = 0 → P ≠ 0 → residue _ (x P) = affineCoords W P false)
    (E : WeierstrassCurve.Affine ℂ) (a₁ a₃ b₂ : PowerSeries R)
    (e₁ : E.a₁ = j (a₁.map i)) (e₃ : E.a₃ = j (a₃.map i)) (e₂ : E.b₂ = j (b₂.map i))
    (L : PeriodPair)
    (π : ℂ →+ E.Point) (ker : ∀ z, π z = 0 ↔ z ∈ L.lattice)
    (coord : ∀ z ∉ L.lattice, ℘[L] z = affineCoords E (π z) false + E.b₂/12 ∧
      ℘'[L] z = 2*affineCoords E (π z) true + E.a₁*affineCoords E (π z) false + E.a₃)
    (surj : Function.Surjective π) (r : W.Point → E.Point)
    (rn : ∀ P, N • P = 0 → P ≠ 0 → r P ≠ 0)
    (ra : ∀ P Q, N • P = 0 → N • Q = 0 → r (P+Q) = r P + r Q)
    (rx : ∀ P, N • P = 0 → P ≠ 0 → affineCoords E (r P) false = j ((x P).map i))
    (ry : ∀ P, N • P = 0 → P ≠ 0 → affineCoords E (r P) true = j ((y P).map i)) :
    ∃ z : W.Point → ℂ, (∀ P, π (z P) = r P) ∧
    ∃ (η : L.lattice.toAddSubgroup →+ ℂ) (t : W.Point → ℂ),
      (∀ u ∉ L.lattice, ∀ w : L.lattice.toAddSubgroup, tracePeriodZeta L (u+w.val) = tracePeriodZeta L u + η w) ∧
      (∀ P, N • P = 0 → ∃ w : L.lattice.toAddSubgroup,
        w.val = N • z P ∧ (N : ℂ) * t P = η w) ∧
      ∀ T, N • T = 0 → T ≠ 0 →
        ∃ U v V : PowerSeries K, j U = ℘'[L] (z T) ∧ j v = t T - tracePeriodZeta L (z T) ∧ j V = ℘[L] (z T) ∧
          ∀ n : ℕ, ‖U.coeff n‖ ≤ 1 ∧ ‖v.coeff n‖ ≤ ‖(2 : K)⁻¹‖ ∧
            ‖V.coeff n‖ ≤ ‖(12 : K)⁻¹‖ := by
  have he : tracePeriodOdd (tracePeriodZeta L) = tracePeriodZeta L := by
    funext u
    rw [tracePeriodOdd,trace_period_zeta_neg]
    ring
  simpa only [he] using trace_slope_period_uniformization i hi j W N positive unit card
    x y red E a₁ a₃ b₂ e₁ e₃ e₂ L (tracePeriodZeta L) π ker coord surj r rn ra rx ry
    (trace_period_zeta_deriv L)

end Q484.Crystal
