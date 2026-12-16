import Q484.Crystal.TraceSlopeBallSum
import Q484.Crystal.TraceSlopePeriodPair

namespace Q484.Crystal
open WeierstrassCurve.Affine IsLocalRing
open scoped PeriodPair
set_option maxHeartbeats 2400000

theorem trace_period_change {K : Type*} [Field K] [CharZero K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) (x y u v : K) (hx : x ≠ u) :
    E.addX x u (E.slope x u y v) + E.b₂/12 =
    (((2*y + E.a₁*x + E.a₃) - (2*v + E.a₁*u + E.a₃)) /
      (2*((x+E.b₂/12)-(u+E.b₂/12))))^2 - (x+E.b₂/12) - (u+E.b₂/12) := by
  have h : ((2*y + E.a₁*x + E.a₃) - (2*v + E.a₁*u + E.a₃)) /
      (2*((x+E.b₂/12)-(u+E.b₂/12))) = (y-v)/(x-u) + E.a₁/2 := by
    rw [add_sub_add_right_eq_sub,add_sub_add_right_eq_sub]
    field_simp [sub_ne_zero.mpr hx]
    <;> ring
  rw [h,addX,slope_of_X_ne hx,WeierstrassCurve.b₂]
  ring

theorem trace_period_secant [DecidableEq ℂ] (E : WeierstrassCurve.Affine ℂ)
    (L : PeriodPair) (π : ℂ →+ E.Point) (ker : ∀ z, π z = 0 ↔ z ∈ L.lattice)
    (coord : ∀ z ∉ L.lattice, ℘[L] z = affineCoords E (π z) false + E.b₂/12 ∧
      ℘'[L] z = 2*affineCoords E (π z) true + E.a₁*affineCoords E (π z) false + E.a₃)
    (u : ℂ) (hu : u ∉ L.lattice) (w : ℂ) (hw : w ∉ L.lattice) (h : ℘[L] u ≠ ℘[L] w) :
    ℘[L] (u+w) = ((℘'[L] u-℘'[L] w)/(2*(℘[L] u-℘[L] w)))^2 - ℘[L] u - ℘[L] w := by
  have hs : u+w ∉ L.lattice := by
    intro hm
    apply h
    have e : ℘[L] (-w+(u+w)) = ℘[L] (-w) := L.weierstrassP_add_coe (-w) ⟨_,hm⟩
    rwa [show -w+(u+w) = u by ring,L.weierstrassP_neg] at e
  have neg : π u ≠ -π w := by
    intro e
    apply hs
    apply (ker _).mp
    rw [map_add,e,neg_add_cancel]
  have sum := (trace_slope_ball_sum E (π u) (π w) ((ker u).not.mpr hu)
    ((ker w).not.mpr hw) neg).1
  obtain ⟨xu,yu⟩ := coord u hu
  obtain ⟨xw,yw⟩ := coord w hw
  have hx : affineCoords E (π u) false ≠ affineCoords E (π w) false := by
    intro he
    exact h (by rw [xu,xw,he])
  rw [(coord _ hs).1,map_add,sum,xu,xw,yu,yw]
  exact trace_period_change E _ _ _ _ hx

theorem trace_slope_period_uniformization {R K : Type*} [DecidableEq ℂ] [CommRing R] [IsLocalRing R]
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
    (L : PeriodPair) (ζ : ℂ → ℂ)
    (π : ℂ →+ E.Point) (ker : ∀ z, π z = 0 ↔ z ∈ L.lattice)
    (coord : ∀ z ∉ L.lattice, ℘[L] z = affineCoords E (π z) false + E.b₂/12 ∧
      ℘'[L] z = 2*affineCoords E (π z) true + E.a₁*affineCoords E (π z) false + E.a₃)
    (surj : Function.Surjective π) (r : W.Point → E.Point)
    (rn : ∀ P, N • P = 0 → P ≠ 0 → r P ≠ 0)
    (ra : ∀ P Q, N • P = 0 → N • Q = 0 → r (P+Q) = r P + r Q)
    (rx : ∀ P, N • P = 0 → P ≠ 0 → affineCoords E (r P) false = j ((x P).map i))
    (ry : ∀ P, N • P = 0 → P ≠ 0 → affineCoords E (r P) true = j ((y P).map i))
    (dz : ∀ u ∉ L.lattice, HasDerivAt ζ (-℘[L] u) u) :
    ∃ z : W.Point → ℂ, (∀ P, π (z P) = r P) ∧
    ∃ (η : L.lattice.toAddSubgroup →+ ℂ) (t : W.Point → ℂ),
      (∀ u ∉ L.lattice, ∀ w : L.lattice.toAddSubgroup, tracePeriodOdd ζ (u+w.val) = tracePeriodOdd ζ u + η w) ∧
      (∀ P, N • P = 0 → ∃ w : L.lattice.toAddSubgroup,
        w.val = N • z P ∧ (N : ℂ) * t P = η w) ∧
      ∀ T, N • T = 0 → T ≠ 0 →
        ∃ U v V : PowerSeries K, j U = ℘'[L] (z T) ∧ j v = t T - tracePeriodOdd ζ (z T) ∧ j V = ℘[L] (z T) ∧
          ∀ n : ℕ, ‖U.coeff n‖ ≤ 1 ∧ ‖v.coeff n‖ ≤ ‖(2 : K)⁻¹‖ ∧
            ‖V.coeff n‖ ≤ ‖(12 : K)⁻¹‖ := by
  choose z hz using fun P => surj (r P)
  have mem (P : W.Point) (hp : N • P = 0) (np : P ≠ 0) : z P ∉ L.lattice := by
    exact fun h => rn P hp np ((hz P).symm.trans ((ker _).mpr h))
  refine ⟨z,hz,trace_slope_period_primitive i hi j W N positive unit card x y red E
    a₁ a₃ b₂ e₁ e₃ e₂ L ζ z ?_ ?_ ?_ mem dz (trace_period_secant E L π ker coord)⟩
  · intro P hp np
    rw [(coord _ (mem P hp np)).1,hz,rx P hp np]
  · intro P hp np
    rw [(coord _ (mem P hp np)).2,hz,rx P hp np,ry P hp np]
  · intro P Q hp hq
    rw [← ker,map_sub,map_add,hz,hz,hz,ra P Q hp hq,sub_self]

end Q484.Crystal
