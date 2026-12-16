import Mathlib

namespace Q484.Signed

open WeierstrassCurve.Affine WeierstrassCurve.Affine.CoordinateRing

variable {F : Type*} [Field F] {W : WeierstrassCurve.Affine F}

theorem sigma_x_factor_zero {x y u v : F} (h : W.Nonsingular x y)
    (k : W.Nonsingular u v) :
    x - u = 0 ↔ Point.some x y h = Point.some u v k ∨
      Point.some x y h = -Point.some u v k :=
  sub_eq_zero.trans Point.X_eq_iff

noncomputable def sigmaPointIdeal : W.Point → Ideal W.CoordinateRing
  | .zero => 1
  | .some x y _ => XYIdeal W x (Polynomial.C y)

noncomputable def sigmaXIdeal : W.Point → Ideal W.CoordinateRing
  | .zero => 1
  | .some x _ _ => XIdeal W x

theorem sigma_x_ideal_factor (T : W.Point) :
    sigmaXIdeal T = sigmaPointIdeal (-T) * sigmaPointIdeal T := by
  cases T with
  | zero => exact (one_mul (1 : Ideal W.CoordinateRing)).symm
  | some x y h => exact (XYIdeal_neg_mul h).symm

theorem sigma_x_ideal_double (T : W.Point) (h : -T = T) :
    sigmaXIdeal T = sigmaPointIdeal T ^ 2 := by
  rw [sigma_x_ideal_factor, h, pow_two]

/-- The entire affine principal ideal factors as the square of the
product of the nonidentity kernel point ideals. This retains multiplicity
at fixed points of negation, also in characteristic two. -/
theorem sigma_kernel_ideal [DecidableEq F] (G : AddSubgroup W.Point) [Fintype G] :
    (∏ T ∈ (Finset.univ : Finset G).erase 0, sigmaXIdeal (T : W.Point)) =
    (∏ T ∈ (Finset.univ : Finset G).erase 0, sigmaPointIdeal (T : W.Point)) ^ 2 := by
  classical
  have he (f : W.Point → Ideal W.CoordinateRing) (hf : f 0 = 1) :
      (∏ T ∈ (Finset.univ : Finset G).erase 0, f (T : W.Point)) =
      ∏ T : G, f (T : W.Point) := by
    conv_rhs => rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ (0 : G))]
    rw [AddSubgroup.coe_zero, hf, mul_one]
  rw [he sigmaXIdeal rfl, he sigmaPointIdeal rfl]
  simp only [sigma_x_ideal_factor, Finset.prod_mul_distrib]
  have hn : (∏ T : G, sigmaPointIdeal (-(T : W.Point))) =
      ∏ T : G, sigmaPointIdeal (T : W.Point) :=
    Equiv.prod_comp (Equiv.neg G) (fun T : G => sigmaPointIdeal (T : W.Point))
  rw [hn, pow_two]

end Q484.Signed
