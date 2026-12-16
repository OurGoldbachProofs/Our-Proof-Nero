import Q473Plus.Volume.CanonicalJacobian

namespace Q473Plus.Volume.Cartier
open MvPolynomial

variable {d : ℕ} {K : Type} [Field K]

theorem log_canonical_power (φ : MvPolynomial (Fin d) ℂ →+* K)
    (w : Fin d → Fin d → ℕ) (u : Fin d → ℂ)
    (hx : ∀ i, φ (toricCoordinates w X (fun k => C (u k)) i) ≠ 0)
    (hz : ∀ j, φ (X j) ≠ 0) (m : ℕ) :
    (φ (Matrix.of fun i j => pderiv j
      (toricCoordinates w X (fun k => C (u k)) i)).det /
        (∏ i, φ (toricCoordinates w X (fun k => C (u k)) i))) ^ m =
    ((Matrix.of fun i j => (w i j : ℤ)).det : K) ^ m /
      (∏ j, φ (X j)) ^ m := by
  rw [← div_pow]
  apply congrArg (fun z : K => z ^ m)
  apply (div_eq_div_iff (Finset.prod_ne_zero_iff.mpr fun i _ => hx i)
    (Finset.prod_ne_zero_iff.mpr fun j _ => hz j)).mpr
  have h := congrArg φ (canonical_jacobian_scalar w u)
  rw [map_mul, map_mul, map_prod, map_prod, map_intCast] at h
  exact h.trans (mul_comm _ _)

theorem toric_generic_nonzero (φ : MvPolynomial (Fin d) ℂ →+* K)
    (w : Fin d → Fin d → ℕ) (u : Fin d → ℂ)
    (hu : ∀ i, u i ≠ 0) (hz : ∀ j, φ (X j) ≠ 0) (i : Fin d) :
    φ (toricCoordinates w X (fun k => C (u k)) i) ≠ 0 := by
  rw [toricCoordinates, map_mul, map_prod]
  apply mul_ne_zero
  · exact ((isUnit_iff_ne_zero.mpr (hu i)).map (φ.comp C)).ne_zero
  · apply Finset.prod_ne_zero_iff.mpr
    intro j _
    rw [map_pow]
    exact pow_ne_zero _ (hz j)

end Q473Plus.Volume.Cartier
