import Q484.Signed.SigmaEven

namespace Q484.Signed
open PowerSeries

variable {K : Type*} [Field K]

/-- The chart [t : -1 : w] at infinity on y² = x³ + a₂ x² + a₄ x + a₆.
In a translated logarithm coordinate X, t = X u with u even and
u(0) = l. For an isogeny l is the multiplier on differentials.
The conclusion clears w from l² X² x = 1 + X² v. -/
theorem sigma_weierstrass_chart (E : WeierstrassCurve K)
    (t w u : PowerSeries K) (l : K) (hl : l ≠ 0)
    (ht : t = X * u) (hu : constantCoeff u = l) (he : sigmaEven u)
    (hw : constantCoeff w = 0)
    (h : w + (-C E.a₁) * t * w - C E.a₃ * w ^ 2 =
      t ^ 3 + C E.a₂ * t ^ 2 * w + C E.a₄ * t * w ^ 2 + C E.a₆ * w ^ 3)
    (h1 : E.a₁ = 0) (h3 : E.a₃ = 0) :
    ∃ v : PowerSeries K, (1 + X ^ 2 * v) * w = C l ^ 2 * X ^ 2 * t := by
  obtain ⟨r, hr⟩ := PowerSeries.X_dvd_iff.mpr hw
  obtain ⟨q, hq⟩ := PowerSeries.X_dvd_iff.mpr
    (show constantCoeff (u - C l) = 0 by simp [hu])
  have hq0 : constantCoeff q = 0 := by
    have hd := congrArg (fun s : PowerSeries K => constantCoeff (derivative s)) hq
    simpa [sigma_even_derivative he, Derivation.leibniz, smul_eq_mul] using hd.symm
  obtain ⟨s, hs⟩ := PowerSeries.X_dvd_iff.mpr hq0
  have hus : u - C l = X ^ 2 * s := by rw [hq, hs]; ring
  let p := C E.a₂ * u ^ 2 + C E.a₄ * u * r + C E.a₆ * r ^ 2
  have hd : (1 - X ^ 2 * p) * w = X ^ 2 * t * u ^ 2 := by
    simp only [h1, h3, map_zero, neg_zero, zero_mul, add_zero, sub_zero] at h
    rw [ht, hr] at h ⊢
    unfold p
    linear_combination h
  have hinv := PowerSeries.mul_inv_cancel u (by rw [hu]; exact hl)
  refine ⟨-(C l ^ 2 * p + s * (u + C l)) * (u⁻¹) ^ 2, ?_⟩
  have hv : (1 + X ^ 2 * (-(C l ^ 2 * p + s * (u + C l)) * (u⁻¹) ^ 2)) * u ^ 2 =
      C l ^ 2 * (1 - X ^ 2 * p) := by
    rw [add_mul, mul_assoc (X ^ 2), mul_assoc (-(C l ^ 2 * p + s * (u + C l))),
      ← mul_pow, mul_comm u⁻¹ u, hinv]
    linear_combination (u + C l) * hus
  apply mul_right_cancel₀ (pow_ne_zero 2 (show u ≠ 0 by
    intro e
    exact hl (by rw [← hu, e, map_zero])))
  linear_combination w * hv + C l ^ 2 * hd

end Q484.Signed
