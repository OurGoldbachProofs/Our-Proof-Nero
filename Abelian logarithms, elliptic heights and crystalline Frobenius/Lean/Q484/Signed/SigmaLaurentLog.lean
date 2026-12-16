import Q484.Signed.SigmaLaurentDerivative
import Q484.Signed.SigmaPole

namespace Q484.Signed
open PowerSeries

variable {K U : Type*} [Field K] [Field U] [Algebra K U]

private theorem sigma_log_euler (b : ℕ) :
    X * derivative (X ^ b : PowerSeries K) = C (b : K) * X ^ b := by
  induction b with
  | zero =>
    have hone : derivative (1 : PowerSeries K) = 0 := by
      simpa using (PowerSeries.derivative_C (1 : K))
    simp [hone]
  | succ b ih =>
    rw [pow_succ', Derivation.leibniz, smul_eq_mul, smul_eq_mul,
      derivative_X, Nat.cast_succ, map_add, map_one]
    linear_combination X * ih

theorem sigma_laurent_log (F : U →ₐ[K] LaurentSeries K) (δ : U → U) (den : U)
    (a b : ℕ) (u : PowerSeries K) (hu : constantCoeff u ≠ 0)
    (hden : algebraMap (PowerSeries K) (LaurentSeries K) (X^b) * F den =
      algebraMap (PowerSeries K) (LaurentSeries K) (X^a * u))
    (hd : ∀ z (j : ℤ), (F (δ z)).coeff (j-1) = (j : K) * (F z).coeff j) :
    ∃ L : PowerSeries K,
      L * (X ^ a * u) * X ^ b =
        X * (derivative (X ^ a * u) * X ^ b - (X ^ a * u) * derivative (X ^ b)) ∧
      algebraMap (PowerSeries K) (LaurentSeries K) (X * derivative L - L) =
        algebraMap (PowerSeries K) (LaurentSeries K) (X^2) * F (δ (δ den / den)) := by
  have hd' (z : U) (i : ℤ) :
      (F (δ z)).coeff i = ((i+1 : ℤ) : K) * (F z).coeff (i+1) := by
    simpa only [add_sub_cancel_right] using hd z (i+1)
  obtain ⟨L,hL,_⟩ := sigma_pole_expansion a b u hu
  refine ⟨L,hL,?_⟩
  have e : L * (X^a * u) = X * derivative (X^a * u) - C (b : K) * (X^a * u) := by
    apply mul_right_cancel₀ (pow_ne_zero b PowerSeries.X_ne_zero)
    linear_combination hL - (X^a * u) * sigma_log_euler (K := K) b
  have hn : X^a * u ≠ 0 := mul_ne_zero (pow_ne_zero a PowerSeries.X_ne_zero)
    (fun h => hu (by rw [h, map_zero]))
  have nz : algebraMap (PowerSeries K) (LaurentSeries K) (X^a * u) ≠ 0 :=
    fun h => hn (IsFractionRing.injective (PowerSeries K) (LaurentSeries K)
      (h.trans (map_zero _).symm))
  have nd : F den ≠ 0 := fun h => nz (by rw [← hden,h,mul_zero])
  have d := (sigma_laurent_deriv_iff b (X^a*u) (F den) (F (δ den)) hden).mp (hd' den)
  rw [← e, map_mul _ L] at d
  have h : algebraMap (PowerSeries K) (LaurentSeries K) (X^1) * F (δ den / den) =
      algebraMap (PowerSeries K) (LaurentSeries K) L := by
    apply mul_right_cancel₀ nz
    rw [← d, ← hden, map_div₀, pow_one, pow_succ X b, map_mul]
    field_simp
    <;> ring
  have g := (sigma_laurent_deriv_iff 1 L (F (δ den / den)) (F (δ (δ den / den))) h).mp
    (hd' (δ den / den))
  simpa only [Nat.cast_one, map_one, one_mul] using g.symm

theorem sigma_laurent_log_origin (F : U →ₐ[K] LaurentSeries K) (δ : U → U) (den : U)
    (b : ℕ) (N L : PowerSeries K) (hu : constantCoeff N ≠ 0)
    (hden : algebraMap (PowerSeries K) (LaurentSeries K) (X^b) * F den =
      algebraMap (PowerSeries K) (LaurentSeries K) N)
    (hd : ∀ z (j : ℤ), (F (δ z)).coeff (j-1) = (j : K) * (F z).coeff j)
    (hL : L = -C (b : K) + X * (derivative N * N⁻¹)) :
    algebraMap (PowerSeries K) (LaurentSeries K) (X * derivative L - L) =
      algebraMap (PowerSeries K) (LaurentSeries K) (X^2) * F (δ (δ den / den)) := by
  obtain ⟨M,hm,h⟩ := sigma_laurent_log F δ den 0 b N hu (by simpa using hden) hd
  have hn : N ≠ 0 := fun he => hu (by rw [he,map_zero])
  have eq : M = L := by
    simp only [pow_zero, one_mul] at hm
    apply mul_right_cancel₀ hn
    apply mul_right_cancel₀ (pow_ne_zero b PowerSeries.X_ne_zero)
    rw [hm,hL]
    linear_combination -N * sigma_log_euler (K := K) b -
      (X * X^b * derivative N) * PowerSeries.mul_inv_cancel N hu
  rwa [← eq]

end Q484.Signed


