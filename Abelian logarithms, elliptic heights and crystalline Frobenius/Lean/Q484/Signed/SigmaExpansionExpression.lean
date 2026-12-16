import Q484.Signed.SigmaLaurentLog
namespace Q484.Signed
open PowerSeries
variable {K U : Type*} [Field K] [Field U] [Algebra K U]

theorem sigma_expansion_expression (F : U →ₐ[K] LaurentSeries K)
    (δ : U → U) (den x y : U) (l : K) (n : ℕ) (xf xi L : PowerSeries K)
    (hf : algebraMap (PowerSeries K) (LaurentSeries K) (X^2 * C l^2) * F y =
      algebraMap (PowerSeries K) (LaurentSeries K) xf)
    (hi : algebraMap (PowerSeries K) (LaurentSeries K) (X^2) * F x =
      algebraMap (PowerSeries K) (LaurentSeries K) xi)
    (hd : algebraMap (PowerSeries K) (LaurentSeries K) (X * derivative L - L) =
        algebraMap (PowerSeries K) (LaurentSeries K) (X^2) * F (δ (δ den / den))) :
    algebraMap (PowerSeries K) (LaurentSeries K)
      (-2 * xf + 2 * C (n : K) * xi - (X * derivative L - L)) =
      algebraMap (PowerSeries K) (LaurentSeries K) (X^2) *
        F ((-2 * l^2) • y + (2 * (n : K)) • x - δ (δ den / den)) := by
  have hc (a : K) : algebraMap (PowerSeries K) (LaurentSeries K) (C a) =
      algebraMap K (LaurentSeries K) a := by rfl
  rw [map_sub, hd, map_add, map_mul, map_mul, ← hf, ← hi, map_mul _ (X^2),
    map_pow _ (C l), hc, map_mul _ 2, hc, Algebra.smul_def, Algebra.smul_def,
    map_sub F, map_add F, map_mul F, map_mul F, F.commutes, F.commutes]
  simp only [map_mul, map_neg, map_ofNat, map_pow]
  ring

end Q484.Signed

