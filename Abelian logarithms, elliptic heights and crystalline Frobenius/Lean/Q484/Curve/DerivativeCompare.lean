import Q484.Curve.CurveConstants

namespace Q484.Curve
universe u
variable {F : Type*} {K L : Type u} [Field F] [Field K] [Field L]
    [Algebra F K] [Algebra F L] [Algebra K L] [IsScalarTower F K L]

/-- A tangent vector at a generic point of a curve is determined by its
value on a separating parameter. The target may be a larger field. -/
theorem curve_derivative_compare [IsAlgClosed F] [CharZero K]
    (hk : Algebra.trdeg F K ≤ 1) (D : Derivation F K K) (δ : Derivation F K L)
    (t : K) (ht : D t = 1) (y : K) :
    δ y = δ t * algebraMap K L (D y) := by
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff K _).mp
  intro φ
  let d : Derivation F K K :=
    Derivation.mk' ((φ.restrictScalars F).comp δ.toLinearMap) (by
      intro x z
      change φ (δ (x * z)) = x • φ (δ z) + z • φ (δ x)
      rw [δ.leibniz, map_add, map_smul, map_smul])
  have h : d - φ (δ t) • D = 0 := by
    by_contra hn
    have hz : (d - φ (δ t) • D) t = 0 := by
      change φ (δ t) - φ (δ t) * D t = 0
      rw [ht,mul_one,sub_self]
    obtain ⟨b,hb⟩ := curve_derivation_constants hk _ hn t hz
    rw [hb,D.map_algebraMap] at ht
    exact zero_ne_one ht
  have hy := DFunLike.congr_fun h y
  change φ (δ y) - φ (δ t) * D y = 0 at hy
  rw [map_sub, mul_comm (δ t), ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm (D y)]
  exact hy

end Q484.Curve
