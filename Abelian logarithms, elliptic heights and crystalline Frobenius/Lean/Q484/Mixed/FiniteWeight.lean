import Mathlib

namespace Q484.Mixed

open NumberField

theorem finite_weight_bound {K F : Type*} [Field K] [Field F] [NumberField K]
    [NumberField F] [Algebra K F] (a : Kˣ) (M : ℕ) (hM : 0 < M)
    (ha : IsIntegral ℤ ((M : K) * (a : K)))
    (hi : IsIntegral ℤ ((M : K) * (a : K)⁻¹)) (v : FinitePlace F) :
    |Real.log (v (algebraMap K F (a : K)))| ≤ -Real.log (v (M : F)) := by
  have hpos : 0 < v (M : F) := v.val.pos (Nat.cast_ne_zero.mpr hM.ne')
  have bound (x : K) (hx : x ≠ 0) (hint : IsIntegral ℤ ((M : K) * x)) :
      Real.log (v (M : F)) + Real.log (v (algebraMap K F x)) ≤ 0 := by
    have h : IsIntegral ℤ (algebraMap K F ((M : K) * x)) :=
      IsIntegral.map (IsScalarTower.toAlgHom ℤ K F) hint
    have hv : v (algebraMap K F ((M : K) * x)) ≤ 1 := by
      rw [← FinitePlace.norm_embedding_eq]
      exact FinitePlace.norm_le_one F v.maximalIdeal
        (⟨algebraMap K F ((M : K) * x), h⟩ : 𝓞 F)
    rw [map_mul (algebraMap K F), map_natCast, map_mul] at hv
    have hp : 0 < v (algebraMap K F x) := v.val.pos ((map_ne_zero (algebraMap K F)).mpr hx)
    rw [← Real.log_mul hpos.ne' hp.ne']
    exact Real.log_nonpos (mul_pos hpos hp).le hv
  have hu := bound (a : K) a.ne_zero ha
  have hl := bound (a : K)⁻¹ (inv_ne_zero a.ne_zero) hi
  rw [map_inv₀, map_inv₀, Real.log_inv] at hl
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end Q484.Mixed
