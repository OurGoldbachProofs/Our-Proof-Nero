import Mathlib

namespace Q484.Signed
open PowerSeries

theorem inversion_unit_exists (R : Type*) [CommRing R] :
    ∃ u : PowerSeries R, (1 + X) * u = 1 := by
  have h : IsUnit (1 + X : PowerSeries R) := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    simp
  obtain ⟨u, hu⟩ := (h.dvd : (1 + X : PowerSeries R) ∣ 1)
  exact ⟨u, hu.symm⟩

theorem inversion_order {R : Type*} [CommRing R] [IsDomain R]
    {u : PowerSeries R} (hu : (1 + X) * u = 1) (f : PowerSeries R) :
    PowerSeries.order (PowerSeries.subst (u - 1) f) = f.order ∧
    ∀ r : ℕ, f.order = r →
      coeff r (PowerSeries.subst (u - 1) f) = (-1 : R) ^ r * coeff r f := by
  have h0 : constantCoeff u = 1 := by
    simpa using congrArg constantCoeff hu
  have hz : constantCoeff (u - 1) = 0 := by simp [h0]
  have hs := HasSubst.of_constantCoeff_zero' hz
  have hx : u - 1 = X * (-u) := by
    linear_combination hu
  have aux (r : ℕ) (hr : f.order = r) :
      PowerSeries.order (PowerSeries.subst (u - 1) f) = r ∧
      coeff r (PowerSeries.subst (u - 1) f) = (-1 : R) ^ r * coeff r f := by
    have hd : X ^ r ∣ f := by simpa [hr] using (X_pow_order_dvd : X ^ f.order.toNat ∣ f)
    obtain ⟨g,hg⟩ := hd
    have hc : constantCoeff (PowerSeries.subst (u - 1) g) = constantCoeff g :=
      constantCoeff_subst_of_constantCoeff_zero hz g
    have he : PowerSeries.subst (u - 1) f =
        X ^ r * ((-u) ^ r * PowerSeries.subst (u - 1) g) := by
      rw [hg, ← coe_substAlgHom hs, map_mul, map_pow, substAlgHom_X,
        coe_substAlgHom hs]
      nth_rw 1 [hx]
      rw [mul_pow, mul_assoc]
    have hlead : coeff r (PowerSeries.subst (u - 1) f) = (-1 : R) ^ r * coeff r f := by
      rw [he, hg, coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self,
        coeff_zero_eq_constantCoeff, map_mul, map_pow, map_neg, h0, hc,
        coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self, coeff_zero_eq_constantCoeff]
    refine ⟨PowerSeries.order_eq_nat.mpr ⟨?_, ?_⟩, hlead⟩
    · rw [hlead]
      exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) (PowerSeries.order_eq_nat.mp hr).1
    · intro i hi
      rw [he, coeff_X_pow_mul', ite_eq_right (not_le.mpr hi)]
  refine ⟨?_, fun r hr => (aux r hr).2⟩
  by_cases hf : f = 0
  · rw [hf, ← coe_substAlgHom hs, map_zero]
  · have hr := (coe_toNat_order hf).symm
    exact (aux _ hr).1.trans hr.symm

end Q484.Signed

