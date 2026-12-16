import Q484.Height.BernardiBaseChange

namespace Q484.Height
open PowerSeries Q484.Signed

variable {K L : Type*} [Field K] [Field L] [CharZero K] [CharZero L]

theorem bernardiPrimitive_map (f : K →+* L) (x : PowerSeries K) :
    PowerSeries.map f (bernardiPrimitive x) = bernardiPrimitive (PowerSeries.map f x) := by
  ext n
  cases n <;> simp [coeff_map, bernardiPrimitive]

private theorem bernardi_ode_unique (a u v : PowerSeries K)
    (hu : derivative u = u * a) (hv : derivative v = v * a)
    (hc : constantCoeff u = constantCoeff v) : u = v := by
  ext n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simpa only [coeff_zero_eq_constantCoeff] using hc
    | succ k =>
      apply mul_right_cancel₀ (show (k : K) + 1 ≠ 0 by exact_mod_cast Nat.succ_ne_zero k)
      rw [← coeff_derivative, ← coeff_derivative, hu, hv, coeff_mul, coeff_mul]
      apply Finset.sum_congr rfl
      rintro ⟨i,j⟩ hij
      have he : i+j = k := by simpa using hij
      exact congrArg (fun z => z * coeff j a) (ih i (by omega))

private theorem bernardi_exp_ode (x : PowerSeries K) :
    derivative (subst (bernardiPrimitive x) (PowerSeries.exp K)) =
      subst (bernardiPrimitive x) (PowerSeries.exp K) * x := by
  rw [derivative_subst (HasSubst.of_constantCoeff_zero' (bernardiPrimitive_zero x)),
    derivative_exp, bernardiPrimitive_derivative]

private theorem bernardi_exp_constant (x : PowerSeries K) :
    constantCoeff (subst (bernardiPrimitive x) (PowerSeries.exp K)) = 1 := by
  have hs := HasSubst.of_constantCoeff_zero' (bernardiPrimitive_zero x)
  have hz : constantCoeff (subst (bernardiPrimitive x) (PowerSeries.exp K - 1) : PowerSeries K) = 0 :=
    constantCoeff_subst_eq_zero (bernardiPrimitive_zero x) _ (by simp [constantCoeff_exp])
  rw [← coe_substAlgHom hs, map_sub, map_one, map_sub, map_one, sub_eq_zero,
    coe_substAlgHom hs] at hz
  exact hz

theorem bernardiSeries_map (f : K →+* L) (x : PowerSeries K) :
    PowerSeries.map f (bernardiSeries x) = bernardiSeries (PowerSeries.map f x) := by
  unfold bernardiSeries
  rw [map_mul, PowerSeries.map_X]
  apply congrArg (fun z : PowerSeries L => X * z)
  refine bernardi_ode_unique _ _ _ ?_ (bernardi_exp_ode _) ?_
  · rw [← bernardi_map_derivative, bernardi_exp_ode, map_mul, bernardiPrimitive_map, map_neg]
  · rw [← coeff_zero_eq_constantCoeff, coeff_map, coeff_zero_eq_constantCoeff,
      bernardi_exp_constant, map_one, coeff_zero_eq_constantCoeff, bernardi_exp_constant]

theorem bernardiSeries_reciprocal_iff (f : K →+* L) (x : PowerSeries K) (u v : K) :
    ReciprocalFactor (bernardiSeries (PowerSeries.map f x)) (f u) (f v) ↔
      ReciprocalFactor (bernardiSeries x) u v := by
  rw [← bernardiSeries_map, reciprocalFactor_map_iff]

end Q484.Height


