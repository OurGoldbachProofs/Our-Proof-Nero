import Mathlib

namespace Q484.Crystal

variable {R σ n : Type*} [CommRing R] [Fintype n]

private theorem trace_transport_matrix_chain (D : R → R) (φ : R →+* R) (a : R)
    (chain : ∀ f, D (φ f) = a * φ (D f)) (M P : Matrix n n R)
    (h : P.map D = M * P) :
    (P.map φ).map D = (a • M.map φ) * P.map φ := by
  have hm : (M * P).map φ = M.map φ * P.map φ := by
    apply Matrix.ext
    intro i j
    simp only [Matrix.map_apply,Matrix.mul_apply,map_sum,map_mul]
  rw [Matrix.smul_mul,← hm,← h]
  apply Matrix.ext
  intro i j
  exact chain (P i j)

section
open PowerSeries

theorem trace_derivative_expand (q : ℕ) (hq : q ≠ 0) (f : PowerSeries R) :
    derivative (expand q hq f) =
      ((q : PowerSeries R) * X^(q-1)) * expand q hq (derivative f) := by
  rw [expand_apply,derivative_subst (HasSubst.X_pow hq),derivative_X_pow,
    expand_apply,map_natCast,mul_comm]

omit [Fintype n] in
theorem trace_transport_expand_chain (q : ℕ) (hq : q ≠ 0) (P : Matrix n n (PowerSeries R)) :
    (P.map (expand q hq)).map derivative =
      ((q : PowerSeries R) * X^(q-1)) • (P.map derivative).map (expand q hq) := by
  apply Matrix.ext
  intro i j
  exact trace_derivative_expand q hq (P i j)

theorem trace_transport_expand (q : ℕ) (hq : q ≠ 0) (M P : Matrix n n (PowerSeries R))
    (h : P.map derivative = M * P) :
    (P.map (expand q hq)).map derivative =
      (((q : PowerSeries R) * X^(q-1)) • M.map (expand q hq)) * P.map (expand q hq) :=
  trace_transport_matrix_chain derivative (expand q hq).toRingHom _
    (trace_derivative_expand q hq) M P h

theorem trace_transport_expand_zero (q : ℕ) (hq : q ≠ 0) (P : Matrix n n (PowerSeries R)) :
    (P.map (expand q hq)).map constantCoeff = P.map constantCoeff := by
  apply Matrix.ext
  intro i j
  exact constantCoeff_expand q hq (P i j)
end

section
open MvPowerSeries Finsupp

private theorem trace_coeff_euler (i : σ) (f : MvPowerSeries σ R) (d : σ →₀ ℕ) :
    coeff d (pderiv i f * X i) = coeff d f * (d i : R) := by
  classical
  rw [X,coeff_mul_monomial]
  by_cases h : single i 1 ≤ d
  · have hd := congrArg (fun m : σ →₀ ℕ => m i) (tsub_add_cancel_of_le h)
    simp only [Finsupp.add_apply,single_eq_same] at hd
    rw [ite_eq_left h,mul_one,coeff_pderiv,tsub_add_cancel_of_le h,← Nat.cast_succ,Nat.succ_eq_add_one,hd]
  · have hd : d i = 0 := by
      by_contra hdi
      apply h
      intro k
      by_cases hk : k = i
      · subst k
        rw [single_eq_same]
        exact Nat.one_le_iff_ne_zero.mpr hdi
      · rw [single_eq_of_ne hk]
        exact Nat.zero_le _
    rw [ite_eq_right h,hd,Nat.cast_zero,mul_zero]

private theorem trace_euler_expand (q : ℕ) (hq : q ≠ 0) (i : σ) (f : MvPowerSeries σ R) :
    pderiv i (expand q hq f) * X i = C (q : R) * expand q hq (pderiv i f * X i) := by
  classical
  ext d
  rw [trace_coeff_euler,coeff_C_mul]
  by_cases h : ∀ j, q ∣ d j
  · let m := d.mapRange (fun n => n/q) (Nat.zero_div q)
    have eq : q • m = d := (Finsupp.ext fun a => Nat.eq_mul_of_div_eq_right (h a) rfl).symm
    rw [← eq,coeff_expand_smul,coeff_expand_smul,trace_coeff_euler]
    simp only [Finsupp.smul_apply,smul_eq_mul,Nat.cast_mul]
    ring
  · push Not at h
    obtain ⟨j,hj⟩ := h
    rw [coeff_expand_of_not_dvd q hq _ hj,coeff_expand_of_not_dvd q hq _ hj,
      zero_mul,mul_zero]

private theorem trace_X_cancel (i : σ) {f g : MvPowerSeries σ R}
    (h : f * X i = g * X i) : f = g := by
  ext d
  have hd := congrArg (coeff (d + single i 1)) h
  simpa only [X,coeff_add_mul_monomial,mul_one] using hd

theorem trace_pderiv_expand (q : ℕ) (hq : q ≠ 0) (i : σ) (f : MvPowerSeries σ R) :
    pderiv i (expand q hq f) =
      ((q : MvPowerSeries σ R) * X i^(q-1)) * expand q hq (pderiv i f) := by
  apply trace_X_cancel i
  have hx : (X i : MvPowerSeries σ R)^q = X i^(q-1) * X i := by
    rw [← pow_succ,Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hq)]
  rw [trace_euler_expand,map_mul,expand_X,map_natCast,hx]
  ring

omit [Fintype n] in
theorem trace_transport_expand_mv_chain (q : ℕ) (hq : q ≠ 0) (i : σ)
    (P : Matrix n n (MvPowerSeries σ R)) :
    (P.map (expand q hq)).map (pderiv i) =
      ((q : MvPowerSeries σ R) * X i^(q-1)) • (P.map (pderiv i)).map (expand q hq) := by
  apply Matrix.ext
  intro j k
  exact trace_pderiv_expand q hq i (P j k)

theorem trace_transport_expand_mv (q : ℕ) (hq : q ≠ 0) (i : σ)
    (M P : Matrix n n (MvPowerSeries σ R)) (h : P.map (pderiv i) = M * P) :
    (P.map (expand q hq)).map (pderiv i) =
      (((q : MvPowerSeries σ R) * X i^(q-1)) • M.map (expand q hq)) * P.map (expand q hq) :=
  trace_transport_matrix_chain (pderiv i) (expand q hq).toRingHom _
    (trace_pderiv_expand q hq i) M P h

theorem trace_transport_expand_mv_zero (q : ℕ) (hq : q ≠ 0)
    (P : Matrix n n (MvPowerSeries σ R)) :
    (P.map (expand q hq)).map constantCoeff = P.map constantCoeff := by
  apply Matrix.ext
  intro i j
  exact constantCoeff_expand q hq (P i j)

end
end Q484.Crystal

