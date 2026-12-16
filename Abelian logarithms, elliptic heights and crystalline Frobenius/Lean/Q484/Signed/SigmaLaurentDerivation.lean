import Q484.Signed.SigmaLaurentDerivative

namespace Q484.Signed
open PowerSeries
variable {K : Type*} [Field K]

theorem sigma_laurent_clear (f : LaurentSeries K) :
    ∃ (n : ℕ) (u : PowerSeries K), algebraMap (PowerSeries K) (LaurentSeries K) (X^n) * f =
      algebraMap (PowerSeries K) (LaurentSeries K) u := by
  let n := f.order.natAbs
  refine ⟨n, PowerSeries.mk (fun i => f.coeff (i-n)), ?_⟩
  ext i
  rw [sigma_laurent_shift]
  change _ = ((PowerSeries.mk (fun j => f.coeff (j-n)) : PowerSeries K) : LaurentSeries K).coeff i
  rw [PowerSeries.coeff_coe]
  split_ifs with hi
  · apply HahnSeries.coeff_eq_zero_of_lt_order
    unfold n
    omega
  · rw [PowerSeries.coeff_mk, Int.natAbs_of_nonneg (le_of_not_gt hi)]

private theorem sigma_laurent_coeff_aux (f : LaurentSeries K) (i : ℤ) :
    (LaurentSeries.derivative K f).coeff i = ((i+1 : ℤ) : K) * f.coeff (i+1) := by
  rw [LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_coeff]
  simp [zsmul_eq_mul]

private theorem sigma_laurent_leibniz (f g : LaurentSeries K) :
    LaurentSeries.derivative K (f*g) =
      f * LaurentSeries.derivative K g + g * LaurentSeries.derivative K f := by
  obtain ⟨n,u,hu⟩ := sigma_laurent_clear f
  obtain ⟨m,v,hv⟩ := sigma_laurent_clear g
  let ρ := algebraMap (PowerSeries K) (LaurentSeries K)
  have hfg : ρ (X^(n+m)) * (f*g) = ρ (u*v) := by
    rw [pow_add,map_mul,map_mul]; unfold ρ; rw [← hu,← hv]
    ring
  have hf := (sigma_laurent_deriv_iff n u _ _ hu).mp (sigma_laurent_coeff_aux f)
  have hg := (sigma_laurent_deriv_iff m v _ _ hv).mp (sigma_laurent_coeff_aux g)
  have h := (sigma_laurent_deriv_iff (n+m) (u*v) _ _ hfg).mp (sigma_laurent_coeff_aux (f*g))
  have hn : ρ (X^(n+m+1)) ≠ 0 := fun he =>
    pow_ne_zero _ PowerSeries.X_ne_zero (IsFractionRing.injective (PowerSeries K) (LaurentSeries K)
      (he.trans (map_zero _).symm))
  apply mul_left_cancel₀ hn
  rw [h,mul_add,show ρ (X^(n+m+1)) * (f * LaurentSeries.derivative K g) =
      ρ (X^n) * f * (ρ (X^(m+1)) * LaurentSeries.derivative K g) by
        simp only [pow_add,map_mul]; ring,
    show ρ (X^(n+m+1)) * (g * LaurentSeries.derivative K f) =
      ρ (X^m) * g * (ρ (X^(n+1)) * LaurentSeries.derivative K f) by
        simp only [pow_add,map_mul]; ring,hu,hv,hg,hf]
  simp only [Derivation.leibniz, smul_eq_mul, Nat.cast_add, map_add, map_sub, map_mul]
  ring

set_option maxHeartbeats 1600000 in
noncomputable def sigmaLaurentD (K : Type*) [Field K] :
    Derivation K (LaurentSeries K) (LaurentSeries K) where
  toFun := fun f => LaurentSeries.derivative K f
  map_add' := fun f g => map_add (LaurentSeries.derivative K) f g
  map_smul' := by
    intro a f
    rw [RingHom.id_apply]
    rw [Algebra.smul_def,sigma_laurent_leibniz]
    have hc : LaurentSeries.derivative K (algebraMap K (LaurentSeries K) a) = 0 := by
      ext i
      rw [sigma_laurent_coeff_aux,LaurentSeries.algebraMap_apply,HahnSeries.C_apply,HahnSeries.coeff_zero]
      by_cases h : i+1=0
      · rw [h,Int.cast_zero,zero_mul]
      · rw [HahnSeries.coeff_single_of_ne (by omega),mul_zero]
    rw [hc,mul_zero,add_zero]
    ext i
    rw [LaurentSeries.algebraMap_apply,HahnSeries.C_apply,HahnSeries.coeff_single_mul,sub_zero]
    rfl
  map_one_eq_zero' := by
    change LaurentSeries.derivative K (1 : LaurentSeries K) = 0
    have h := sigma_laurent_leibniz (1 : LaurentSeries K) 1
    rw [one_mul,one_mul] at h
    exact (add_left_cancel (show LaurentSeries.derivative K 1 + LaurentSeries.derivative K 1 =
      LaurentSeries.derivative K 1 + 0 by rw [add_zero]; exact h.symm))
  leibniz' := fun f g => sigma_laurent_leibniz f g

theorem sigmaLaurentD_coeff (x : LaurentSeries K) (j : ℤ) :
    (sigmaLaurentD K x).coeff (j-1) = (j : K) * x.coeff j := by
  change (LaurentSeries.derivative K x).coeff (j-1) = _
  simpa only [sub_add_cancel] using sigma_laurent_coeff_aux x (j-1)

theorem sigmaLaurentD_series (u : PowerSeries K) :
    sigmaLaurentD K (algebraMap (PowerSeries K) (LaurentSeries K) u) =
      algebraMap (PowerSeries K) (LaurentSeries K) (derivative u) := by
  have h := (sigma_laurent_deriv_iff 0 u _ _ (by simp : algebraMap (PowerSeries K)
    (LaurentSeries K) (X^0) * algebraMap (PowerSeries K) (LaurentSeries K) u =
    algebraMap (PowerSeries K) (LaurentSeries K) u)).mp (sigma_laurent_coeff_aux _)
  have hn : algebraMap (PowerSeries K) (LaurentSeries K) X ≠ 0 := fun he =>
    PowerSeries.X_ne_zero (IsFractionRing.injective (PowerSeries K) (LaurentSeries K)
      (he.trans (map_zero _).symm))
  change LaurentSeries.derivative K (algebraMap (PowerSeries K) (LaurentSeries K) u) = _
  apply mul_left_cancel₀ hn
  simpa only [zero_add, pow_one, Nat.cast_zero, map_zero, zero_mul, sub_zero, map_mul] using h

end Q484.Signed



