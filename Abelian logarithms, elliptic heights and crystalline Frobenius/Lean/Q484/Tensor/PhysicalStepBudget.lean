import Q484.Tensor.AssignedDigits

namespace Q484.Tensor

private theorem digitScaleBound {u v x e : ℝ} (hu : 1 ≤ u) (hv : 1 ≤ v)
    (hx : 0 ≤ x) (hxv : x ≤ v) (he : 0 ≤ e) (he1 : e ≤ 1) :
    e + x * (e * u + (u + e) * e) ≤ 4 * u * v * e := by
  have hu0 : 0 ≤ u := zero_le_one.trans hu
  have hv0 : 0 ≤ v := zero_le_one.trans hv
  have h := one_le_mul_of_one_le_of_one_le hu hv
  calc
    _ = (1 + x * (u + (u + e))) * e := by ring
    _ ≤ (u * v + v * (u + (u + u))) * e := by
      have heu := he1.trans hu
      gcongr
    _ = _ := by ring

private theorem stepScaleBound {u v x n e : ℝ} (hu : 1 ≤ u) (hv : 1 ≤ v)
    (hx : 0 ≤ x) (hxv : x ≤ v) (hn : 0 ≤ n) (hnv : n ≤ v)
    (he : 0 ≤ e) (he1 : e ≤ 1) :
    n * (u + x * (u * u) + e) ≤ u^2 * v^2 * 2^5 := by
  have hu0 : 0 ≤ u := zero_le_one.trans hu
  have hv0 : 0 ≤ v := zero_le_one.trans hv
  have hu' : u ≤ v * (u * u) :=
    (le_mul_of_one_le_right hu0 hu).trans (le_mul_of_one_le_left (by positivity) hv)
  have he' := he1.trans (hu.trans hu')
  calc
    _ ≤ v * (v * (u * u) + v * (u * u) + v * (u * u)) := by gcongr
    _ = u^2 * v^2 * 3 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by norm_num) (by positivity)

set_option maxHeartbeats 800000 in
theorem physicalStepBudget {J : Type*} (width inner : ℕ) (ρ : J → ℕ)
    (k b bits L : ℕ) (hw : width ≤ 2^L) (hi : inner ≤ 2^L)
    (hr : ∀ i, ρ i ≤ 2^L) (hb : bits+k+2*L+6 ≤ b) :
    let M := (2 : ℝ)^(2*k+2*L+5)
    let a := (2 : ℝ)^(-((bits : ℝ)+L))
    (inner : ℝ)*((2:ℝ)^k+1/2^b) ≤ M ∧
    (2:ℝ)^k+1/2^b ≤ M ∧
    (∀ i, (inner : ℝ) * (2^k + ρ i * ((2:ℝ)^k * 2^k) + assignedDigitError (ρ i) b k) ≤ M) ∧
    0 ≤ a ∧ 1/(2:ℝ)^b ≤ a ∧ (∀ i, assignedDigitError (ρ i) b k ≤ a) ∧
    (width : ℝ)*a ≤ (2 : ℝ)^(-(bits : ℝ)) ∧ a ≤ (2 : ℝ)^(-(bits : ℝ)) := by
  intro M a
  have hu : 1 ≤ (2 : ℝ)^k := one_le_pow₀ (by norm_num)
  have hv : 1 ≤ (2 : ℝ)^L := one_le_pow₀ (by norm_num)
  have hi' : (inner : ℝ) ≤ (2 : ℝ)^L := by exact_mod_cast hi
  have hw' : (width : ℝ) ≤ (2 : ℝ)^L := by exact_mod_cast hw
  have hr' (i : J) : (ρ i : ℝ) ≤ (2 : ℝ)^L := by exact_mod_cast hr i
  have he : 1 / (2 : ℝ)^b ≤ 1 := by
    rw [div_le_iff₀ (by positivity), one_mul]
    exact one_le_pow₀ (by norm_num)
  have ha : a = 1 / (2 : ℝ)^(bits + L) := by
    unfold a
    rw [← Nat.cast_add, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast, one_div]
  have ha0 : 0 ≤ a := by rw [ha]; positivity
  have ha1 : a ≤ 1 := by
    rw [ha, div_le_iff₀ (by positivity), one_mul]
    exact one_le_pow₀ (by norm_num)
  have hsmall : 1 / (2 : ℝ)^b ≤ a := by
    rw [ha]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
  have hstep (i : J) : assignedDigitError (ρ i) b k ≤ a := by
    refine (digitScaleBound hu hv (Nat.cast_nonneg _) (hr' i) (by positivity) he).trans ?_
    rw [ha, ← mul_div_assoc, mul_one, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    calc
      _ = (2 : ℝ)^(2+k+L+(bits+L)) := by simp only [pow_add]; ring
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)
  have hM : M = ((2 : ℝ)^k)^2 * ((2 : ℝ)^L)^2 * 2^5 := by
    unfold M
    rw [pow_add, pow_add, Nat.mul_comm 2 k, Nat.mul_comm 2 L, pow_mul, pow_mul]
  have hend (n : ℝ) (hn : 0 ≤ n) (hnv : n ≤ (2 : ℝ)^L) :
      n * (2^k + 1/2^b) ≤ M := by
    rw [hM]
    simpa using stepScaleBound hu hv (le_refl (0 : ℝ)) (by positivity) hn hnv (by positivity) he
  have hwmax : (2 : ℝ)^L * a ≤ (2 : ℝ)^(-(bits : ℝ)) := by
    rw [ha, pow_add, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
    exact le_of_eq (by field_simp)
  refine ⟨hend _ (by positivity) hi', by simpa using hend 1 zero_le_one hv, ?_,
    ha0, hsmall, hstep, (mul_le_mul_of_nonneg_right hw' ha0).trans hwmax,
    (le_mul_of_one_le_left ha0 hv).trans hwmax⟩
  intro i
  rw [hM]
  exact stepScaleBound hu hv (by positivity) (hr' i) (by positivity) hi'
    (by dsimp [assignedDigitError]; positivity) ((hstep i).trans ha1)

end Q484.Tensor
