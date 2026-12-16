import Q484.Spectral.TensorError

namespace Q484.Spectral

variable {ι : Type*} [Fintype ι]

private theorem power_error_step (T Z : ι → ℂ) (n : ℕ) :
    arrayNorm (arrayPower T (n+1) - arrayPower Z (n+1)) ≤
      arrayNorm (T - Z) * arrayNorm T ^ n +
        arrayNorm Z * arrayNorm (arrayPower T n - arrayPower Z n) := by
  let e : (ι × (Fin n → ι)) ≃ (Fin (n+1) → ι) :=
    Fin.consEquiv (fun _ : Fin (n+1) => ι)
  have split : (arrayPower T (n+1) - arrayPower Z (n+1)) ∘ e =
      arrayTensor (T - Z) (arrayPower T n) +
        arrayTensor Z (arrayPower T n - arrayPower Z n) := by
    funext p
    obtain ⟨i, x⟩ := p
    change arrayPower T (n+1) (Fin.cons i x) - arrayPower Z (n+1) (Fin.cons i x) = _
    simp only [arrayPower, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
      Pi.add_apply, arrayTensor, Pi.sub_apply]
    ring
  rw [← arrayNorm_comp_equiv e, split]
  refine (arrayNorm_add_le _ _).trans ?_
  rw [arrayNorm_tensor, arrayNorm_tensor, arrayNorm_power]

/-- Frobenius error of tensor powers, including the zeroth power. -/
theorem arrayNorm_power_sub (T Z : ι → ℂ) (t : ℕ) :
    arrayNorm (arrayPower T t - arrayPower Z t) ≤
      (t : ℝ) * max (arrayNorm T) (arrayNorm Z) ^ (t - 1) * arrayNorm (T - Z) := by
  have hn (A : ι → ℂ) : 0 ≤ arrayNorm A := Real.sqrt_nonneg _
  let M := max (arrayNorm T) (arrayNorm Z)
  have ht : arrayNorm T ≤ M := le_max_left _ _
  have hz : arrayNorm Z ≤ M := le_max_right _ _
  have hm : 0 ≤ M := (hn T).trans ht
  induction t with
  | zero =>
    have eq : arrayPower T 0 = arrayPower Z 0 := by ext; simp [arrayPower]
    rw [eq, sub_self]
    simp [arrayNorm, arraySq]
  | succ n ih =>
    refine (power_error_step T Z n).trans ?_
    have first := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hn T) ht n) (hn (T - Z))
    have second := mul_le_mul_of_nonneg_left ih (hn Z)
    refine (add_le_add first second).trans ?_
    change arrayNorm (T - Z) * M ^ n +
      arrayNorm Z * ((n : ℝ) * M ^ (n - 1) * arrayNorm (T - Z)) ≤
        ((n + 1 : ℕ) : ℝ) * M ^ n * arrayNorm (T - Z)
    refine (add_le_add_right (mul_le_mul_of_nonneg_right hz
      (mul_nonneg (mul_nonneg (Nat.cast_nonneg n) (pow_nonneg hm _)) (hn (T - Z)))) _).trans ?_
    cases n with
    | zero => simp
    | succ n =>
      rw [Nat.succ_sub_one, pow_succ M n]
      push_cast
      exact le_of_eq (by ring)

end Q484.Spectral
