import Mathlib

noncomputable section
namespace Q484.Compression

/-! Section 2, lines 683–700. Store a truncated series by its coefficients
below m. The phase is the exponent of the character at the chosen point. -/

variable {m : ℕ}

def taylorMode (m : ℕ) (phase node : ℂ) (i : Fin m) : ℂ :=
  Complex.exp phase * (node ^ i.val / (i.val.factorial : ℂ))

def truncatedProduct (x y : Fin m → ℂ) (i : Fin m) : ℂ :=
  ∑ k ∈ Finset.range (i.val + 1),
    if h : k < m then
      x ⟨k, h⟩ * y ⟨i.val - k, lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩
    else 0

theorem taylorCoefficient_add (x y : ℂ) (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1),
      x ^ k / (k.factorial : ℂ) * (y ^ (n-k) / ((n-k).factorial : ℂ))) =
      (x + y) ^ n / (n.factorial : ℂ) := by
  rw [add_pow, Finset.sum_div]
  refine Finset.sum_congr rfl ?_
  intro k hk
  have hkn : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  have hfac : (n.factorial : ℂ) =
      (n.choose k : ℂ) * (k.factorial : ℂ) * ((n-k).factorial : ℂ) := by
    exact_mod_cast (Nat.choose_mul_factorial_mul_factorial hkn).symm
  have hk0 : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hd0 : ((n-k).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hn0 : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [div_mul_div_comm, div_eq_div_iff (mul_ne_zero hk0 hd0) hn0, hfac]
  ring

theorem truncatedProduct_translate (offset phase shift node delta : ℂ) :
    truncatedProduct (taylorMode m phase node) (taylorMode m (offset + shift) delta) =
      Complex.exp offset • taylorMode m (phase + shift) (node + delta) := by
  funext i
  rw [Pi.smul_apply, smul_eq_mul, taylorMode, ← taylorCoefficient_add,
    Finset.mul_sum, Finset.mul_sum, truncatedProduct]
  refine Finset.sum_congr rfl ?_
  intro k hk
  have hkm : k < m := lt_of_le_of_lt
    (Nat.le_of_lt_succ (Finset.mem_range.mp hk)) i.isLt
  rw [dif_pos hkm]
  simp only [taylorMode, Complex.exp_add]
  ring

end Q484.Compression
