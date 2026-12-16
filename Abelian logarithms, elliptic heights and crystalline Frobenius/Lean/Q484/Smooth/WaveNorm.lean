import Q484.Smooth.WaveBasis

namespace Q484.Smooth

open Matrix Finset
open scoped ComplexConjugate

variable {N : ℕ} [NeZero N]

theorem waveMatrix_norm (i a : Fin N) : ‖waveMatrix N i a‖ = 1 :=
  bitCharacter_norm _ _

lemma waveNode_pow_N (a : Fin N) : waveNode a ^ N = 1 := by
  unfold waveNode bitCharacter
  rw [← Complex.exp_nat_mul]
  have hn : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  convert Complex.exp_int_mul_two_pi_mul_I (a.val : ℤ) using 2
  push_cast
  field_simp
  <;> ring

lemma waveNode_conj_mul (a : Fin N) : conj (waveNode a) * waveNode a = 1 := by
  have h : ‖waveNode a‖ = 1 := bitCharacter_norm _ _
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, h]
  norm_num

theorem waveMatrix_gram (N : ℕ) [NeZero N] :
    (waveMatrix N)ᴴ * waveMatrix N = (N : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) := by
  ext a b : 1
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  have he (i : Fin N) :
      (waveMatrix N)ᴴ a i * waveMatrix N i b =
        (conj (waveNode a) * waveNode b) ^ i.val := by
    rw [Matrix.conjTranspose_apply, waveMatrix_vandermonde,
      Matrix.transpose_apply, Matrix.transpose_apply, Matrix.vandermonde_apply,
      Matrix.vandermonde_apply, mul_pow, ← map_pow]
    rfl
  simp_rw [he]
  by_cases h : a = b
  · subst b
    simp [waveNode_conj_mul]
  rw [if_neg h, mul_zero, Fin.sum_univ_eq_sum_range
    (fun i => (conj (waveNode a) * waveNode b) ^ i) N]
  have hne : conj (waveNode a) * waveNode b ≠ 1 := by
    intro e
    have hn : conj (waveNode a) ≠ 0 := by
      intro hz
      have := waveNode_conj_mul a
      rw [hz, zero_mul] at this
      exact zero_ne_one this
    exact h (waveNode_injective (mul_left_cancel₀ hn ((waveNode_conj_mul a).trans e.symm)))
  refine (mul_eq_zero.mp (show
      (∑ i ∈ range N, (conj (waveNode a) * waveNode b) ^ i) *
        (conj (waveNode a) * waveNode b - 1) = 0 from ?_)).resolve_right (sub_ne_zero.mpr hne)
  rw [geom_sum_mul, mul_pow, ← map_pow, waveNode_pow_N, waveNode_pow_N, map_one]
  ring

theorem waveMatrix_inv (N : ℕ) [NeZero N] :
    (waveMatrix N)⁻¹ = (N : ℂ)⁻¹ • (waveMatrix N)ᴴ := by
  apply Matrix.inv_eq_left_inv
  rw [Matrix.smul_mul, waveMatrix_gram, inv_smul_smul₀ (by exact_mod_cast NeZero.ne N : (N : ℂ) ≠ 0)]

theorem waveMatrix_inv_norm (i a : Fin N) : ‖(waveMatrix N)⁻¹ i a‖ ≤ 1 := by
  rw [waveMatrix_inv, Matrix.smul_apply, norm_smul, Matrix.conjTranspose_apply,
    norm_star, waveMatrix_norm, mul_one, norm_inv, Complex.norm_natCast]
  exact inv_le_one_of_one_le₀ (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N))

end Q484.Smooth
