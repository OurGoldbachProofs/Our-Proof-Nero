import Q484.Readout.GridTube

namespace Q484.Readout
open Matrix
noncomputable section

variable {I V : Type} [Fintype I] [DecidableEq I] [AddCommGroup V] [Module ℂ V]
  {N : ℕ} [NeZero N]

def gridCharacterResidue (a : ℤ) (m : Option I → I → ℤ) (x : FullGrid I N) : ZMod N :=
  (a : ZMod N) * x.1.val + (∑ i, (m none i : ZMod N) * x.2.1 i) +
    ∑ j, ∑ i, (m (some j) i : ZMod N) * x.2.2 j i

private theorem exp_reduce (n : ℤ) (v : ZMod N) (h : (n : ZMod N) = v) :
    Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) / N) =
    Complex.exp (2 * Real.pi * Complex.I * v.val / N) := by
  have hz : ((n - (v.val : ℤ) : ℤ) : ZMod N) = 0 := by
    rw [Int.cast_sub, Int.cast_natCast, ZMod.natCast_zmod_val, h, sub_self]
  obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).mp hz
  have hn : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  rw [sub_eq_iff_eq_add.mp hk, ← mul_one (Complex.exp (_ * (v.val : ℂ) / N)),
    ← Complex.exp_int_mul_two_pi_mul_I k, ← Complex.exp_add]
  congr 1
  push_cast
  field_simp
  <;> ring

variable (e : (I → ℂ) ≃ₗ[ℂ] V) (t : V ≃ₗ[ℂ] (I → ℂ)) (u : V)
    (H : Option I → (I → ℂ) →ₗ[ℂ] ℂ) (m : Option I → I → ℤ) (a : ℤ) (δ : ℂ)
    (hp : ∀ j y, H j (periodMatrix e t *ᵥ y) =
      2 * Real.pi * Complex.I * ∑ i, (m j i : ℂ) * y i)
    (hu : H none (t u) = 2 * Real.pi * Complex.I * a + δ)
    (x : FullGrid I N)

include hp hu in
set_option maxHeartbeats 900000 in
theorem gridLog_phase :
    (∏ j, Complex.exp (H j (gridLog e t u x j))) =
      Complex.exp (2 * Real.pi * Complex.I * (gridCharacterResidue a m x).val / N) *
      Complex.exp (x.1.val * δ / N) := by
  let n : ℤ := a * x.1.val + (∑ i, m none i * (x.2.1 i).val) +
    ∑ j, ∑ i, m (some j) i * (x.2.2 j i).val
  have hn : (n : ZMod N) = gridCharacterResidue a m x := by
    simp [n, gridCharacterResidue, ZMod.natCast_zmod_val]
  rw [← exp_reduce n _ hn, ← Complex.exp_add, ← Complex.exp_sum, Fintype.sum_option]
  congr 1
  simp only [gridLog, map_smul, map_add, hp, hu, smul_eq_mul, ← Finset.mul_sum]
  unfold n
  push_cast
  ring

include hp hu in
theorem gridLog_phase_cancel :
    Complex.exp (-(x.1.val : ℂ) * δ / N) *
      (∏ j, Complex.exp (H j (gridLog e t u x j))) =
      Complex.exp (2 * Real.pi * Complex.I * (gridCharacterResidue a m x).val / N) := by
  rw [gridLog_phase e t u H m a δ hp hu x, mul_left_comm, ← Complex.exp_add,
    neg_mul, neg_div, neg_add_cancel, Complex.exp_zero, mul_one]

end
end Q484.Readout
