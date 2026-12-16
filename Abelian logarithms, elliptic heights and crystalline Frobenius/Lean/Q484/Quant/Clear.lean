import Q484.Quant.Height
import Q484.Quant.Support

namespace Q484.Quant
open MvPolynomial

def normHeightExponent (n r d : ℕ) : ℕ :=
  ((r + 1) ^ n + d * ((r + 1) ^ n + 1)) * d

private theorem count_le_pow {H : ℝ} (hH : 2 ≤ H) (n : ℕ) :
    (n : ℝ) ≤ H ^ n := by
  have h1 : 1 ≤ H := by linarith
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, pow_succ]
    calc
      _ ≤ H ^ n + H ^ n := add_le_add ih (one_le_pow₀ h1)
      _ = H ^ n * 2 := (mul_two _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hH (zero_le_one.trans (one_le_pow₀ h1))

theorem clearForNorm {ι K : Type*} [Fintype ι] [Field K] [CharZero K]
    (f : MvPolynomial ι K) {r d : ℕ} {H : ℝ} (hf : f ≠ 0)
    (hr : f.totalDegree ≤ r) (hH : 2 ≤ H)
    (hw : ∀ m ∈ f.support, WeilHeightLE (f.coeff m) H d) :
    ∃ D : ℕ, D ≠ 0 ∧ C (D : K) * f ≠ 0 ∧ (C (D : K) * f).totalDegree ≤ r ∧
      (∀ m, IsIntegral ℤ ((C (D : K) * f).coeff m)) ∧
      ∀ {J : Type*} [Fintype J] (σ : J → K →+* ℂ), Fintype.card J ≤ d →
        ∀ m, ‖(∏ j, MvPolynomial.map (σ j) (C (D : K) * f)).coeff m‖ ≤
          H ^ normHeightExponent (Fintype.card ι) r d := by
  classical
  have h1 : 1 ≤ H := by linarith
  have h0 : 0 ≤ H := zero_le_one.trans h1
  obtain ⟨D, hD, hb, hi⟩ := commonDenominator f (H ^ d) (pow_nonneg h0 _)
    (fun m hm => (weilHeightBounds h1 (hw m hm)).1)
  refine ⟨D, hD, mul_ne_zero (by simp [hD]) hf, ?_, hi, ?_⟩
  · exact (totalDegree_mul _ _).trans (by rw [totalDegree_C, zero_add]; exact hr)
  intro J inst σ hj m
  refine (conjugateProductBound f σ Finset.univ D _ (pow_nonneg h0 d) hb
    (fun j n hn => (weilHeightBounds h1 (hw n hn)).2 (σ j)) m).trans ?_
  rw [Finset.card_univ]
  have hs := supportCardBound f hr
  calc
    _ ≤ (H ^ f.support.card * (H ^ d) ^ (f.support.card + 1)) ^ Fintype.card J :=
      pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_right (count_le_pow hH _) (by positivity)) _
    _ ≤ _ := by
      rw [← pow_mul, ← pow_add, ← pow_mul]
      exact pow_le_pow_right₀ h1 (Nat.mul_le_mul
        (Nat.add_le_add hs (Nat.mul_le_mul_left d (Nat.succ_le_succ hs))) hj)

end Q484.Quant
