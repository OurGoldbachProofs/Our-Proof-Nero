import Q473Plus.ExponentialBlock
import Q473Plus.Surface.WeightedError
namespace Q473Plus
open Exact.Words Surface Matrix
variable {p n t : ℕ} [Fact p.Prime]
def signedWeight : Fin n ⊕ Fin n → ℤ := Sum.elim (fun i => i.val) (fun i => -(i.val : ℤ))

theorem signed_bound (i : Fin n ⊕ Fin n) : -(n : ℤ) ≤ signedWeight i ∧ signedWeight i ≤ n := by
  cases i <;> simp [signedWeight] <;> omega

theorem cost_shift (i j k : Fin n) : cost t i j ≤ cost t i k + 1 := by
  apply (cost_le t i j _).mpr
  have h := (cost_le t i k _).mp le_rfl
  rw [Nat.add_mul,one_mul]
  omega

theorem cost_product {Z : Matrix (Fin n) (Fin n) ℤ_[p]}
    (hz : Z ∈ weightSL (p : ℤ_[p]) n t) (X Y : Matrix (Fin n) (Fin n) ℤ_[p])
    (i j : Fin n) :
    (p : ℤ_[p])^(cost t i j) ∣ (Z * (1 + p • X)) i j ∧
    (p : ℤ_[p])^(cost t j i) ∣ ((-Z.transpose) * (1 + p • Y)) i j := by
  rw [mul_add,mul_one,mul_add,mul_one]
  simp only [Matrix.add_apply,Matrix.mul_apply,Matrix.smul_apply,Matrix.neg_apply,
    Matrix.transpose_apply,← Nat.cast_smul_eq_nsmul ℤ_[p],smul_eq_mul]
  constructor
  · refine dvd_add (hz.2 i j) (Finset.dvd_sum fun k _ => ?_)
    apply dvd_trans (pow_dvd_pow _ (cost_shift i j k))
    rw [pow_succ,← mul_assoc]
    exact dvd_mul_of_dvd_left (mul_dvd_mul (hz.2 i k) (dvd_refl _)) _
  · refine dvd_add (dvd_neg.mpr (hz.2 j i)) (Finset.dvd_sum fun k _ => ?_)
    have h : cost t j i ≤ cost t k i + 1 := by
      apply (cost_le t j i _).mpr
      have a := (cost_le t k i _).mp le_rfl
      rw [Nat.add_mul,one_mul]
      omega
    apply dvd_trans (pow_dvd_pow _ h)
    rw [pow_succ,← mul_assoc]
    exact dvd_mul_of_dvd_left (mul_dvd_mul (dvd_neg.mpr (hz.2 k i)) (dvd_refl _)) _

theorem cost_blocks (hn : 0 < n) {M N : Matrix (Fin n) (Fin n) ℤ_[p]}
    (hd : ∀ i j, (p : ℤ_[p])^(cost t i j) ∣ M i j ∧
      (p : ℤ_[p])^(cost t j i) ∣ N i j) :
    Matrix.fromBlocks M 0 0 N ∈ weightedError p n signedWeight t := by
  apply (weightedError_mem hn).mpr
  have h (i j : Fin n) : (t : ℤ) ≤ (n : ℤ) * (cost t i j : ℤ) + j.val - i.val := by
    have a := (cost_le t i j _).mp le_rfl
    rw [mul_comm (n : ℤ),← Nat.cast_mul]
    omega
  rintro (i|i) (j|j)
  · exact ⟨_,h i j,(hd i j).1⟩
  · exact ⟨cost t i j + 3,by simp [signedWeight,mul_add]; have := h i j; omega,dvd_zero _⟩
  · exact ⟨cost t i j + 3,by simp [signedWeight,mul_add]; have := h i j; omega,dvd_zero _⟩
  · exact ⟨cost t j i,by simp [signedWeight]; have := h j i; omega,(hd i j).2⟩
end Q473Plus

