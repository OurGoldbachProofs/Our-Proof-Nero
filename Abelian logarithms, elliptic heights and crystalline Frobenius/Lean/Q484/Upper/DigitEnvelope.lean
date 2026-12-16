import Mathlib

namespace Q484.Upper

/-- Each digit costs at most floor(U/2) bits for the matrix index, W bits
for the factor bound and one bit for the number of telescoping terms. -/
theorem digitAmplification {d k n U : ℕ} {B W : ℝ}
    (hd : d ≤ 2^(U/2)) (hk : k ≤ n) (hb : 1 ≤ B) (hB : B ≤ (2 : ℝ)^W) :
    (d : ℝ)^k * ((k+1 : ℕ) : ℝ) * B^k ≤
      (2 : ℝ)^((((U/2 : ℕ) : ℝ) + 1 + W) * (n : ℝ)) := by
  have h₁ : (d : ℝ)^k ≤ ((2 : ℝ)^(U/2))^n := by
    exact (pow_le_pow_left₀ (Nat.cast_nonneg d)
      (show (d : ℝ) ≤ (2 : ℝ)^(U/2) by exact_mod_cast hd) k).trans
      (pow_le_pow_right₀ (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)) hk)
  have h₂ : ((k+1 : ℕ) : ℝ) ≤ (2 : ℝ)^n := by
    have hn : k+1 ≤ 2^n := (Nat.succ_le_succ hk).trans (Nat.lt_two_pow_self (n := n))
    exact_mod_cast hn
  have h₃ : B^k ≤ ((2 : ℝ)^W)^n :=
    (pow_le_pow_right₀ hb hk).trans (pow_le_pow_left₀ (zero_le_one.trans hb) hB _)
  have two : (0 : ℝ) < 2 := by norm_num
  rw [Real.rpow_mul_natCast two.le, Real.rpow_add two, Real.rpow_add two,
    Real.rpow_natCast, Real.rpow_one, mul_pow, mul_pow]
  exact mul_le_mul (mul_le_mul h₁ h₂ (by positivity) (by positivity)) h₃
    (pow_nonneg (zero_le_one.trans hb) _) (by positivity)

variable {Λ Ξ X : Type*} [Fintype X]

/-- The common digit budget supplies the entry error and its subsequent
absorption in the full chain with the same choice of δ. -/
theorem digitEnvelope (digit : Λ → List Ξ) {U n : ℕ} {B W α : ℝ}
    (prec loss : ℝ) (hd : Fintype.card X ≤ 2^(U/2))
    (hn : ∀ l, (digit l).length ≤ n) (hb : 1 ≤ B) (hB : B ≤ (2 : ℝ)^W)
    (ha : α ≤ (2 : ℝ)^(-prec - loss - (((U/2 : ℕ) : ℝ) + 1 + W) * (n : ℝ))) :
    let δ := (2 : ℝ)^(-prec - loss)
    0 ≤ δ ∧
    (∀ l, (Fintype.card X : ℝ)^(digit l).length * ((digit l).length + 1 : ℕ) *
      B^(digit l).length * α ≤ δ) ∧
    δ * (2 : ℝ)^loss ≤ (2 : ℝ)^(-prec) := by
  intro δ
  have two : (0 : ℝ) < 2 := by norm_num
  refine ⟨by unfold δ; positivity, ?_, ?_⟩
  · intro l
    have h₀ := zero_le_one.trans hb
    have h := digitAmplification hd (hn l) hb hB
    have hα : 0 ≤ (2 : ℝ)^(-prec - loss - (((U/2 : ℕ) : ℝ) + 1 + W) * (n : ℝ)) :=
      (Real.rpow_pos_of_pos two _).le
    refine (mul_le_mul_of_nonneg_left ha (by positivity)).trans
      ((mul_le_mul_of_nonneg_right h hα).trans ?_)
    unfold δ
    rw [← Real.rpow_add two]
    exact le_of_eq (congrArg (fun x : ℝ => (2 : ℝ)^x) (by ring))
  · unfold δ
    rw [← Real.rpow_add two, sub_add_cancel]

end Q484.Upper
