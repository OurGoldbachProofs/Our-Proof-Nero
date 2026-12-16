import Q484.Readout.RowRadiusCost

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
namespace Q484.AddChange
open Q484.Geometry Q484.Readout
noncomputable section

def letterArchCost (D J bits n card m₀ : ℕ) (B δ₀ r M₁ : ℝ) : ℝ :=
  Real.log (1 + ((D : ℝ) + 1) ^ card * (B * Real.exp δ₀ + 2 / (2 : ℝ)^bits)) +
    D * (Real.log 2 + n * Real.log 2) +
    J * (Real.log (1 / r) + Real.log (2 * M₁) + m₀ * Real.log 2)

theorem letterArchCost_nonneg (D J bits n card m₀ : ℕ) (B δ₀ r M₁ : ℝ)
    (hB : 0 ≤ B) (hr : 0 < r) (hr' : r ≤ 1) (hM : 1 ≤ M₁) :
    0 ≤ letterArchCost D J bits n card m₀ B δ₀ r M₁ := by
  have h2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hm : 0 ≤ Real.log (2 * M₁) := Real.log_nonneg (by linarith)
  have hr0 : 0 ≤ Real.log (1 / r) :=
    Real.log_nonneg ((le_div_iff₀ hr).mpr (by simpa using hr'))
  unfold letterArchCost
  refine add_nonneg (add_nonneg (Real.log_nonneg (le_add_of_nonneg_right ?_)) ?_) ?_ <;>
    positivity

private theorem letterArch_scalar (D J bits n card m₀ : ℕ) {B δ₀ r M₁ A h s u : ℝ}
    (hh : 0 < h) (hs : 0 < s) (hheight : h ≤ 2 * Real.exp A)
    (hrad : Real.log (1 / s) ≤ Real.log (1 / r) + Real.log (2 * M₁) + m₀ * Real.log h)
    (hB : 0 ≤ B) (hu : u ≤ δ₀) :
    (((D : ℝ) + 1) ^ card * (B * Real.exp u + 2 / (2 : ℝ)^bits)) *
        ((h * 2 ^ n)^D / s ^ J) ≤
      Real.exp (letterArchCost D J bits n card m₀ B δ₀ r M₁ +
        ((D : ℝ) + J * m₀) * A) := by
  have hl : Real.log h ≤ Real.log 2 + A := by
    simpa only [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (Real.exp_pos A).ne',
      Real.log_exp] using Real.log_le_log hh hheight
  have hp : ((D : ℝ) + 1) ^ card * (B * Real.exp u + 2 / (2 : ℝ)^bits) ≤
      1 + ((D : ℝ) + 1) ^ card * (B * Real.exp δ₀ + 2 / (2 : ℝ)^bits) := by
    refine le_trans ?_ (le_add_of_nonneg_left zero_le_one)
    gcongr
  refine le_trans (mul_le_mul_of_nonneg_right hp (by positivity)) ?_
  have he : (h * 2 ^ n)^D / s ^ J = (h * 2 ^ n)^D * (1 / s) ^ J := by rw [div_pow, one_pow, mul_one_div]
  rw [he]
  apply (Real.log_le_iff_le_exp (by positivity)).mp
  rw [Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
    Real.log_mul hh.ne' (by positivity), Real.log_pow]
  unfold letterArchCost
  linarith only [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) D),
    mul_le_mul_of_nonneg_left hrad (Nat.cast_nonneg (α := ℝ) J),
    mul_le_mul_of_nonneg_left hl (show 0 ≤ (J : ℝ) * m₀ by positivity)]

variable {K L : Type} [Field K] [Field L] [Algebra K L]
    {V : AbelianVariety K} {E : VectorExtension V} {ρ : Type} [Fintype ρ]
    {n N : ℕ} [NeZero N] {base : fieldSource K ⟶ E.total} (C : RegularChart E.total base ρ)
    (Q : fieldRows E.total L) (label : (Fin n → ZMod N) →+ fieldRows E.total L)
    (x : FullGrid (Fin n) N) (ψ : L →+* ℂ)

theorem letterArch (D J bits m₀ : ℕ) {B δ₀ r M₁ A : ℝ} {δ : ℂ}
    (_hA : 0 ≤ A) (hheight : rowHeight C Q label x ψ ≤ 2 * Real.exp A)
    (hr : 0 < r) (hr' : r ≤ 1) (hM : 1 ≤ M₁) (hB : 0 ≤ B) (hδ : ‖δ‖ ≤ δ₀) :
    (((D : ℝ) + 1) ^ Fintype.card (Unit ⊕ (Option (Fin n) × ρ)) *
      (B * Real.exp ‖δ‖ + 2 / (2 : ℝ)^bits)) *
        ((rowHeight C Q label x ψ * 2 ^ n)^D / rowGridRadius C Q label x ψ r M₁ m₀ ^ J) ≤
    Real.exp (letterArchCost D J bits n (Fintype.card (Unit ⊕ (Option (Fin n) × ρ)))
      m₀ B δ₀ r M₁ + ((D : ℝ) + J * m₀) * A) :=
  letterArch_scalar D J bits n _ m₀
    (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2) (two_le_rowHeight C Q label x ψ))
    (rowGridRadius_pos C Q label x ψ r M₁ m₀ hr hM) hheight
    (rowGridRadius_log_cost C Q label x ψ r M₁ m₀ hr hr' hM) hB hδ

end
end Q484.AddChange
