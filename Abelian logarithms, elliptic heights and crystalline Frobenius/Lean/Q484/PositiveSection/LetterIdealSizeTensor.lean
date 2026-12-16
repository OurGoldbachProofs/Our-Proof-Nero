import Q484.PositiveSection.LetterIdealSize
import Q484.Smooth.GlobalShiftJointField

namespace Q484.PositiveSection
open Q484.Smooth Q484.Compression Q484.Corners Q484.Scales Filter

private theorem pow_plus_one_le {B : ℝ} (hB : 1 ≤ B) (t : ℕ) :
    B^t + 1 ≤ (B+1)^(t+1) := by
  induction t with
  | zero => simpa using hB
  | succ t ih =>
    have hb : 0 ≤ B := zero_le_one.trans hB
    rw [pow_succ (B+1) (t+1), pow_succ B t]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ih (by positivity))
    nlinarith [pow_nonneg hb t]

theorem letterIdealSizeBudget {m d₀ t : ℕ} {R B : ℝ} (hd : 4 ≤ d₀)
    (hr : 5 ≤ R) (ht : t ≤ ⌈R⌉₊^2) (hb : 1 ≤ B)
    (h : B + 1 ≤ (2 : ℝ)^((m : ℝ)*R^(d₀-4))) :
    B^t + 1 ≤ (2 : ℝ)^((m : ℝ)*R^(d₀-1)) := by
  have hr₀ : 0 ≤ R := by linarith
  have hc : (⌈R⌉₊ : ℝ) ≤ 2*R := by linarith [Nat.ceil_lt_add_one hr₀]
  have ht' : (t:ℝ) ≤ (⌈R⌉₊ : ℝ)^2 := by exact_mod_cast ht
  have he : ((t+1 : ℕ) : ℝ) ≤ R^3 := by
    push_cast
    have h₂ := ht'.trans (pow_le_pow_left₀ (by positivity) hc 2)
    nlinarith [mul_le_mul_of_nonneg_right hr (sq_nonneg R)]
  refine (pow_plus_one_le hb t).trans ((pow_le_pow_left₀ (by linarith : 0 ≤ B+1) h _).trans ?_)
  rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  rw [show d₀-1 = d₀-4+3 by omega, pow_add, ← mul_assoc]
  exact mul_le_mul_of_nonneg_left he (by positivity)

theorem letterIdealSizeTensor (Λ T : Type) [DecidableEq Λ] [DecidableEq T]
    {R G : Type} [Fintype R] {d J : ℕ}
    (Z : R → Matrix (JetIndex d J × G) (JetIndex d J × G) ℂ)
    {B : ℝ} (hb : 0 ≤ B) (h : ∀ r i j, ‖Z r i j‖ ≤ B) :
    ∀ i j, ‖globalBlocks (fun _ : Λ => globalShiftJointField T Z) i j‖ ≤ B ^ Fintype.card R := by
  rintro ⟨l,x⟩ ⟨k,y⟩
  by_cases he : l = k
  · subst k
    have hx := globalShiftJointField_bound T Z (RingHom.id ℂ) (fun _ => B)
      (fun _ => hb) h x y
    simpa [globalBlocks, Matrix.blockDiagonal_apply] using hx
  · simp [globalBlocks, Matrix.blockDiagonal_apply, he, pow_nonneg hb]

theorem letterIdealSizeJoint (Λ T : Type) [DecidableEq Λ] [DecidableEq T]
    {R G : Type} [Fintype R] [DecidableEq R] [Fintype G] [DecidableEq G] {d J : ℕ}
    (Z : R → Matrix (JetIndex d J × G) (JetIndex d J × G) ℂ)
    {B : ℝ} (hb : 0 ≤ B) (h : ∀ r i j, ‖Z r i j‖ ≤ B) :
    ∀ i j, ‖globalBlocks (fun _ : Λ => globalShiftJoint T Z) i j‖ ≤ B ^ Fintype.card R := by
  have he : globalShiftJointField T Z = globalShiftJoint T Z := by
    simpa using globalShiftJointField_map T Z (RingHom.id ℂ)
  rw [← he]
  exact letterIdealSizeTensor Λ T Z hb h

end Q484.PositiveSection
