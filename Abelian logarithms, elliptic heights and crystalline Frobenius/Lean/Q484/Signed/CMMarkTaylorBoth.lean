import Q484.Signed.CMMarkTaylorTail

namespace Q484.Signed
open Filter

variable {F K : Type*} [Field F] [NumberField F] (p : ℕ) [Fact p.Prime]
    [NormedField K] [CharZero K] [NormedAlgebra ℚ_[p] K] [CompleteSpace K] [IsUltrametricDist K]
    (σ : F →+* K) (d : ℕ → F) (y : F) (z : K) (k : ℕ)
    {A B R : ℝ}

theorem cm_mark_taylor_both (L : ℕ)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hR : 0 ≤ R)
    (hd : ∀ n, ‖σ (d n)‖ ≤ A * B^n) (hy : ‖σ y‖ * B * (p : ℝ) * R ≤ 1)
    (hz : ‖z‖ ≤ R / 2) :
    let a := ∑' h : ℕ, σ (cmMarkTaylorCoeff d y k h) * z^h
    let b := ∑ h : Fin (L+1), σ (cmMarkTaylorCoeff d y k h.val) * z^h.val
    ‖a‖ ≤ A * (B * (p : ℝ))^k ∧ ‖b‖ ≤ A * (B * (p : ℝ))^k ∧
      ‖a - b‖ ≤ A * (B * (p : ℝ))^k * (1/2 : ℝ)^(L+1) := by
  intro a b
  have e : ‖a - b‖ ≤ A * (B * (p : ℝ))^k * (1/2 : ℝ)^(L+1) :=
    cm_mark_taylor_tail p σ d y z k L hA hB hR hd hy hz
  have h : ‖b‖ ≤ A * (B * (p : ℝ))^k := by
    exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity)
      (fun j _ => (cm_mark_taylor_layer p σ d y z k j.val hA hB hR hd hy hz).trans
        (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))))
  refine ⟨?_,h,e⟩
  have ha := (IsUltrametricDist.norm_add_le_max (a-b) b).trans
    (max_le (e.trans (mul_le_of_le_one_right (by positivity)
      (pow_le_one₀ (by norm_num) (by norm_num)))) h)
  rwa [sub_add_cancel] at ha

end Q484.Signed
