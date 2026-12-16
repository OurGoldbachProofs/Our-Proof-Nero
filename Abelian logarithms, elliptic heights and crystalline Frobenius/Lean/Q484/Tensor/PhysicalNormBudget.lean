import Q484.Upper.PowerApprox

namespace Q484.Tensor
open Q484.Upper

private theorem physicalCancel (a b : ℕ) :
    (2:ℝ)^b * (2:ℝ)^(-((a+b : ℕ):ℝ)) = (2:ℝ)^(-(a:ℝ)) := by
  rw [← Real.rpow_natCast, ← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
  push_cast
  congr 1
  ring

theorem physicalNormBudget (s d k L J prec : ℕ)
    (hcard : Fintype.card (Entry s d) ≤ 2^J) (hs : s+2 ≤ 2^L) :
    let M := (2:ℝ)^(2*k+2*L+5)
    let bits := prec+J+L+(2*k+2*L+5)*(s+1)
    let δ := (2:ℝ)^(-((prec:ℝ)+(J:ℝ)))
    0 ≤ δ ∧ ((s:ℝ)+2)*M^(s+1)*(2:ℝ)^(-(bits:ℝ)) ≤ δ ∧
      Real.sqrt (Fintype.card (Entry s d))*δ ≤ (2:ℝ)^(-(prec:ℝ)) := by
  intro M bits δ
  have hd : 0 ≤ δ := by unfold δ; positivity
  refine ⟨hd, ?_, ?_⟩
  · have h : (s:ℝ)+2 ≤ (2:ℝ)^L := by exact_mod_cast hs
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h
      (pow_nonneg (show 0 ≤ M by unfold M; positivity) _)) (by positivity)).trans_eq ?_
    unfold M bits δ
    rw [← pow_mul, ← pow_add, Nat.add_assoc (prec+J), physicalCancel, Nat.cast_add]
  · have hc : (Fintype.card (Entry s d) : ℝ) ≤ (2:ℝ)^J := by exact_mod_cast hcard
    have hj : (1:ℝ) ≤ (2:ℝ)^J := one_le_pow₀ (by norm_num)
    have hb : Real.sqrt (Fintype.card (Entry s d)) ≤ (2:ℝ)^J := by
      apply (Real.sqrt_le_iff).mpr
      refine ⟨by positivity, hc.trans ?_⟩
      rw [sq]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hj (by positivity : (0:ℝ) ≤ 2^J)
    refine (mul_le_mul_of_nonneg_right hb hd).trans_eq ?_
    simpa only [Nat.cast_add] using physicalCancel prec J

end Q484.Tensor
