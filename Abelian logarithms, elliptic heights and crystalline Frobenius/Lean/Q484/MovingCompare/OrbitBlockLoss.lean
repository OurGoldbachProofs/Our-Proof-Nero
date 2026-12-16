import Q484.MovingCompare.OrbitLetterLoss

namespace Q484.MovingCompare

set_option maxHeartbeats 1000000 in
theorem orbit_block_loss {dimH wave matrixSize W U : ℝ} (bits : ℕ)
    (hw : 1 ≤ W) (hu : 1 ≤ U) (hd : 0 ≤ dimH) (hwave : 0 ≤ wave)
    (hm : 0 ≤ matrixSize) (hd' : dimH ≤ 2^W) (hwave' : wave ≤ 2^W)
    (hm' : matrixSize ≤ 2^W) :
    ∃ blockSize blockCost E : ℝ, 1 ≤ blockSize ∧
      (∀ n : ℕ, (n:ℝ) ≤ U → (dimH * matrixSize)^n ≤ blockSize) ∧
      wave * ((1 + 2 / (2 : ℝ)^bits) * (dimH * 2 * blockSize)) ≤ blockCost ∧
      0 ≤ blockCost ∧ blockCost * blockSize ≤ E ∧ 0 ≤ E ∧ E ≤ 2^(10*U*W) := by
  have hw0 : 0 ≤ W := by linarith
  have hu0 : 0 ≤ U := by linarith
  have hwu := le_mul_of_one_le_left hw0 hu
  have ht : (2:ℝ) ≤ (2:ℝ)^(1:ℝ) := by norm_num
  have hbits : 1 + 2 / (2:ℝ)^bits ≤ (2:ℝ)^(2:ℝ) := by
    have hb : 2 / (2:ℝ)^bits ≤ 2 :=
      div_le_self (by norm_num) (one_le_pow₀ (by norm_num))
    norm_num
    linarith
  refine ⟨2^(2*U*W), 2^(W+(2+(W+1+2*U*W))), 2^(10*U*W),
    Real.one_le_rpow (by norm_num) (by positivity), orbit_power hd hm hd' hm' hw,
    ?_, by positivity, ?_, by positivity, le_rfl⟩
  · exact orbit_mul (by positivity) hwave'
      (orbit_mul (by positivity) hbits (orbit_mul (by positivity)
        (orbit_mul (by norm_num) hd' ht) (le_refl ((2:ℝ)^(2*U*W)))))
  · rw [← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)

end Q484.MovingCompare
