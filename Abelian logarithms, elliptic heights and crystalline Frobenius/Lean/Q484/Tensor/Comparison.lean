import Mathlib

namespace Q484.Tensor

open scoped BigOperators

-- Lines 825–832. The tower formula is supplied in cross-multiplied form.
theorem sample_weight_gt {V : Type*} (s : Finset V) (deg : V → ℝ)
    (d base localDeg δ : ℝ) (hd : 0 < d) (hbase : 0 < base)
    (htower : (∑ v ∈ s, deg v) * base = localDeg * d)
    (hsmall : δ * base < localDeg) :
    δ < ∑ v ∈ s, deg v / d := by
  rw [← Finset.sum_div, lt_div_iff₀ hd]
  apply (mul_lt_mul_iff_left₀ hbase).mp
  rw [htower, mul_right_comm]
  exact mul_lt_mul_of_pos_right hsmall hd

-- Lines 768–777. Apply this with the image weight from conjugate_weight.
theorem conjugate_count_lt {V G : Type*} (s : Finset G) (places : Finset V)
    (d δ : ℝ) (hd : 0 < d)
    (hweight : (∑ _v ∈ places, (2 : ℝ) / d) = (s.card : ℝ) * (2 / d))
    (htrace : (∑ _v ∈ places, (2 : ℝ) / d) < δ) :
    (s.card : ℝ) < δ * d := by
  rw [hweight, ← mul_div_assoc, div_lt_iff₀ hd] at htrace
  linarith [Nat.cast_nonneg (α := ℝ) s.card]

-- Lines 602–629. The losses below are measured in bits. The three
-- sources are distance, perturbation of the direction, and localization.
theorem compression_error (x y z loss precision : ℝ)
    (hx : x ≤ (2 : ℝ) ^ (-(precision + loss + 2)))
    (hy : y ≤ (2 : ℝ) ^ (-(precision + loss + 2)))
    (hz : z ≤ (2 : ℝ) ^ (-(precision + loss + 2))) :
    (x + y + z) * (2 : ℝ) ^ loss ≤ (2 : ℝ) ^ (-precision) := by
  have h : (0 : ℝ) < 2 := by norm_num
  have heq : (2 : ℝ) ^ (-(precision + loss + 2)) * (2 : ℝ) ^ loss * 4 =
      (2 : ℝ) ^ (-precision) := by
    rw [← Real.rpow_add h, show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num,
      ← Real.rpow_add h]
    congr 1
    ring
  rw [← heq, mul_right_comm _ _ (4 : ℝ)]
  apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg h.le _)
  linarith [Real.rpow_nonneg h.le (-(precision + loss + 2))]

-- Lines 798–807. Interpolation is exact before estimating the residual.
theorem interpolated_error {ι E : Type*} [NormedAddCommGroup E]
    {K : Type*} [SMul K E] (s : Finset ι) (c : ι → K) (sample : ι → E)
    (evaluated original : E) (ε : ℝ)
    (hi : evaluated = ∑ j ∈ s, c j • sample j)
    (herr : ‖evaluated - original‖ ≤ ε) :
    ‖original - ∑ j ∈ s, c j • sample j‖ ≤ ε := by
  rw [← hi, norm_sub_rev]
  exact herr

end Q484.Tensor
