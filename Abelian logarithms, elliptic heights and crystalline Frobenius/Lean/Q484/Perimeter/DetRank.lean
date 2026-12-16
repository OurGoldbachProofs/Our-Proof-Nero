import Q484.Perimeter.DetBits
import Q484.Perimeter.DetUpper
import Q484.Perimeter.DetLower

namespace Q484.Perimeter
open Real

/-- Appendix B, final paragraph. The determinant sandwich and the explicit
logarithmic loss for a dyadic matrix at the two terminals. -/
theorem determinant_rank {E d B : ℕ} (hd : d = 2^E) (he : 0 < E)
    (C G L : Matrix (Fin d) (Fin d) ℝ) (decomp : 1 = C + G + L)
    (hC : ∀ i j, ∃ a : ℤ, (2:ℝ)^B * C i j = a)
    (hG : ∀ i j, ∃ a : ℤ, G i j = (2:ℝ)^(4*E) * a)
    (hL : ∀ i j, |L i j| ≤ 1/(2:ℝ)^(4*E)) :
    (1-L).det ≠ 0 ∧
    (2:ℝ)^(4*E*(d-C.rank)) / 2^(B*C.rank) ≤ |(1-L).det| ∧
    |(1-L).det| ≤ (1 + 1/(2:ℝ)^(3*E))^d ∧
    0 < C.rank ∧
    2 * (E:ℝ) - (2 + 2 * (log (1 + (B:ℝ)/E) / log 2)) ≤
      2 * (log (C.rank:ℝ) / log 2) := by
  obtain ⟨hne,hu⟩ := det_upper hd he L hL
  have h : 1 - L = C + G := sub_eq_iff_eq_add.mpr decomp
  have hlo := det_lower C G hC hG (by rw [← h]; exact hne)
  rw [← h] at hlo
  exact ⟨hne, (div_le_iff₀ (by positivity)).mpr hlo, hu,
    detRankBits hd he (hlo.trans (mul_le_mul_of_nonneg_right hu (by positivity)))⟩

end Q484.Perimeter

#print axioms Q484.Perimeter.det_upper_norm
#print axioms Q484.Perimeter.det_lower_integral
#print axioms Q484.Perimeter.determinant_rank
