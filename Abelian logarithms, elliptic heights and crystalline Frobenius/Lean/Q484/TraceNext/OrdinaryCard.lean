import Q484.Smooth.SliceDimension

namespace Q484.TraceNext
open Q484.Smooth

theorem entryCard {m s H N U : ℕ} (hn : m*s ≤ U)
    (hd : Fintype.card (sliceData H m N s) ≤ 2^U) :
    (Fintype.card (sliceWords m s × sliceEndpoint H m N s × sliceEndpoint H m N s) : ℝ) ≤
      (2 : ℝ)^(5*U) := by
  have hw : Fintype.card (sliceWords m s) ≤ 2^U := by
    simpa [sliceWords, Fintype.card_fun] using
      (Nat.pow_le_pow_right (by decide : 0 < 2) hn)
  have he : Fintype.card (sliceEndpoint H m N s) ≤ 2^(U+U) := by
    unfold sliceEndpoint
    rw [Fintype.card_prod, pow_add]
    exact Nat.mul_le_mul hd hw
  have hc : Fintype.card (sliceWords m s × sliceEndpoint H m N s × sliceEndpoint H m N s)
      ≤ 2^(5*U) := by
    rw [Fintype.card_prod, Fintype.card_prod, show 5*U = U + ((U+U)+(U+U)) by omega,
      pow_add 2 U ((U+U)+(U+U)), pow_add 2 (U+U) (U+U)]
    exact Nat.mul_le_mul hw (Nat.mul_le_mul he he)
  exact_mod_cast hc

end Q484.TraceNext
