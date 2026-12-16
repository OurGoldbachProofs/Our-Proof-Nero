import Q484.Upper.NodeSelections

namespace Q484.Upper
open Q484.Compression
open scoped Classical

private theorem properPower (b g k : ℕ) :
    (b*g+1)^k ≤ (b*g)^k + (g+1)^k * ((1+b)^k - b^k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h : b^k ≤ (1+b)^k := Nat.pow_le_pow_left (by omega) _
    have h' : (b*g)^k ≤ (g+1)^k * b^k := by
      rw [← mul_pow]
      exact Nat.pow_le_pow_left (by nlinarith) _
    have h'' : (b*g+1) ≤ (g+1)*b+1 := by nlinarith
    have sub : (1+b)^(k+1) - b^(k+1) = (1+b)^k + ((1+b)^k - b^k)*b := by
      rw [pow_succ, pow_succ, Nat.sub_mul]
      have := Nat.mul_le_mul_right b h
      rw [mul_add, mul_one]
      omega
    rw [sub, pow_succ, pow_succ, pow_succ]
    refine (Nat.mul_le_mul_right _ ih).trans ?_
    have h₁ := Nat.mul_le_mul_left ((g+1)^k * ((1+b)^k - b^k)) h''
    have h₂ : (g+1)^k * ((1+b)^k - b^k) + (g+1)^k * b^k = (g+1)^k * (1+b)^k := by
      rw [← mul_add, Nat.sub_add_cancel h]
    have h₃ := Nat.zero_le ((g+1)^k * (1+b)^k * g)
    nlinarith only [h₁, h₂, h₃, h']
theorem properSelectionCard (α β γ : Type) [Fintype α] [Fintype β] [Fintype γ]  :
    Fintype.card ↥((fullSelectionIndices α (β × γ))ᶜ) ≤
      (Fintype.card γ + 1)^Fintype.card α * ((1 + Fintype.card β)^Fintype.card α - Fintype.card β^Fintype.card α) := by
  have h := selectionCardBound α (β × γ)
  rw [Fintype.card_prod] at h
  rw [Fintype.card_coe, Finset.card_compl, card_fullSelectionIndices,
    Fintype.card_prod]
  have hp := h.trans (properPower _ _ _)
  omega

end Q484.Upper

