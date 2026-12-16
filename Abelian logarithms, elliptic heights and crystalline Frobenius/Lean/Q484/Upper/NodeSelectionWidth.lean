import Q484.Upper.NodeSelections

namespace Q484.Upper
open Q484.Compression
open scoped Classical

theorem nodeSelectionWidth (γ W W₂ : Type) [Fintype γ] [Fintype W] [Fintype W₂]
    (k b k₁ k₃ m c₀ c : ℕ) [NeZero (m^k₁)] (hm : 1 ≤ m)
    (hw : Fintype.card W ≤ m^(c₀*(1+b)^k))
    (hc : k₁*(Fintype.card γ+1)^k + c₀ + k₁*k₃ ≤ c) :
    let W₃ := (↥((fullSelectionIndices (Fin k) (Fin b × γ))ᶜ) → ZMod (m^k₁)) × W
    Fintype.card W₃ * (m^k₁)^k₃ = Fintype.card W₂ * (m^k₁)^k₁ →
    Fintype.card W₂ ≤ m^(c*(1+b)^k) := by
  intro W₃ eq
  let n := Fintype.card ↥((fullSelectionIndices (Fin k) (Fin b × γ))ᶜ)
  have hn : n ≤ (Fintype.card γ+1)^k * (1+b)^k := by
    have h := selectionCardBound (Fin k) (Fin b × γ)
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at h
    unfold n
    refine (Fintype.card_le_of_injective Subtype.val Subtype.val_injective).trans (h.trans ?_)
    rw [← mul_pow]
    exact Nat.pow_le_pow_left (by nlinarith) _
  have h₃ : Fintype.card W₃ = (m^k₁)^n * Fintype.card W := by
    unfold W₃ n
    rw [Fintype.card_prod, Fintype.card_fun, ZMod.card]
  have h₂ : Fintype.card W₂ ≤ Fintype.card W₃ * (m^k₁)^k₃ := by
    rw [eq]
    exact Nat.le_mul_of_pos_right _ (pow_pos (pow_pos hm _) _)
  rw [h₃] at h₂
  refine h₂.trans ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hw)).trans ?_)
  rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
  apply Nat.pow_le_pow_right hm
  have h₀ : 1 ≤ (1+b)^k := one_le_pow₀ (by omega)
  refine le_trans ?_ (Nat.mul_le_mul_right ((1+b)^k) hc)
  rw [add_mul, add_mul, mul_assoc k₁]
  exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left k₁ hn) _)
    (Nat.le_mul_of_pos_right _ h₀)

end Q484.Upper
