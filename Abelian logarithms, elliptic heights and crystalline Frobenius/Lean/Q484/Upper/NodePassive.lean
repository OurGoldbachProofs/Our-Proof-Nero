import Q484.Stopping.NodeSize

namespace Q484.Upper


theorem nodePassive {W₂ W₃ X Λ : Type} [Fintype W₂] [Fintype W₃] [Fintype X] [Fintype Λ]
    [Nonempty Λ] {m₂ modulus k₁ k₃ H₁ U : ℕ}
    {R₀ z₁ : ℝ} (hz₁' : 0 ≤ z₁)
    (hcard : Fintype.card W₃ * modulus ^ k₃ = Fintype.card W₂ * modulus ^ k₁)
    {J : Type} [Fintype J]
    (idx : ((Fin k₁ → Fin modulus) × (W₂ × J)) ≃ Fin H₁)
    (hH : 0 < H₁)
    (e₁ : X ≃ Fin H₁ × Λ)
    (hdim : Fintype.card X ≤ 2 ^ (U/2))
    (hum : U ≤ m₂) (hR : 1 ≤ R₀) :
    (Fintype.card W₃ : ℝ) ≤ (2:ℝ)^((m₂:ℝ)*R₀^z₁) := by
  have hidx := Fintype.card_congr idx
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin] at hidx
  rw [← mul_assoc, mul_comm (modulus ^ k₁), ← hcard, mul_assoc] at hidx
  have hpass : Fintype.card W₃ ≤ H₁ := by
    have ht := hH.trans_eq hidx.symm
    refine le_trans ?_ hidx.le
    apply Nat.le_mul_of_pos_right
    apply Nat.pos_of_ne_zero
    intro hzero
    rw [hzero, mul_zero] at ht
    exact (lt_irrefl _ ht)
  have htot : H₁ ≤ Fintype.card X := by
    rw [Fintype.card_congr e₁, Fintype.card_prod, Fintype.card_fin]
    exact Nat.le_mul_of_pos_right _ Fintype.card_pos
  have hw₃ : (Fintype.card W₃ : ℝ) ≤ (2:ℝ)^((m₂:ℝ)*R₀^z₁) := by
    have hsmall : Fintype.card W₃ ≤ 2 ^ (U/2) := hpass.trans (htot.trans hdim)
    have hpow' : (Fintype.card W₃ : ℝ) ≤ (2:ℝ)^(U/2 : ℕ) := by exact_mod_cast hsmall
    rw [← Real.rpow_natCast] at hpow'
    refine hpow'.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
    exact (Nat.cast_le.mpr ((Nat.div_le_self U 2).trans hum)).trans
      (le_mul_of_one_le_right (Nat.cast_nonneg _) (Real.one_le_rpow hR hz₁'))
  exact hw₃

end Q484.Upper

