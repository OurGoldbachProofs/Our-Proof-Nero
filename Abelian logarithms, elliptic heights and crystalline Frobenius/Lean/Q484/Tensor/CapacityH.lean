import Q484.Scales.CoordinateSize
import Q484.Scales.PaperDefs

namespace Q484.Tensor
open Q484.Smooth Q484.Scales

theorem capacity_H {m₂ k₁ t rest H₁ c : ℕ} {W₂ : Type} [Fintype W₂]
    (idx : ((Fin k₁ → Fin (m₂^k₁)) × (W₂ × JetIndex t (jetOrder m₂))) ≃ Fin H₁)
    (ht : t ≤ rest)
    (hH : 0 < H₁) (hw : Fintype.card W₂ ≤ m₂^(c*rest))
    (hj : jetOrder m₂ + 1 ≤ m₂^2) :
    Real.log H₁ ≤ ((k₁*k₁+(c+2)*rest : ℕ) : ℝ) * Real.log m₂ := by
  have h : H₁ ≤ m₂^(k₁*k₁+(c+2)*rest) := by
    calc
      H₁ = (m₂^k₁)^k₁ * (Fintype.card W₂ * Fintype.card (JetIndex t (jetOrder m₂))) := by
        simpa only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin] using
          (Fintype.card_congr idx).symm
      _ ≤ (m₂^k₁)^k₁ * (m₂^(c*rest) * (m₂^2)^rest) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul hw ((coordinate_jet_bound _ _).trans
          ((Nat.pow_le_pow_left (Nat.le_of_succ_le hj) t).trans
            (Nat.pow_le_pow_right (by omega) ht))))
      _ = _ := by rw [Nat.add_mul, pow_add, pow_add, pow_mul m₂ k₁, pow_mul m₂ 2]
  rw [← Real.log_pow]
  apply Real.log_le_log (by positivity)
  exact_mod_cast h

end Q484.Tensor
