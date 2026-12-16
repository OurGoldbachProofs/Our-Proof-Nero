import Q484.Smooth.GlobalLetterError

namespace Q484.Readout
open Q484.Scales Filter

theorem letterJetErrorPower {m D : ℕ → ℕ} (h : PaperScale m D) {α : ℝ} (ha : 0 ≤ α)
    (v d z : ℕ) (hd : 0 < α ∨ z - 45 + 49 ≤ d) :
    ∀ᶠ j in atTop,
      let R := smoothR (m j)
      let M := ⌈precision α (m j) (D j) * R ^ ((d+1:ℕ):ℝ)⌉₊
      ∀ J ≤ m j * ⌈R⌉₊^z, (1/2 : ℝ)^(M/2) / (1 / R^v)^J ≤ (1/2 : ℝ)^(M/4) := by
  filter_upwards [Q484.Smooth.globalLetterError h ha v d (z - 45) hd] with j hj
  intro R M J hJ
  exact hj J (hJ.trans (Nat.mul_le_mul_left _ (pow_le_pow_right₀
    (Nat.ceil_pos.mpr (smoothR_pos (m j))) (by omega))))

end Q484.Readout
