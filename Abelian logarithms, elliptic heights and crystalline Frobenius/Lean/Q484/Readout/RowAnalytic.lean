import Q484.Readout.RowRadius
import Q484.Readout.RowFlowValue

namespace Q484.Readout

theorem rowAnalytic {L R : Type} [Field L] {n : ℕ}
    (ψ : L →+* ℂ) (D : Fin n → R → R) (ev : R → L) (s : R)
    {H B : ℝ} {a : ℕ} (hH : 1 ≤ H) (hB : 0 ≤ B)
    (hw : ∀ m (u : Fin m → Fin n), ‖ψ (ev (wordDeriv D u s))‖ ≤
      B ^ m * (m.factorial : ℝ) * H ^ (1 + a * m))
    (w : Fin n → ℂ) (hr : ‖w‖ ≤ 1 / (2 * ((1 + B * n) * H ^ a))) :
    ∃ z : ℂ, HasSum (fun k => ψ (algebraicJet D ev s k) * ∏ j, w j ^ k j) z ∧
      ‖z‖ ≤ H * 2 ^ n := by
  have hH' := zero_le_one.trans hH
  have h₁ : 1 ≤ (1 + B * n) * H ^ a :=
    one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right (by positivity)) (one_le_pow₀ hH)
  refine rowRadius _ (H := H) ?_ h₁ w hr
  intro k
  refine (rowFlowValue ψ D ev s hH hB hw k).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ _) hH')
  rw [mul_right_comm B, add_mul]
  exact le_add_of_nonneg_left (by positivity)

end Q484.Readout
