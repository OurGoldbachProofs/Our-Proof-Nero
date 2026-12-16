import Q484.Compression.ChainBudget
import Q484.Smooth.RoundBudget

namespace Q484.Smooth
open Q484.Compression

theorem slice_fixed_budget {I E S W : Type*} [Fintype I] [DecidableEq I]
    [Fintype E] [Fintype W]
    (A B : S → Matrix I I ℂ) (word : W → List S)
    (out : Matrix E I ℂ) (input : Matrix I E ℂ) {R δ : ℝ} {U M P : ℕ}
    (h : ∀ s i j, entryApprox R δ (A s i j) (B s i j))
    (ho : ∀ i j, ‖out i j‖ ≤ R) (hi : ∀ i j, ‖input i j‖ ≤ R)
    (hd : Fintype.card I ≤ 2^U) (hn : ∀ w, (word w).length ≤ U)
    (hr : 0 ≤ R) (hR : R ≤ 2^M) (he : 0 ≤ δ) (hδ : δ ≤ 1 / 2^P)
    (x : W × E × E) :
    ‖slice A word out input x - slice B word out input x‖ ≤
      (2 : ℝ)^((U+M)+(U*U+U+M*U)) / 2^P := by
  refine (slice_error A B word out input R δ h ho hi he x).trans ?_
  have hfront : (Fintype.card I : ℝ) * R ≤ (2 : ℝ)^(U+M) := by
    rw [pow_add]
    exact mul_le_mul (by exact_mod_cast hd) hR hr (by positivity)
  rw [mul_assoc ((Fintype.card I : ℝ) * R), pow_add (2 : ℝ) (U+M),
    mul_div_assoc]
  exact mul_le_mul hfront (roundedChain_budget hd (hn x.1) hr hR hδ)
    (by positivity) (by positivity)

end Q484.Smooth
