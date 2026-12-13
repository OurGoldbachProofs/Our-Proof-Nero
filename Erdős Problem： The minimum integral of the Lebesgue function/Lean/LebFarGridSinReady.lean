import LebFarGridSin
import LebChebSingFourier
namespace Leb
theorem grid_sin (n : ℕ) (hn : 2 ≤ n) :
    ∃ α : Type, ∃ _ : Fintype α, ∃ k : α → ℤ, ∃ c : α → ℂ,
      (∀ i, |k i| ≤ (n:ℤ)) ∧ ∀ s : ℝ,
        ‖(∑ i, c i * Complex.exp ((k i:ℂ) * s * Complex.I)) - ((|Real.sin s|:ℝ):ℂ)‖ ≤ 4/n :=
  grid_sin_of_series sin_abs_series n hn
#print axioms grid_sin
end Leb
