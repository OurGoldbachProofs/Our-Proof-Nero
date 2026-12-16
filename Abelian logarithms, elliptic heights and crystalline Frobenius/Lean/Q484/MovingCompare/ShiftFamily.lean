import Q484.MovingCompare.ShiftInput
import Q484.MovingCompare.BudgetFamily
import Q484.MovingCompare.BudgetInput
import Q484.MovingCompare.DigitFamily
import Q484.MovingCompare.DigitInput
import Q484.MovingCompare.RawFamily
import Q484.MovingCompare.RawAssemble
import Q484.MovingCompare.JetFamily
import Q484.MovingCompare.CostField
import Q484.MovingCompare.Family
namespace Q484.MovingCompare
open Q484.Scales Finset Filter
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000 in
theorem comparison_from_shifts {Γ : Type} (P : Q484.Spectral.PlanarInput Γ) {F : Type} [Field F] [NumberField F]
    {K : ℕ → Type} [∀ n, Field (K n)] [∀ n, NumberField (K n)]
    [∀ n, Algebra F (K n)] [∀ n, IsScalarTower ℚ F (K n)]
    [∀ n, FiniteDimensional F (K n)] [∀ n, IsGalois F (K n)]
    [∀ n, Fintype (K n ≃ₐ[F] K n)]
    {d k : ℕ} (m : ℕ → ℕ) (D : ℕ → ℕ) (η : ℝ) (direction : Fin d → ℂ)
    (S : ∀ n, AddSubgroup ((Fin k → Fin d) → ZMod (m n ^ k)))
    (g : ∀ n, (K n ≃ₐ[F] K n) → (Matrix (Fin d) (Fin d) (ZMod (m n ^ k)))ˣ)
    (hη : 0 < η) (hd : 0 < d) (hk : 0 < k) (scale : PaperScale m D) (C : ℝ) (hC : 0 < C) (degree : ℕ)
    (h : ∀ᶠ n in atTop,
      let event := boxed (m := m n) (S n) (g n) direction (D n) η
      (badSet event).Nonempty →
      Nonempty (ShiftInput event (auxU k (m n)) (m n) degree ((m n : ℝ) * smoothR (m n)^C)
        (precision (exponent d k) (m n) (D n)))) :
    ∀ᶠ n in atTop,
      ((univ.filter (fun γ : K n ≃ₐ[F] K n =>
        γ ≠ 1 ∧ moving (m := m n) (S n) (g n) direction (D n) η γ)).card : ℝ) <
        (D n : ℝ) ^ (-exponent d k) * (Module.finrank ℚ (K n) : ℝ) := by
  apply comparison_from_budget P m D η direction S g hη hd hk scale C hC degree
  filter_upwards [h] with n hn
  intro event he
  let v := Classical.choice (hn he)
  exact v.budget

end
end Q484.MovingCompare



