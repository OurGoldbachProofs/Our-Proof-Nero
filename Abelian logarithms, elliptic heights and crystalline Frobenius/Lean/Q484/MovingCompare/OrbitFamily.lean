import Q484.Division.Disc
import Q484.MovingCompare.StreamFamily
import Q484.MovingCompare.OrbitStream
import Q484.MovingCompare.ArithmeticFamily
namespace Q484.MovingCompare
open Q484.Scales Finset Filter
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000 in
theorem comparison_from_orbit {Γ : Type} (P : Q484.Spectral.PlanarInput Γ) {F : Type} [Field F] [NumberField F]
    {K : ℕ → Type} [∀ n, Field (K n)] [∀ n, NumberField (K n)]
    [∀ n, Algebra F (K n)] [∀ n, IsScalarTower ℚ F (K n)]
    [∀ n, FiniteDimensional F (K n)] [∀ n, IsGalois F (K n)]
    [∀ n, Fintype (K n ≃ₐ[F] K n)]
    {d k : ℕ} (m : ℕ → ℕ) (D : ℕ → ℕ) (η : ℝ) (direction : Fin d → ℂ)
    (S : ∀ n, AddSubgroup ((Fin k → Fin d) → ZMod (m n ^ k)))
    (g : ∀ n, (K n ≃ₐ[F] K n) → (Matrix (Fin d) (Fin d) (ZMod (m n ^ k)))ˣ)
    (hη : 0 < η) (hd : 0 < d) (hk : 0 < k) (scale : PaperScale m D) (C : ℝ) (hC : 0 < C) (degree : ℕ)
    (fw : ∀ n, Q484.Local.complexBallApproximation (K n))
    (h : ∀ᶠ n in atTop,
      let event := boxed (m := m n) (S n) (g n) direction (D n) η
      (badSet event).Nonempty →
      Nonempty (OrbitStream event (auxU k (m n)) (m n) degree ((m n : ℝ) * smoothR (m n)^C)
        (smoothR (m n)) (precision (exponent d k) (m n) (D n)))) :
    ∀ᶠ n in atTop,
      ((univ.filter (fun γ : K n ≃ₐ[F] K n =>
        γ ≠ 1 ∧ moving (m := m n) (S n) (g n) direction (D n) η γ)).card : ℝ) <
        (D n : ℝ) ^ (-exponent d k) * (Module.finrank ℚ (K n) : ℝ) := by
  apply comparison_from_stream P m D η direction S g hη hd hk scale (C+1) (by positivity) degree fw
  filter_upwards [h] with n hn
  intro event he
  obtain ⟨v⟩ := hn he
  rw [Real.rpow_add (smoothR_pos _),Real.rpow_one,← mul_assoc]
  exact v.stream

end
end Q484.MovingCompare
