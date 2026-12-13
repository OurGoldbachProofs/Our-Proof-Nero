import LebChebTrig
import LebChebTranslate
import LebChebNodePoly
import LebChebBound
open Real MeasureTheory Filter
open scoped Real BigOperators
noncomputable section
namespace Leb

theorem cheb_combine
    (node : ∀ {n : ℕ}, 1 ≤ n → integral (zeros n) =
      ∑ j : Fin n, sin (angle n j) / n * ∫ t in 0..π, |cos (n*t)| * (sin t / |cos t-cos (angle n j)|))
    (intR : ∀ (n : ℕ) (θ : ℝ), 0 < θ → θ < π →
      IntervalIntegrable (fun t => |cos (n*t)| * (sin t / |cos t-cos θ| - 1 / |t-θ|)) volume 0 π)
    (reg : ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ, 1 ≤ n → ∀ θ : ℝ, 0 < θ → θ < π →
      |(∫ t in 0..π, |cos (n*t)| * (sin t / |cos t-cos θ| - 1 / |t-θ|))+(2/π)*log (θ*(π-θ))| *sin θ ≤ B/n)
    (sing : ∃ A : ℝ, 0 ≤ A ∧ ∀ T : ℝ, 1 ≤ T →
      |(∫ u in 0..T, |sin u| / u) - (2/π * log T + π * constant / 4)| ≤ A/T) :
    ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, |integral (zeros n) - mainTerm n| ≤ C / n := by
  obtain ⟨A,ha,sa⟩ := sing
  obtain ⟨B,_,sb⟩ := reg
  obtain ⟨E,he,se⟩ := cheb_sine_bound
  refine ⟨B + 2*A + E * (4/π + |π * constant / 2|),?_⟩
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [node hn]
  refine cheb_sum_bound he hn _ ?_ (se n hn)
  intro j
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  obtain ⟨ht,hp,h1,h2⟩ := cheb_angle_bounds j
  rw [cheb_translate hn' ⟨ht,hp⟩ (cheb_cos_angle j) (intR n _ ht hp)]
  exact cheb_single_bound hn' ht hp ha (sa _ h1) (sa _ h2) (sb n hn _ ht hp)

#print axioms cheb_combine
end Leb
