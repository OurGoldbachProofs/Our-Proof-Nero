import Mathlib

namespace Q484.FourierCut

theorem radius_budget {η ρ : ℝ} {q L : ℕ} (hη : 0 < η)
    (hρ : 0 < ρ) (hq : 0 < q) (cut : 8 * ((q : ℝ) / ρ + 2 * q / η) ≤ L) :
    ∃ r : ℝ, 0 < r ∧ (q : ℝ) * r ≤ η / 2 ∧ 8 * ((q : ℝ) / ρ + 1 / r) ≤ L := by
  have hp : 0 < (q : ℝ) := by exact_mod_cast hq
  refine ⟨η / (2 * q), by positivity, ?_, ?_⟩
  · exact le_of_eq (by field_simp)
  · rwa [one_div, inv_div]

theorem common_radius_budget {η : ℝ} {q L : ℕ} (hη : 0 < η)
    (hq : 0 < q) (cut : 8 * (3 * (q : ℝ) / η) ≤ L) :
    ∃ r : ℝ, 0 < r ∧ (q : ℝ) * r ≤ η / 2 ∧ 8 * ((q : ℝ) / η + 1 / r) ≤ L := by
  apply radius_budget hη hη hq
  convert cut using 1
  ring

end Q484.FourierCut
