import Mathlib

namespace Q484.Katz

theorem finite_units {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p) :
    ‖(12 : PadicComplex p)‖ = 1 ∧ ‖(216 : PadicComplex p)‖ = 1 ∧
      ‖(4 : PadicComplex p)‖ = 1 := by
  have small (n : ℕ) (hn : 0 < n) (hlt : n < p) : ‖(n : PadicComplex p)‖ = 1 := by
    rw [← map_natCast (algebraMap ℚ_[p] (PadicComplex p)) n, norm_algebraMap']
    exact Padic.norm_natCast_eq_one_iff.mpr
      ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr (fun h => hlt.not_ge (Nat.le_of_dvd hn h)))
  have h2 : ‖(2 : PadicComplex p)‖ = 1 := by
    simpa using small 2 (by decide) (by omega)
  have h3 : ‖(3 : PadicComplex p)‖ = 1 := by
    simpa using small 3 (by decide) (by omega)
  refine ⟨?_, ?_, by simpa using small 4 (by decide) (by omega)⟩
  · rw [show (12 : PadicComplex p) = 2 ^ 2 * 3 by norm_num,
      norm_mul, norm_pow, h2, h3, one_pow, one_mul]
  · rw [show (216 : PadicComplex p) = (2 * 3) ^ 3 by norm_num,
      norm_pow, norm_mul, h2, h3, one_mul, one_pow]

end Q484.Katz
