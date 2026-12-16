import Q473Plus.Volume.Toric

open MvPolynomial
namespace Q473Plus.Volume.Cartier

variable {r k d : ℕ}

theorem monomial_compose (v : Fin r → Fin k → ℕ) (w : Fin k → Fin d → ℕ) :
    (toricMap w (X : Fin d → MvPolynomial (Fin d) ℂ) (fun _ => 1)).comp
      (toricMap v X (fun _ => 1)) =
      toricMap (fun i j => ∑ h, v i h * w h j) X (fun _ => 1) := by
  ext i : 1
  rw [AlgHom.comp_apply, toricMap_X, toricMap_X]
  simp only [toricCoordinates, one_mul, map_prod, map_pow, toricMap_X]
  have hp (h : Fin k) :
      (∏ j, (X j : MvPolynomial (Fin d) ℂ) ^ w h j) ^ v i h =
      ∏ j, (X j : MvPolynomial (Fin d) ℂ) ^ (w h j * v i h) := by
    rw [← Finset.prod_pow]
    exact Finset.prod_congr rfl fun j _ => (pow_mul _ _ _).symm
  simp_rw [hp]
  rw [Finset.prod_comm]
  apply Finset.prod_congr rfl
  intro j _
  rw [Finset.prod_pow_eq_pow_sum]
  exact congrArg (fun n : ℕ => (X j : MvPolynomial (Fin d) ℂ) ^ n)
    (Finset.sum_congr rfl fun h _ => Nat.mul_comm _ _)

end Q473Plus.Volume.Cartier
