import Q484.Readout.DirectionalJet

namespace Q484.Readout
open MvPolynomial

variable {ρ K R : Type*} [Fintype ρ] [Field K] [CommRing R] [Algebra K R]
    {n k : ℕ}

theorem flowLift_step (x : ρ → R) (D : Derivation K R R) (P : ρ → MvPolynomial ρ K)
    (h : ∀ j, D (x j) = aeval x (P j)) (p : MvPolynomial ρ K) :
    D (aeval x p) = aeval x (∑ j, P j * pderiv j p) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => simp [Derivation.map_algebraMap]
  | add p q hp hq =>
    simp only [map_add, mul_add, Finset.sum_add_distrib, hp, hq]
  | mul_X p i hp =>
    have he : (∑ j, P j * pderiv j (p * X i)) =
        p * P i + X i * (∑ j, P j * pderiv j p) := by
      simp only [Derivation.leibniz, smul_eq_mul, mul_add, Finset.sum_add_distrib]
      rw [Finset.sum_eq_single i, pderiv_X_self, mul_one, Finset.mul_sum]
      · congr 1
        · exact mul_comm _ _
        · apply Finset.sum_congr rfl
          intro j _
          exact mul_left_comm _ _ _
      · intro j _ hj
        rw [pderiv_X_of_ne (Ne.symm hj), mul_zero, mul_zero]
      · simp
    simp only [he, map_mul, aeval_X, D.leibniz, hp, h, map_add, smul_eq_mul]

theorem flowLift_word (x : ρ → R) (D : Fin n → Derivation K R R)
    (P : Fin n → ρ → MvPolynomial ρ K)
    (h : ∀ i j, D i (x j) = aeval x (P i j)) (a : Fin k → Fin n)
    (p : MvPolynomial ρ K) :
    wordDeriv (fun i => D i) a (aeval x p) =
      aeval x (wordDeriv (fun i q => ∑ j, P i j * pderiv j q) a p) := by
  induction k generalizing p with
  | zero => rfl
  | succ k ih =>
    rw [wordDeriv, wordDeriv, flowLift_step x (D (a 0)) (P (a 0)) (h (a 0))]
    exact ih _ _

end Q484.Readout

