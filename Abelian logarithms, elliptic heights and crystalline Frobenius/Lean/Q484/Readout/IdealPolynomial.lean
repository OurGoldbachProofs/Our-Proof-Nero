import Q484.Readout.IdealFlow
import Q484.Readout.Word

namespace Q484.Readout
open Q484.Smooth MvPolynomial
open scoped NumberField

variable {K R F σ : Type} [Field K] [CommRing R] [Algebra K R] [Field F] [NumberField F]
  (X : σ → R) (ev : R →+* F) (I A : Ideal (𝓞 F))

private theorem idealFlow_wordProduct {n : ℕ} (w : Fin n → σ) :
    IdealFlow (K := K) X ev I (∏ i, X (w i)) (I ^ n) := by
  induction n with
  | zero =>
    simpa only [Fin.prod_univ_zero, pow_zero, map_one] using
      (IdealFlow.scalar (X := X) (ev := ev) (I := I) (1 : K) (J := 1)
        (by intro a _; exact ⟨a, by simp⟩))
  | succ n ih =>
    rw [Fin.prod_univ_succ, pow_succ']
    exact IdealFlow.mul (.gen _) (ih (fun i => w i.succ))

theorem idealFlow_aeval (P : MvPolynomial σ K) (d : ℕ) (hd : P.totalDegree ≤ d)
    (hc : ∀ m ∈ P.support, IdealClears A (ev (algebraMap K R (P.coeff m)))) :
    IdealFlow (K := K) X ev I (aeval X P) (I ^ d * A) := by
  classical

  have hterm (m : σ →₀ ℕ) (hm : m ∈ P.support) :
      IdealFlow (K := K) X ev I (aeval X (monomial m (P.coeff m))) (I ^ d * A) := by
    obtain ⟨w,hw⟩ := exists_monomial_word m rfl
    rw [aeval_monomial, hw R X, mul_comm (algebraMap K R (P.coeff m))]
    have hdeg : m.degree ≤ d := (le_totalDegree hm).trans hd
    exact ((idealFlow_wordProduct (K := K) X ev I w).mul (.scalar _ (hc m hm))).restrict
      (Ideal.mul_mono (Ideal.pow_le_pow_right hdeg) le_rfl)
  have hsum (s : Finset (σ →₀ ℕ)) (hs : s ⊆ P.support) :
      IdealFlow (K := K) X ev I (∑ m ∈ s, aeval X (monomial m (P.coeff m))) (I ^ d * A) := by
    induction s using Finset.induction_on with
    | empty =>
      simpa only [Finset.sum_empty, map_zero] using
        (IdealFlow.scalar (X := X) (ev := ev) (I := I) (0 : K) (J := I ^ d * A)
          (by intro a _; exact ⟨0, by simp⟩))
    | @insert m s hm ih =>
      rw [Finset.sum_insert hm]
      exact (hterm m (hs (Finset.mem_insert_self _ _))).add
        (ih (fun j hj => hs (Finset.mem_insert_of_mem hj)))
  have he : aeval X P = ∑ m ∈ P.support, aeval X (monomial m (P.coeff m)) := by
    conv_lhs => rw [P.as_sum, map_sum]
  rw [he]
  exact hsum _ (Finset.Subset.refl _)

theorem idealFlow_generator_deriv (D : Derivation K R R) (j : σ)
    (P : MvPolynomial σ K) (hP : aeval X P = D (X j)) (d : ℕ) (hd : P.totalDegree ≤ d+1)
    (hc : ∀ m ∈ P.support, IdealClears A (ev (algebraMap K R (P.coeff m)))) :
    IdealFlow (K := K) X ev I (D (X j)) (I * (I ^ d * A)) := by
  rw [← hP, ← mul_assoc, ← pow_succ']
  exact idealFlow_aeval X ev I A P _ hd hc

end Q484.Readout
