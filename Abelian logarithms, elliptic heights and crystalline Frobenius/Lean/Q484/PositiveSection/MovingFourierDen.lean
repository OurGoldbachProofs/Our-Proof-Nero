import Q484.Smooth.JetFourierDen

namespace Q484.PositiveSection
open Q484.Smooth
open scoped NumberField

theorem movingFourierDen {G C K A J Y V : Type*} [Group G] [Fintype G] [Fintype C]
    [Field K] [NumberField K] [DecidableEq A] [DecidableEq J] [Fintype A] [Fintype J]
    (χ : C → G →* Kˣ) (μ : A → C → K)
    (hμ : ∀ a b, ∃ n : ℕ, n ≠ 0 ∧ μ a b ^ n = 1)
    (P : Matrix ((A × G) × J) Y (MvPolynomial V K)) (D : ℕ)
    (hP : ∀ i j a, (D : K) * (P i j).coeff a ∈ (integralClosure ℤ K).toSubring)
    (i : (A × G) × J) (j : Y) (a : V →₀ ℕ) :
    IdealClears (Ideal.span {((Fintype.card G * D : ℕ) : 𝓞 K)})
      ((((finiteJetK J (fun t => jetFourierPhase χ (μ t))).map
        (MvPolynomial.C : K →+* MvPolynomial V K) * P :
          Matrix ((A × G) × J) Y (MvPolynomial V K)) i j).coeff a) := by
  apply idealClears_natCast
  rw [Nat.cast_mul, Matrix.mul_apply, MvPolynomial.coeff_sum, Finset.mul_sum]
  let O := (integralClosure ℤ K).toSubring
  apply O.sum_mem
  intro k _
  rw [Matrix.map_apply, MvPolynomial.coeff_C_mul, mul_mul_mul_comm]
  exact O.mul_mem (finiteJetK_den χ μ hμ i k) (hP k j a)

end Q484.PositiveSection
