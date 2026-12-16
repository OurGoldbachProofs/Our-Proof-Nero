import Q484.PositiveSection.MovingMaskCorr
import Q484.PositiveSection.MovingJointIdeal
import Q484.PositiveSection.LetterMixDen
import Q484.Smooth.Principal

namespace Q484.PositiveSection
open Q484.Local Q484.Smooth MvPolynomial
open scoped NumberField
set_option maxHeartbeats 1800000

theorem movingMaskJoint {K Ξ I V : Type*} [Field K] [NumberField K] [Fintype I]
    (mask : Ξ → Matrix I I (MvPolynomial V K)) (corr : Matrix I I K)
    (den : ℕ) (E : Ideal (𝓞 K)) (hden : 0 < den) (hE : E ≠ ⊥)
    (B H : ℝ) (d : ℕ)
    (hclear : ∀ l i j a, IdealClears (Ideal.span {(den : 𝓞 K)}) ((mask l i j).coeff a))
    (hmass : ∀ (τ : K →+* ℂ) l i j, simplexMass (MvPolynomial.map τ (mask l i j)) ≤ B)
    (hd : ∀ l i j, (mask l i j).totalDegree ≤ d)
    (hc : ∀ i j, IdealClears E (corr i j))
    (hh : ∀ (τ : K →+* ℂ) i j, ‖τ (corr i j)‖ ≤ H) :
    jointEnvelope (K := K) (fun z => ∃ l i j a,
      ((mask l * corr.map (C : K →+* MvPolynomial V K)) i j).coeff a = z)
      (Real.log den + normalizedLogNorm E + Real.log (max 1 (Fintype.card I * B * H))) ∧
    (∀ (τ : K →+* ℂ) l i j a,
      ‖τ (((mask l * corr.map (C : K →+* MvPolynomial V K)) i j).coeff a)‖ ≤
        Fintype.card I * B * H) ∧
    ∀ l i j, ((mask l * corr.map (C : K →+* MvPolynomial V K)) i j).totalDegree ≤ d := by
  classical
  have h (l : Ξ) := movingMaskCorr (mask l) corr (hclear l) (fun τ => hmass τ l) (hd l) hc hh
  refine ⟨?_,?_,fun l => (h l).2.2⟩
  · have hD : Ideal.span {(den : 𝓞 K)} ≠ ⊥ := natCast_span_ne_bot hden
    have hj := movingJointIdeal
      (fun t : Ξ × I × I =>
        (mask t.1 * corr.map (C : K →+* MvPolynomial V K)) t.2.1 t.2.2)
      (Ideal.span {(den : 𝓞 K)} * E) (mul_ne_zero hD hE) (Fintype.card I * B * H)
      (fun t => (h t.1).1 t.2.1 t.2.2) (fun τ t => (h t.1).2.1 τ t.2.1 t.2.2)
    rw [letterMixDenNorm hD hE, normalizedLogNorm_natCast] at hj
    simpa only [Prod.exists] using hj
  · intro τ l i j a
    have ha := simplexMass_partial (MvPolynomial.map τ
      ((mask l * corr.map (C : K →+* MvPolynomial V K)) i j)) {a}
    rw [Finset.sum_singleton, MvPolynomial.coeff_map] at ha
    exact ha.trans ((h l).2.1 τ i j)

#print axioms movingMaskJoint
end Q484.PositiveSection
