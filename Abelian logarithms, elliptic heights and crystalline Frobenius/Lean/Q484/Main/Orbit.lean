import Q484.Readout.TensorShear
import Q484.Criterion.StableCriterion

/-! Section 4. Realise the orbit on ordered tensor coordinates. The
normalised scalar and the matrix are held fixed across the whole grid. -/
namespace Q484.Main
open Q484.Readout Q484.Criterion MvPolynomial Matrix

variable {ι : Type} [Fintype ι] [DecidableEq ι]
abbrev Letter (ι : Type) := Unit ⊕ ι ⊕ (ι × ι)
abbrev PowerSpace (ι : Type) (k : ℕ) := (Fin k → Letter ι) → ℂ

noncomputable def sample (k : ℕ) (τ : ℂ) (U : Matrix ι ι ℂ) (z : ι → ℂ) :
    PowerSpace ι k :=
  pureCoordinates k (periodVector τ U z)

noncomputable def translate (k : ℕ) (τ : ℂ) (U : Matrix ι ι ℂ) (b z : ι → ℂ) :
    PowerSpace ι k →L[ℂ] PowerSpace ι k :=
  tensorShear k (τ⁻¹ • (U *ᵥ (b - z)))

theorem sample_eq_translate (k : ℕ) {τ : ℂ} (hτ : τ ≠ 0)
    (U : Matrix ι ι ℂ) (b z : ι → ℂ) :
    sample k τ U z = translate k τ U b z (sample k τ U b) := by
  unfold translate sample
  rw [tensorShear_pure, coordinateShear_periodVector τ hτ]

theorem sample_readout (f : MvPolynomial ι ℚ) (r : ℕ)
    (hr : f.totalDegree ≤ r) (τ : ℂ) (U : Matrix ι ι ℂ) :
    ∃ c : (Fin (Fintype.card ι * r) → Letter ι) → ℚ, ∀ z : ι → ℂ,
      continuousRationalFunctional ℂ c (sample _ τ U z) = U.det ^ r * aeval z f := by
  obtain ⟨c, hc⟩ := exists_continuous_rational_functional f r hr
  exact ⟨c, hc ℂ τ U⟩

private theorem leading_letter {σ : Type} (v : σ → ℂ) (s t : σ) (k : ℕ) :
    pureCoordinates (k+1) v (Fin.cons s (fun _ : Fin k => t)) = v s * v t ^ k := by
  simp only [pureCoordinates, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Obtain two independent samples without an abstract dimension assumption.
The all-first word is constant, while replacing its first letter detects
a chosen coordinate of the marked column. -/
theorem independent_samples {τ : ℂ} (hτ : τ ≠ 0) {U : Matrix ι ι ℂ}
    (hU : IsUnit U.det) {k : ℕ} {z z' : ι → ℂ} (hne : z ≠ z') :
    LinearIndependent ℂ ![sample (k+1) τ U z, sample (k+1) τ U z'] := by
  rw [Fintype.linearIndependent_iff]
  intro a ha
  rw [Fin.sum_univ_two] at ha
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at ha
  let letter : Letter ι := .inl ()
  have eq (s : Letter ι) :
      a 0 * periodVector τ U z s + a 1 * periodVector τ U z' s = 0 := by
    have h := congrFun ha (Fin.cons s (fun _ : Fin k => letter))
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, sample,
      leading_letter] at h
    have h1 : periodVector τ U z letter = τ := rfl
    have h2 : periodVector τ U z' letter = τ := rfl
    rw [h1, h2] at h
    apply mul_right_cancel₀ (pow_ne_zero k hτ)
    rw [add_mul, mul_assoc, mul_assoc, zero_mul]
    exact h
  have hs : a 0 + a 1 = 0 := by
    apply mul_right_cancel₀ hτ
    rw [add_mul, zero_mul]
    exact eq letter
  have hz : a 0 = 0 := by
    by_contra h
    apply hne
    apply periodVector_projective_injective (c := 1) hτ hU
    rw [one_smul]
    funext s
    apply mul_left_cancel₀ h
    have hh := eq s
    rw [show a 1 = -a 0 by linear_combination hs, neg_mul] at hh
    exact sub_eq_zero.mp (by rw [sub_eq_add_neg]; exact hh)
  have hz' : a 1 = 0 := by simpa [hz] using hs
  intro i
  fin_cases i
  · exact hz
  · exact hz'

end Q484.Main
