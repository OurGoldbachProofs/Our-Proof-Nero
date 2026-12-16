import Q484.Criterion.SingleEmbedding

namespace Q484.ExtensionsFull
open Q484.Criterion Module
open scoped Classical

variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K]
  [Algebra F K] [FiniteDimensional F K] [Algebra F ℂ]

/-- Both representatives of each complex place are counted, even if
the extension of number fields is not normal. -/
theorem paired_count (i : F) (hi : i ^ 2 = -1) :
    (Finset.univ.filter (pairedProlongation (F := K) F)).card =
      2 * finrank F K := by
  have h := pairedProlongation_sum (F := K) i hi (fun _ => (1 : ℕ))
  simpa only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ,
    AlgHom.card, show (1 : ℕ) + 1 = 2 from rfl, Nat.mul_comm] using h

theorem paired_weight (i : F) (hi : i ^ 2 = -1) {threshold : ℝ}
    (h : threshold * (finrank ℚ F : ℝ) ≤ 2) :
    threshold * (finrank ℚ K : ℝ) ≤
      ((Finset.univ.filter (pairedProlongation (F := K) F)).card : ℝ) := by
  rw [paired_count i hi, ← finrank_mul_finrank ℚ F K, Nat.cast_mul, Nat.cast_mul,
    Nat.cast_ofNat, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _)

theorem fixedRepresentatives (x : F)
    (hx : star (algebraMap F ℂ x) ≠ algebraMap F ℂ x) {threshold : ℝ}
    (h : threshold * (finrank ℚ F : ℝ) ≤ 2) :
    let S := Finset.univ.image (fun φ : K →ₐ[F] ℂ => φ.restrictScalars ℚ)
    (∀ σ ∈ S, conjEmbedding σ ∉ S) ∧
      threshold * (finrank ℚ K : ℝ) ≤ 2 * (S.card : ℝ) := by
  intro S
  constructor
  · intro σ hσ hτ
    obtain ⟨φ,_,rfl⟩ := Finset.mem_image.mp hσ
    obtain ⟨ψ,_,he⟩ := Finset.mem_image.mp hτ
    have e := DFunLike.congr_fun he (algebraMap F K x)
    change ψ (algebraMap F K x) = star (φ (algebraMap F K x)) at e
    rw [ψ.commutes, φ.commutes] at e
    exact hx e.symm
  · have hinj : Function.Injective (fun φ : K →ₐ[F] ℂ => φ.restrictScalars ℚ) := by
      intro φ ψ e
      exact AlgHom.ext fun y => DFunLike.congr_fun e y
    unfold S
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, AlgHom.card,
      ← finrank_mul_finrank ℚ F K, Nat.cast_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _)

end Q484.ExtensionsFull
