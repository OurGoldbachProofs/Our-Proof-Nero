import Q484.OnePlaceFull.Size

namespace Q484.CompareFull
open Q484.Criterion Q484.OnePlaceFull Q484.Scales Real Filter
open scoped Classical

/-- A fixed complex embedding of the base field gives the same set of
receiving embeddings for every sample and every finite place. -/
theorem receiveWeight (L : Type) [Field L] [NumberField L] [Algebra L ℂ]
    (imag : L) (himag : imag^2 = -1)
    {M : ℕ → ℕ} (hm : Tendsto M atTop atTop)
    {ηWeight : ℝ} (hηWeight : 0 < ηWeight) :
    ∀ᶠ j in atTop, ∀ (K : Type) [Field K] [NumberField K] [Algebra L K] [FiniteDimensional L K],
    ∃ reps : Finset (K →ₐ[ℚ] ℂ),
      (∀ σ, σ ∈ reps ↔ ∃ φ : K →ₐ[L] ℂ, φ.restrictScalars ℚ = σ) ∧
      (∀ σ ∈ reps, ∀ x : L, σ (algebraMap L K x) = algebraMap L ℂ x) ∧
      (∀ σ ∈ reps, conjEmbedding σ ∉ reps) ∧
      smoothR (M j) ^ (-ηWeight) * (Module.finrank ℚ K : ℝ) ≤ 2 * (reps.card : ℝ) := by
  have hx : star (algebraMap L ℂ imag) ≠ algebraMap L ℂ imag := by
    have h : algebraMap L ℂ imag ^ 2 = Complex.I ^ 2 := by
      rw [← map_pow, himag, map_neg, map_one, Complex.I_sq]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with h | h <;>
      rw [h] <;> intro he <;> have := congrArg Complex.im he <;> norm_num at this
  filter_upwards [((tendsto_rpow_atTop hηWeight).comp (smooth_top.comp hm)).eventually
    (eventually_ge_atTop (Module.finrank ℚ L : ℝ))] with j hj
  intro K _ _ _ _
  refine ⟨fixedSet L K, ?_, ?_, fixed_weight imag hx ?_⟩
  · intro σ
    simp only [fixedSet, Finset.mem_image, Finset.mem_univ, true_and]
  · intro σ hσ x
    obtain ⟨φ,_,rfl⟩ := Finset.mem_image.mp hσ
    exact φ.commutes x
  · have hr : 0 < smoothR (M j) := smoothR_pos _
    have hpow : 0 < smoothR (M j) ^ ηWeight := Real.rpow_pos_of_pos hr _
    change (Module.finrank ℚ L : ℝ) ≤ smoothR (M j) ^ ηWeight at hj
    rw [Real.rpow_neg hr.le, inv_mul_le_iff₀ hpow]
    linarith

#print axioms receiveWeight
end Q484.CompareFull
