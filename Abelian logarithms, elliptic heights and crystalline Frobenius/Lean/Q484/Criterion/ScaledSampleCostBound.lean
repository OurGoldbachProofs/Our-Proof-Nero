import Q484.Criterion.ScaledPowerSampleBound

namespace Q484.Criterion

open NumberField Module Q484.Readout Q484.Tensor Q484.Smooth

variable {U V F : Type} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]
  [Field F] [NumberField F] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The sample condition in assemble_path_lifts for the corrected tensor.
All embeddings enter the trace once. -/
theorem integralScaledPowerSampleBound {K : Type} [Field K] [NumberField K] [Algebra K F]
    [FiniteDimensional K F] [Algebra K ℂ] (i : K) (hi : i ^ 2 = -1) (q t : ℕ) (rings : Ideal (RingOfIntegers F) → Subring F)
    (ht : 0 < t) (a₀ : RingOfIntegers F) (M : Matrix U V F)
    (good : (F →ₐ[ℚ] ℂ) → Prop) [DecidablePred good]
    (hgood : ∀ φ : F →ₐ[K] ℂ, good (φ.restrictScalars ℚ))
    (hconj : ∀ σ, good σ → good (conjEmbedding σ))
    (P R B C D cost : ℝ) (hp : 0 < P) (hr : 2 ≤ R)
    (hsmall : R ^ (-C) * (finrank ℚ K : ℝ) < 2) (hcost : cost ≤ P * R ^ (B - 1))
    (incl : ∀ M : Ideal (RingOfIntegers F), M.IsMaximal → ∀ y : RingOfIntegers F,
      algebraMap (RingOfIntegers F) F y ∈ rings M)
    (cover : DiscCover F)
    (hsingle : ∀ h : ∃ j : U × V, M j.1 j.2 ≠ 0,
      Real.logb 2 (finrank ℚ F : ℝ) +
      Real.logb 2 |(NumberField.discr F : ℝ)| / (finrank ℚ F : ℝ) +
      q + t * (Real.logb 2 (FractionalIdeal.absNorm (shiftFraction 0 (fun j : U × V => M j.1 j.2) h) : ℝ) /
        (finrank ℚ F : ℝ)) ≤ cost)
    (coord : U → V → E →L[ℂ] ℂ) (hc : ∀ u v, ‖coord u v‖ ≤ 1)
    (X Y : (F →ₐ[ℚ] ℂ) → E)
    (site : ∀ (σ : F →ₐ[ℚ] ℂ) r c,
      σ ((algebraMap (RingOfIntegers F) F a₀ • M) r c) = coord r c (X σ))
    {δ : ℝ} (hd0 : 0 ≤ δ) (hd1 : δ ≤ 1)
    (he : ∀ i ∈ Finset.univ.filter good, ‖X i - Y i‖ ≤ δ)
    (bad : (∑ i ∈ Finset.univ.filter (fun j => ¬ good j),
      Real.sqrt (Fintype.card ((Fin t → U) × (Fin t → V))) * ‖X i‖ ^ t) ≤
      (2 : ℝ) ^ (P * R ^ (B - 1)))
    (budget : (∑ i ∈ Finset.univ.filter good,
      Real.sqrt (Fintype.card ((Fin t → U) × (Fin t → V))) *
        (t * δ * (‖X i‖ + 1) ^ t)) ≤
      (2 : ℝ) ^ (-(P * R ^ D) + 2 * P * R ^ (B - 1))) (b : F) :
    let A := (algebraMap (RingOfIntegers F) F a₀) ^ t • (fun j : (Fin t → U) × (Fin t → V) => pathTensor M j.1 j.2)
    ∃ a : F, a - b ∈ sampleShift q rings A ∧
      ‖rawVector a A - ∑ σ ∈ Finset.univ.filter good, σ a • sampleTensorFrob coord t (Y σ)‖ ≤
      (2 : ℝ) ^ (-(P * R ^ B) + P * R ^ (B - 1)) +
      (2 : ℝ) ^ (-(P * R ^ D) + P * R ^ (B + C + 2) + 2 * P * R ^ (B - 1)) ∧
      ∀ τ ∈ Finset.univ.filter good, ‖τ a‖ ≤ (2 : ℝ) ^ (P * R ^ (B + C + 2)) := by
  let d := algebraMap (RingOfIntegers F) F a₀
  refine scaledPowerSampleBound i hi q t rings ht d M good hgood hconj P R B C D cost
    hp hr hsmall hcost incl cover ?_ coord hc X Y site hd0 hd1 he bad budget b
  intro h
  let T := fun j : U × V => M j.1 j.2
  let S := fun j : U × V => (d • M) j.1 j.2
  have hn : ∃ j, T j ≠ 0 := by
    obtain ⟨j, hj⟩ := h
    refine ⟨j, fun hz => hj ?_⟩
    change M j.1 j.2 = 0 at hz
    rw [Matrix.smul_apply, smul_eq_mul, hz, mul_zero]
  have hle : shiftFraction 0 T hn ≤ shiftFraction 0 S h := by
    change shiftIdeal 0 T ≤ shiftIdeal 0 S
    intro z hz
    rw [mem_shiftIdeal] at hz ⊢
    intro j
    obtain ⟨y, hy⟩ := hz j
    refine ⟨a₀ * y, ?_⟩
    simp only [pow_zero, one_mul] at hy ⊢
    change z * (d * T j) = _
    rw [mul_left_comm, hy, map_mul]
  have habs : (FractionalIdeal.absNorm (shiftFraction 0 S h) : ℝ) ≤
      (FractionalIdeal.absNorm (shiftFraction 0 T hn) : ℝ) := by
    exact_mod_cast fractional_absNorm_antitone (shiftFraction_ne 0 T hn) hle
  have hpos : 0 < (FractionalIdeal.absNorm (shiftFraction 0 S h) : ℝ) := by
    exact_mod_cast (FractionalIdeal.absNorm_nonneg _).lt_of_ne
      (Ne.symm (mt FractionalIdeal.absNorm_eq_zero_iff.mp (shiftFraction_ne 0 S h)))
  apply le_trans _ (hsingle hn)
  exact add_le_add le_rfl
    (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right
        (Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hpos habs)
        (Nat.cast_nonneg _)) (Nat.cast_nonneg _))

end Q484.Criterion

