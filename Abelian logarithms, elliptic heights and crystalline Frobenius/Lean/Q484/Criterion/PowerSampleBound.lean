import Q484.Criterion.DiscSampleBound
import Q484.Readout.PowerDisc

namespace Q484.Criterion

open NumberField Module Q484.Readout

variable {U V F : Type} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]
  [Field F] [NumberField F] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The sample condition in assemble_path_lifts for the corrected tensor.
All embeddings enter the trace once. -/
theorem powerSampleBound {K : Type} [Field K] [NumberField K] [Algebra K F]
    [FiniteDimensional K F] [Algebra K ℂ] (i : K) (hi : i ^ 2 = -1) (q t : ℕ) (rings : Ideal (RingOfIntegers F) → Subring F)
    (ht : 0 < t) (T : U × V → F)
    (good : (F →ₐ[ℚ] ℂ) → Prop) [DecidablePred good]
    (hgood : ∀ φ : F →ₐ[K] ℂ, good (φ.restrictScalars ℚ))
    (hconj : ∀ σ, good σ → good (conjEmbedding σ))
    (P R B C D cost : ℝ) (hp : 0 < P) (hr : 2 ≤ R)
    (hsmall : R ^ (-C) * (finrank ℚ K : ℝ) < 2) (hcost : cost ≤ P * R ^ (B - 1))
    (incl : ∀ M : Ideal (RingOfIntegers F), M.IsMaximal → ∀ y : RingOfIntegers F,
      algebraMap (RingOfIntegers F) F y ∈ rings M)
    (cover : DiscCover F)
    (hsingle : ∀ h : ∃ j, T j ≠ 0,
      Real.logb 2 (finrank ℚ F : ℝ) +
      Real.logb 2 |(NumberField.discr F : ℝ)| / (finrank ℚ F : ℝ) +
      q + t * (Real.logb 2 (FractionalIdeal.absNorm (shiftFraction 0 T h) : ℝ) /
        (finrank ℚ F : ℝ)) ≤ cost)
    (coord : U → V → E →L[ℂ] ℂ) (hc : ∀ u v, ‖coord u v‖ ≤ 1)
    (X Y : (F →ₐ[ℚ] ℂ) → E)
    (site : ∀ (σ : F →ₐ[ℚ] ℂ) r c,
      σ (T (r,c)) = coord r c (X σ))
    {δ : ℝ} (hd0 : 0 ≤ δ) (hd1 : δ ≤ 1)
    (he : ∀ i ∈ Finset.univ.filter good, ‖X i - Y i‖ ≤ δ)
    (bad : (∑ i ∈ Finset.univ.filter (fun j => ¬ good j),
      Real.sqrt (Fintype.card ((Fin t → U) × (Fin t → V))) * ‖X i‖ ^ t) ≤
      (2 : ℝ) ^ (P * R ^ (B - 1)))
    (budget : (∑ i ∈ Finset.univ.filter good,
      Real.sqrt (Fintype.card ((Fin t → U) × (Fin t → V))) *
        (t * δ * (‖X i‖ + 1) ^ t)) ≤
      (2 : ℝ) ^ (-(P * R ^ D) + 2 * P * R ^ (B - 1))) (b : F) :
    let A := fun j : (Fin t → U) × (Fin t → V) => ∏ k, T (j.1 k, j.2 k)
    ∃ a : F, a - b ∈ sampleShift q rings A ∧
      ‖rawVector a A - ∑ σ ∈ Finset.univ.filter good, σ a • sampleTensorFrob coord t (Y σ)‖ ≤
      (2 : ℝ) ^ (-(P * R ^ B) + P * R ^ (B - 1)) +
      (2 : ℝ) ^ (-(P * R ^ D) + P * R ^ (B + C + 2) + 2 * P * R ^ (B - 1)) ∧
      ∀ τ ∈ Finset.univ.filter good, ‖τ a‖ ≤ (2 : ℝ) ^ (P * R ^ (B + C + 2)) := by
  intro A
  refine discSampleBound i hi q t rings A good hgood hconj P R B C D cost hp hr
    hsmall hcost incl cover ?_ coord hc X Y ?_ hd0 hd1 he bad budget b
  · intro ha
    have hn : ∃ j, T j ≠ 0 := by
      obtain ⟨j, hj⟩ := ha
      refine ⟨(j.1 ⟨0, ht⟩, j.2 ⟨0, ht⟩), fun hz => hj ?_⟩
      change (∏ k, T (j.1 k, j.2 k)) = 0
      apply Finset.prod_eq_zero (Finset.mem_univ (⟨0, ht⟩ : Fin t))
      exact hz
    exact (power_discCost q t T A (fun j k => (j.1 k, j.2 k))
      (fun _ => rfl) hn ha).trans (hsingle hn)
  · intro σ r c
    simp only [A, map_prod, site]

end Q484.Criterion

