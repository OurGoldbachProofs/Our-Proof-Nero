import Q484.Readout.DiscCover
import Q484.Criterion.SelectSampleBound
import Q484.Criterion.FullWeight
import Q484.Criterion.RawSelection
import Q484.Criterion.TwoRadii
import Q484.Criterion.SelectCorrected
import Q484.Criterion.SampleDenominator

namespace Q484.Criterion

open NumberField Module Q484.Readout

variable {U V F : Type} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]
  [Field F] [NumberField F] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The sample condition in assemble_path_lifts for the corrected tensor.
All embeddings enter the trace once. -/
theorem discSampleBound {K : Type} [Field K] [NumberField K] [Algebra K F]
    [FiniteDimensional K F] [Algebra K ℂ] (i : K) (hi : i ^ 2 = -1) (q t : ℕ) (rings : Ideal (RingOfIntegers F) → Subring F)
    (A : ((Fin t → U) × (Fin t → V)) → F)
    (good : (F →ₐ[ℚ] ℂ) → Prop) [DecidablePred good]
    (hgood : ∀ φ : F →ₐ[K] ℂ, good (φ.restrictScalars ℚ))
    (hconj : ∀ σ, good σ → good (conjEmbedding σ))
    (P R B C D cost : ℝ) (hp : 0 < P) (hr : 2 ≤ R)
    (hsmall : R ^ (-C) * (finrank ℚ K : ℝ) < 2) (hcost : cost ≤ P * R ^ (B - 1))
    (incl : ∀ M : Ideal (RingOfIntegers F), M.IsMaximal → ∀ y : RingOfIntegers F,
      algebraMap (RingOfIntegers F) F y ∈ rings M)
    (cover : DiscCover F)
    (hdisc : ∀ ht : ∃ j, A j ≠ 0, discCost (shiftFraction q A ht) ≤ cost)
    (coord : U → V → E →L[ℂ] ℂ) (hc : ∀ u v, ‖coord u v‖ ≤ 1)
    (X Y : (F →ₐ[ℚ] ℂ) → E)
    (site : ∀ (σ : F →ₐ[ℚ] ℂ) r c,
      σ (A (r,c)) = ∏ k : Fin t, coord (r k) (c k) (X σ))
    {δ : ℝ} (hd0 : 0 ≤ δ) (hd1 : δ ≤ 1)
    (he : ∀ i ∈ Finset.univ.filter good, ‖X i - Y i‖ ≤ δ)
    (bad : (∑ i ∈ Finset.univ.filter (fun j => ¬ good j),
      Real.sqrt (Fintype.card ((Fin t → U) × (Fin t → V))) * ‖X i‖ ^ t) ≤
      (2 : ℝ) ^ (P * R ^ (B - 1)))
    (budget : (∑ i ∈ Finset.univ.filter good,
      Real.sqrt (Fintype.card ((Fin t → U) × (Fin t → V))) *
        (t * δ * (‖X i‖ + 1) ^ t)) ≤
      (2 : ℝ) ^ (-(P * R ^ D) + 2 * P * R ^ (B - 1))) (b : F) :
    ∃ a : F, a - b ∈ sampleShift q rings A ∧
      ‖rawVector a A - ∑ σ ∈ Finset.univ.filter good, σ a • sampleTensorFrob coord t (Y σ)‖ ≤
      (2 : ℝ) ^ (-(P * R ^ B) + P * R ^ (B - 1)) +
      (2 : ℝ) ^ (-(P * R ^ D) + P * R ^ (B + C + 2) + 2 * P * R ^ (B - 1)) ∧
      ∀ τ ∈ Finset.univ.filter good, ‖τ a‖ ≤ (2 : ℝ) ^ (P * R ^ (B + C + 2)) := by
  have hd : 0 < (finrank ℚ F : ℝ) := by exact_mod_cast (finrank_pos : 0 < finrank ℚ F)
  have hbase : 0 < (finrank ℚ K : ℝ) := by exact_mod_cast (finrank_pos : 0 < finrank ℚ K)
  have ht : (∑ _ : F →ₐ[ℚ] ℂ, (1 : ℝ)) = finrank ℚ F := by simp [AlgHom.card]
  have hw := full_embedding_weight i hi good hgood hconj
  refine selectSampleBound q t rings A good (finrank ℚ F) (finrank ℚ K)
    ((∑ _ ∈ Finset.univ.filter good, (1 : ℝ)) * finrank ℚ K / finrank ℚ F)
    P R B C D cost hd hbase hp hr ht (div_mul_cancel₀ _ hd.ne').symm
    (hsmall.trans_le ((le_div_iff₀ hd).mpr hw)) hcost ?_ coord hc X Y site hd0 hd1 he bad budget b
  exact disc_select q A rings incl cover good
    (fun σ => ⟨fun h => by simpa using hconj _ h, hconj σ⟩)
    (finrank ℚ F) cost (P * R ^ (B + C + 2)) (-(P * R ^ B)) rfl hdisc

end Q484.Criterion

