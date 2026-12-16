import Q484.Readout.DiscCover
import Q484.Criterion.SelectSampleBound
import Q484.Criterion.FullWeight
import Q484.Criterion.RawSelection
import Q484.Criterion.TwoRadii
import Q484.Criterion.SelectCorrected
import Q484.Criterion.SampleDenominator

namespace Q484.TraceFull

open NumberField Module Q484.Readout Q484.Criterion

variable {U V F : Type} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]
  [Field F] [NumberField F] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The sample condition in assemble_path_lifts for the corrected tensor.
All embeddings enter the trace once. -/
theorem discSampleWeighted (q t : ℕ) (rings : Ideal (RingOfIntegers F) → Subring F)
    (A : ((Fin t → U) × (Fin t → V)) → F)
    (good : (F →ₐ[ℚ] ℂ) → Prop) [DecidablePred good]
    (hconj : ∀ σ, good σ → good (conjEmbedding σ))
    (P R B C D cost : ℝ) (hp : 0 < P) (hr : 2 ≤ R)
    (hsmall : R ^ (-C) * (finrank ℚ F : ℝ) ≤ ((Finset.univ.filter good).card : ℝ)) (hcost : cost ≤ P * R ^ (B - 1))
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
  have ht : (∑ _ : F →ₐ[ℚ] ℂ, (1 : ℝ)) = finrank ℚ F := by simp [AlgHom.card]
  have hn : (∑ _ : F →ₐ[ℚ] ℂ, (1 : ℝ) / finrank ℚ F) = 1 := by
    rw [← Finset.sum_div, ht, div_self hd.ne']
  have hg : R ^ (-C) ≤ ∑ _ ∈ Finset.univ.filter good, (1 : ℝ) / finrank ℚ F := by
    rw [← Finset.sum_div, le_div_iff₀ hd]
    simpa using hsmall
  have hbudget := Q484.Local.trace_radius_budget Finset.univ good
    (fun _ => (1 : ℝ) / finrank ℚ F) (fun _ _ => div_nonneg zero_le_one hd.le)
    hn hp hr hg hcost
  obtain ⟨a, ha, hbound⟩ := disc_select q A rings incl cover good
    (fun σ => ⟨fun h => by simpa using hconj _ h, hconj σ⟩)
    (finrank ℚ F) cost (P * R ^ (B + C + 2)) (-(P * R ^ B)) rfl hdisc b
    (fun σ => if good σ then P * R ^ (B + C + 2) else -(P * R ^ B))
    (fun _ => rfl) hbudget
  have hgood : ∀ τ ∈ Finset.univ.filter good, ‖τ a‖ ≤ (2 : ℝ) ^ (P * R ^ (B + C + 2)) := by
    intro τ hτ
    simpa only [if_pos (Finset.mem_filter.mp hτ).2] using hbound τ
  refine ⟨a, ha, ?_, hgood⟩
  rw [rawVector_sample_sum a t A coord X site]
  refine Q484.Local.trace_embedding_error Finset.univ good (fun σ => σ a)
    (fun σ => sampleTensorFrob coord t (X σ)) (fun σ => sampleTensorFrob coord t (Y σ))
    P R B C D ?_ hgood
    ((Finset.sum_le_sum (fun i _ => sampleTensorFrob_size coord hc t (X i))).trans bad)
    (corrected_frob_trace_error Finset.univ good coord hc t X Y hd0 hd1 he P R B D budget)
  intro σ hσ
  simpa only [if_neg (Finset.mem_filter.mp hσ).2] using hbound σ

end Q484.TraceFull
