import Q484.Criterion.RawSelection
import Q484.Criterion.TwoRadii
import Q484.Criterion.SelectCorrected
import Q484.Criterion.SampleDenominator

namespace Q484.Criterion

open NumberField

variable {U V F : Type} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]
  [Field F] [NumberField F] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The sample condition in assemble_path_lifts for the corrected tensor.
All embeddings enter the trace once. -/
theorem selectSampleBound (q t : ℕ) (rings : Ideal (RingOfIntegers F) → Subring F)
    (A : ((Fin t → U) × (Fin t → V)) → F)
    (good : (F →ₐ[ℚ] ℂ) → Prop) [DecidablePred good]
    (d base localDeg P R B C D cost : ℝ)
    (hd : 0 < d) (hb : 0 < base) (hp : 0 < P) (hr : 2 ≤ R)
    (ht : (∑ _ : F →ₐ[ℚ] ℂ, (1 : ℝ)) = d)
    (htower : (∑ _ ∈ Finset.univ.filter good, (1 : ℝ)) * base = localDeg * d)
    (hsmall : R ^ (-C) * base < localDeg) (hcost : cost ≤ P * R ^ (B - 1))
    (select : ∀ b : F, ∀ r : (F →ₐ[ℚ] ℂ) → ℝ,
      (∀ σ, r σ = if good σ then P * R ^ (B + C + 2) else -(P * R ^ B)) →
      cost < ∑ σ, 1 / d * r σ →
      ∃ a : F, a - b ∈ sampleShift q rings A ∧ ∀ σ : F →ₐ[ℚ] ℂ, ‖σ a‖ ≤ (2 : ℝ) ^ r σ)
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
  let coset : Set F := {a | a - b ∈ sampleShift q rings A ∧
    ∀ τ ∈ Finset.univ.filter good, ‖τ a‖ ≤ (2 : ℝ) ^ (P * R ^ (B + C + 2))}
  suffices h : ∃ a ∈ coset,
      ‖rawVector a A - ∑ σ ∈ Finset.univ.filter good, σ a • sampleTensorFrob coord t (Y σ)‖ ≤
      (2 : ℝ) ^ (-(P * R ^ B) + P * R ^ (B - 1)) +
      (2 : ℝ) ^ (-(P * R ^ D) + P * R ^ (B + C + 2) + 2 * P * R ^ (B - 1)) by
    obtain ⟨a, ha, he'⟩ := h
    exact ⟨a, ha.1, he', ha.2⟩
  refine rawVector_select_error t A coord X Y site good coset _ ?_
  refine selectAtRadii Finset.univ good (fun _ => 1) d base localDeg P R B C D cost
    hd hb hp hr (fun _ _ => zero_le_one) ht htower hsmall hcost
    (fun σ a => σ a) coset ?_
    (fun σ => sampleTensorFrob coord t (X σ)) (fun σ => sampleTensorFrob coord t (Y σ))
    ((Finset.sum_le_sum (fun i _ => sampleTensorFrob_size coord hc t (X i))).trans bad)
    (corrected_frob_trace_error Finset.univ good coord hc t X Y hd0 hd1 he P R B D budget)
  intro r hradii h
  obtain ⟨a, ha, hσ⟩ := select b r hradii h
  refine ⟨a, ⟨ha, ?_⟩, fun σ _ => hσ σ⟩
  intro τ hτ
  simpa only [hradii τ, if_pos (Finset.mem_filter.mp hτ).2] using hσ τ

end Q484.Criterion


