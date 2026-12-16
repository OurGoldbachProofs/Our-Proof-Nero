import Q484.Tensor.SliceStream
import Q484.Criterion.SelectedTrace
import Q484.Criterion.RelabelTrace

namespace Q484.Tensor
open Q484.Criterion Q484.Smooth Q484.Spectral NumberField

private theorem norm_relabel_trace {X Y : Type} [Fintype X] [Fintype Y]
    (e : X ≃ Y) (a : EuclideanSpace ℂ X) (b : EuclideanSpace ℂ Y)
    (h : ∀ x, a x = b (e x)) : ‖a‖ = ‖b‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  exact Fintype.sum_equiv e _ _ fun x => by rw [h]

theorem sliceTraceOutput {K : Type*} [Field K] {fp : K}
    {F L : Type} [Field F] [NumberField F] [Fintype L]
    {H m N s t q : ℕ} {R : Ideal (𝓞 F) → Subring F}
    (data : LocalData fp F (SlicePaths H m N s t) q R)
    (places : Finset (Ideal (𝓞 F))) (ξ : F) (A : SlicePaths H m N s t → F)
    (lift : Ideal (𝓞 F) → L → F) (T : Ideal (𝓞 F) → L → SlicePaths H m N s t → F)
    (hX : data.X = rawTraceArray places (fun _ => Finset.univ) ξ A lift T)
    (model : Ideal (𝓞 F) → L → EuclideanSpace ℂ (SlicePaths H m N s t))
    (err : Ideal (𝓞 F) → L → ℝ) (a₀ : ℝ)
    (ha : ‖traceVector (identityPower (m*s) (Fintype.card (sliceData H m N s)) t ∘
      sliceEntries H m N s t) - rawVector ξ A‖ ≤ a₀)
    (he : ∀ v ∈ places, ∀ i, ‖rawVector (lift v i) (T v i) - model v i‖ ≤ err v i) :
    let e := (sliceStreams H m N s t).symm
    let B := data.reindex e
    let original := A ∘ e
    let sample := fun v i => T v i ∘ e
    let images := fun v i => (WithLp.toLp 2 (fun j => model v i (e j)) :
      EuclideanSpace ℂ (StationStreams (m*s) (Fintype.card (sliceData H m N s)) t))
    B.X = rawTraceArray places (fun _ => Finset.univ) ξ original lift sample ∧
    ‖traceVector (identityPower (m*s) (Fintype.card (sliceData H m N s)) t ∘
      streamEntries (m*s) (Fintype.card (sliceData H m N s)) t) - rawVector ξ original‖ ≤ a₀ ∧
    ∀ v ∈ places, ∀ i, ‖rawVector (lift v i) (sample v i) - images v i‖ ≤ err v i := by
  intro e B original sample images
  refine ⟨?_, ?_, ?_⟩
  · funext j
    exact congrFun hX (e j)
  · refine le_trans (le_of_eq (norm_relabel_trace e _ _ ?_)) ha
    intro j
    have h : sliceEntries H m N s t (e j) = streamEntries _ _ _ j :=
      (sliceEntries H m N s t).apply_symm_apply _
    change (identityPower _ _ _ (streamEntries _ _ _ j) : ℂ) - rawVector ξ A (e j) =
      (identityPower _ _ _ (sliceEntries H m N s t (e j)) : ℂ) - rawVector ξ A (e j)
    rw [h]
  · intro v hv i
    refine le_trans (le_of_eq (norm_relabel_trace e _ _ ?_)) (he v hv i)
    intro j
    rfl

end Q484.Tensor

