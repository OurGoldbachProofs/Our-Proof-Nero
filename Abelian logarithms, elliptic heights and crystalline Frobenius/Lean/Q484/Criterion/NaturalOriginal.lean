import Q484.Tensor.SliceTraceOutput

namespace Q484.Criterion

open Q484.Tensor Q484.Smooth Q484.Spectral NumberField

/-- Consume the final existential of assemble_natural_joint. Both the
original trace and all selected models use the same station reindexing. -/
theorem naturalOriginalOutput {K : Type*} [Field K]
    {F L : Type} [Field F] [NumberField F] [Fintype L]
    (fp : K) (H m N s t q : ℕ) (R : Ideal (𝓞 F) → Subring F)
    (places : Finset (Ideal (𝓞 F))) (G : Ideal (𝓞 F)) (bound : 𝓞 F → Prop)
    (A : SlicePaths H m N s t → F)
    (T : Ideal (𝓞 F) → L → SlicePaths H m N s t → F)
    (model : 𝓞 F → Ideal (𝓞 F) → L → F → EuclideanSpace ℂ (SlicePaths H m N s t))
    (ε B err : ℝ)
    (joint : ∃ a ∈ G, a ≠ 0 ∧ bound a ∧ ∃ ξ : F,
      ∃ data : LocalData fp F (SlicePaths H m N s t) q R,
      ‖traceVector (identityPower (m*s) (Fintype.card (sliceData H m N s)) t ∘
        sliceEntries H m N s t) - rawVector ξ ((algebraMap (𝓞 F) F a)^t • A)‖ ≤
        Real.sqrt (Fintype.card (SlicePaths H m N s t)) * (t * ε * (1 + ε) ^ t) +
        Fintype.card (F →ₐ[ℚ] ℂ) * (2 : ℝ) ^ (-(q : ℤ)) *
          (Real.sqrt (Fintype.card (SlicePaths H m N s t)) * B ^ t) ∧
      ∃ lift : Ideal (𝓞 F) → L → F,
        data.X = rawTraceArray places (fun _ => Finset.univ) ξ
          ((algebraMap (𝓞 F) F a)^t • A) lift
          (fun v i => (algebraMap (𝓞 F) F a)^t • T v i) ∧
        ∀ v ∈ places, ∀ i, ‖rawVector (lift v i) ((algebraMap (𝓞 F) F a)^t • T v i) -
          model a v i (lift v i)‖ ≤ err) :
    ∃ a ∈ G, a ≠ 0 ∧ bound a ∧ ∃ ξ : F, ∃ lift : Ideal (𝓞 F) → L → F,
    ∃ data : LocalData fp F (StationStreams (m*s) (Fintype.card (sliceData H m N s)) t) q R,
      let e := (sliceStreams H m N s t).symm
      let original := ((algebraMap (𝓞 F) F a)^t • A) ∘ e
      let sample := fun v i => ((algebraMap (𝓞 F) F a)^t • T v i) ∘ e
      let images := fun v i => (WithLp.toLp 2 (fun j => model a v i (lift v i) (e j)) :
        EuclideanSpace ℂ (StationStreams (m*s) (Fintype.card (sliceData H m N s)) t))
      data.X = rawTraceArray places (fun _ => Finset.univ) ξ original lift sample ∧
      ‖traceVector (identityPower (m*s) (Fintype.card (sliceData H m N s)) t ∘
        streamEntries (m*s) (Fintype.card (sliceData H m N s)) t) - rawVector ξ original‖ ≤
        Real.sqrt (Fintype.card (SlicePaths H m N s t)) * (t * ε * (1 + ε) ^ t) +
        Fintype.card (F →ₐ[ℚ] ℂ) * (2 : ℝ) ^ (-(q : ℤ)) *
          (Real.sqrt (Fintype.card (SlicePaths H m N s t)) * B ^ t) ∧
      ∀ v ∈ places, ∀ i, ‖rawVector (lift v i) (sample v i) - images v i‖ ≤ err := by
  obtain ⟨a, ha, hne, hb, ξ, data, hreal, lift, hx, he⟩ := joint
  refine ⟨a, ha, hne, hb, ξ, lift, data.reindex (sliceStreams H m N s t).symm, ?_⟩
  exact sliceTraceOutput (H := H) (m := m) (N := N) (s := s) (t := t)
    data places ξ ((algebraMap (𝓞 F) F a)^t • A) lift
    (fun v i => (algebraMap (𝓞 F) F a)^t • T v i) hx
    (fun v i => model a v i (lift v i)) (fun _ _ => err) _ hreal he

theorem naturalOriginalBound {K : Type*} [Field K]
    {F L : Type} [Field F] [NumberField F] [Fintype L]
    (fp : K) (H m N s t q : ℕ) (R : Ideal (𝓞 F) → Subring F)
    (places : Finset (Ideal (𝓞 F))) (G : Ideal (𝓞 F)) (bound : 𝓞 F → Prop)
    (A : SlicePaths H m N s t → F)
    (T : Ideal (𝓞 F) → L → SlicePaths H m N s t → F)
    (model : 𝓞 F → Ideal (𝓞 F) → L → F → EuclideanSpace ℂ (SlicePaths H m N s t))
    (ε B err : ℝ)
    (validBound : Ideal (𝓞 F) → L → F → Prop)
    (joint : ∃ a ∈ G, a ≠ 0 ∧ bound a ∧ ∃ ξ : F,
      ∃ data : LocalData fp F (SlicePaths H m N s t) q R,
      ‖traceVector (identityPower (m*s) (Fintype.card (sliceData H m N s)) t ∘
        sliceEntries H m N s t) - rawVector ξ ((algebraMap (𝓞 F) F a)^t • A)‖ ≤
        Real.sqrt (Fintype.card (SlicePaths H m N s t)) * (t * ε * (1 + ε) ^ t) +
        Fintype.card (F →ₐ[ℚ] ℂ) * (2 : ℝ) ^ (-(q : ℤ)) *
          (Real.sqrt (Fintype.card (SlicePaths H m N s t)) * B ^ t) ∧
      ∃ lift : Ideal (𝓞 F) → L → F,
        data.X = rawTraceArray places (fun _ => Finset.univ) ξ
          ((algebraMap (𝓞 F) F a)^t • A) lift
          (fun v i => (algebraMap (𝓞 F) F a)^t • T v i) ∧
        ∀ v ∈ places, ∀ i, ‖rawVector (lift v i) ((algebraMap (𝓞 F) F a)^t • T v i) -
          model a v i (lift v i)‖ ≤ err ∧ validBound v i (lift v i)) :
    ∃ a ∈ G, a ≠ 0 ∧ bound a ∧ ∃ ξ : F, ∃ lift : Ideal (𝓞 F) → L → F,
    ∃ data : LocalData fp F (StationStreams (m*s) (Fintype.card (sliceData H m N s)) t) q R,
      let e := (sliceStreams H m N s t).symm
      let original := ((algebraMap (𝓞 F) F a)^t • A) ∘ e
      let sample := fun v i => ((algebraMap (𝓞 F) F a)^t • T v i) ∘ e
      let images := fun v i => (WithLp.toLp 2 (fun j => model a v i (lift v i) (e j)) :
        EuclideanSpace ℂ (StationStreams (m*s) (Fintype.card (sliceData H m N s)) t))
      data.X = rawTraceArray places (fun _ => Finset.univ) ξ original lift sample ∧
      ‖traceVector (identityPower (m*s) (Fintype.card (sliceData H m N s)) t ∘
        streamEntries (m*s) (Fintype.card (sliceData H m N s)) t) - rawVector ξ original‖ ≤
        Real.sqrt (Fintype.card (SlicePaths H m N s t)) * (t * ε * (1 + ε) ^ t) +
        Fintype.card (F →ₐ[ℚ] ℂ) * (2 : ℝ) ^ (-(q : ℤ)) *
          (Real.sqrt (Fintype.card (SlicePaths H m N s t)) * B ^ t) ∧
      (∀ v ∈ places, ∀ i, ‖rawVector (lift v i) (sample v i) - images v i‖ ≤ err) ∧
      (∀ v ∈ places, ∀ i, validBound v i (lift v i)) := by
  obtain ⟨a, ha, hne, hb, ξ, data, hreal, lift, hx, he⟩ := joint
  refine ⟨a, ha, hne, hb, ξ, lift, data.reindex (sliceStreams H m N s t).symm, ?_⟩
  have hout := sliceTraceOutput (H := H) (m := m) (N := N) (s := s) (t := t)
    data places ξ ((algebraMap (𝓞 F) F a)^t • A) lift
    (fun v i => (algebraMap (𝓞 F) F a)^t • T v i) hx
    (fun v i => model a v i (lift v i)) (fun _ _ => err) _ hreal (fun v hv i => (he v hv i).1)
  exact ⟨hout.1, hout.2.1, hout.2.2, fun v hv i => (he v hv i).2⟩

end Q484.Criterion
