import Q484.Local.EnvelopeIdeal

namespace Q484.Local
open NumberField

/-- A joint envelope bounds the whole coefficient alphabet. Clear all
denominators by one element before applying finiteness in an archimedean box. -/
theorem jointEnvelope.finite {F : Type*} [Field F] [NumberField F]
    {P : F → Prop} {H : ℝ} (h : jointEnvelope P H) :
    {x : F | P x}.Finite := by
  classical
  obtain ⟨D, hD, _, clear⟩ := h.ideal
  obtain ⟨c, hc, hc0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hD
  let d := algebraMap (𝓞 F) F c
  have hd : d ≠ 0 := by
    intro he
    exact hc0 (IsFractionRing.injective (𝓞 F) F (he.trans (map_zero _).symm))
  obtain ⟨_, a, _, _, _, arch, _⟩ := h
  let bound := fun v : InfinitePlace F => ‖v.embedding d‖ * Real.exp (a v)
  refine ((Embeddings.finite_of_norm_le F ℂ (∑ v, bound v)).image
    (fun y => y / d)).subset ?_
  intro x hx
  refine ⟨d * x, ⟨?_, ?_⟩, mul_div_cancel_left₀ _ hd⟩
  · obtain ⟨z, hz⟩ := clear x hx c hc
    change IsIntegral ℤ (algebraMap (𝓞 F) F c * x)
    rw [hz]
    exact z.property
  · intro φ
    let v := InfinitePlace.mk φ
    have he := arch v x hx
    rw [InfinitePlace.norm_embedding_eq] at he
    rw [map_mul, norm_mul]
    refine le_trans ?_ (Finset.single_le_sum (f := bound)
      (fun w _ => mul_nonneg (norm_nonneg _) (Real.exp_pos _).le) (Finset.mem_univ v))
    dsimp only [bound]
    rw [InfinitePlace.norm_embedding_eq]
    exact mul_le_mul_of_nonneg_left he (norm_nonneg _)

end Q484.Local
