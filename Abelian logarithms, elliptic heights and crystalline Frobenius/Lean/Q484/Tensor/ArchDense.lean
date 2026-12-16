import Q484.Criterion.ConjugatePlaces

namespace Q484.Tensor
open NumberField InfinitePlace InfinitePlace.Completion Q484.Criterion

theorem arch_dense {F : Type} [Field F] [NumberField F]
    (c : (F →ₐ[ℚ] ℂ) → ℂ) (hc : ∀ σ, c (conjEmbedding σ) = star (c σ))
    (ε : ℝ) (hε : 0 < ε) : ∃ a : F, ∀ σ : F →ₐ[ℚ] ℂ, ‖σ a - c σ‖ < ε := by
  classical
  have lift (v : InfinitePlace F) :
      ∃ z : v.Completion, extensionEmbedding v z = c v.embedding.toRatAlgHom := by
    by_cases hr : v.IsReal
    · have eq : conjEmbedding v.embedding.toRatAlgHom = v.embedding.toRatAlgHom :=
        congrArg RingHom.toRatAlgHom (conjugate_embedding_eq_of_isReal hr)
      have h := hc v.embedding.toRatAlgHom
      rw [eq] at h
      have him := congrArg Complex.im h
      have hz : (c v.embedding.toRatAlgHom).im = 0 := by
        change (c v.embedding.toRatAlgHom).im = -(c v.embedding.toRatAlgHom).im at him
        linarith
      obtain ⟨z, hzr⟩ := surjective_extensionEmbeddingOfIsReal hr
        (c v.embedding.toRatAlgHom).re
      refine ⟨z, ?_⟩
      rw [← extensionEmbeddingOfIsReal_apply hr, hzr]
      exact Complex.ext rfl hz.symm
    · exact surjective_extensionEmbedding_of_isComplex
        (not_isReal_iff_isComplex.mp hr) _
  choose z hz using lift
  have hd : DenseRange (fun a : F => fun v : InfinitePlace F =>
      algebraMap F v.Completion a) := InfiniteAdeleRing.denseRange_algebraMap F
  obtain ⟨a, ha⟩ := Metric.denseRange_iff.mp hd z ε hε
  have hb (v : InfinitePlace F) : ‖v.embedding a - c v.embedding.toRatAlgHom‖ < ε := by
    have h := (dist_le_pi_dist (fun v : InfinitePlace F => algebraMap F v.Completion a) z v).trans_lt
      (by rw [dist_comm]; exact ha : dist (fun v : InfinitePlace F => algebraMap F v.Completion a) z < ε)
    rw [← (isometry_extensionEmbedding v).dist_eq, hz, dist_eq_norm] at h
    have e : extensionEmbedding v (algebraMap F v.Completion a) = v.embedding a :=
      extensionEmbedding_coe v ((WithAbs.equiv v.val).symm a)
    rwa [e] at h
  refine ⟨a, fun σ => ?_⟩
  have h := hb (InfinitePlace.mk σ.toRingHom)
  rcases embedding_mk_eq σ.toRingHom with he | he
  · rw [he] at h
    exact h
  · rw [he] at h
    change ‖star (σ a) - c (conjEmbedding σ)‖ < ε at h
    rwa [hc, ← star_sub, norm_star] at h

end Q484.Tensor
