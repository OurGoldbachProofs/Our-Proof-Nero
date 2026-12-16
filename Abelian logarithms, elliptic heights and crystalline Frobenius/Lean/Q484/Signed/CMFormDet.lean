import Q484.Signed.Separation

namespace Q484.Signed
open Matrix

variable {K ι κ τ : Type*} [Field K] [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ] [Fintype τ] [DecidableEq τ]

private theorem cmGram (W : Submodule K (ι → K)) (bW : Module.Basis κ K W)
    (B : LinearMap.BilinForm K (ι → K)) (C : Matrix ι κ K)
    (hc : ∀ i j, C i j = (bW j).val i) :
    (B.restrict W).Nondegenerate ↔
      (Cᵀ * LinearMap.BilinForm.toMatrix (Pi.basisFun K ι) B * C).det ≠ 0 := by
  have he : LinearMap.toMatrix bW (Pi.basisFun K ι) W.subtype = C := by
    ext i j
    simp [LinearMap.toMatrix_apply, hc]
  rw [LinearMap.BilinForm.nondegenerate_iff_det_ne_zero bW]
  have h := LinearMap.BilinForm.toMatrix_comp (b := Pi.basisFun K ι)
    (c := bW) B W.subtype W.subtype
  rw [he] at h
  rw [← h]
  rfl

/-- §8, lines 3924–3934. The two column families can have different sizes. -/
theorem cm_separating_dets (W U : Submodule K (ι → K))
    (bW : Module.Basis κ K W) (bU : Module.Basis τ K U)
    (C : Matrix ι κ K) (E : Matrix ι τ K)
    (hc : ∀ i j, C i j = (bW j).val i) (he : ∀ i j, E i j = (bU j).val i)
    (h : ¬ W ≤ U) :
    ∃ H : Matrix ι ι K, H.IsSymm ∧ (Cᵀ * H * C).det = 0 ∧ (Eᵀ * H * E).det ≠ 0 := by
  obtain ⟨B, hs, ⟨x, hx, hz⟩, hn⟩ := cm_separating_subspaces W U h
  refine ⟨LinearMap.BilinForm.toMatrix (Pi.basisFun K ι) B, ?_, ?_, ?_⟩
  · apply Matrix.ext
    intro i j
    rw [transpose_apply, LinearMap.BilinForm.toMatrix_apply, LinearMap.BilinForm.toMatrix_apply]
    exact hs _ _
  · by_contra hne
    exact hx (((cmGram W bW B C hc).mpr hne).1 x hz)
  · apply (cmGram U bU B E he).mp
    refine ⟨hn, ?_⟩
    intro y hy
    apply hn y
    intro z
    rw [hs]
    exact hy z

end Q484.Signed
