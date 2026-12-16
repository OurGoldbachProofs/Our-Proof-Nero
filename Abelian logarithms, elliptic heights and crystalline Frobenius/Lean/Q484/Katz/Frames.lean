import Q484.Katz.ModelValues

namespace Q484.Katz
noncomputable section
open ModelData

structure Frames (F K : Type) [Field F] [NormedField K]
    (V : WeierstrassCurve K → Type) [∀ W, AddCommGroup (V W)] [∀ W, Module K (V W)] where
  short : ∀ W, (Fin 2 → K) ≃ₗ[K] V W
  center : ∀ W, (Fin 2 → K) ≃ₗ[K] V W
  phi : ∀ W, V W →ₗ[K] V W
  pairing : ∀ W, V W →ₗ[K] V W →ₗ[K] K
  lift : WeierstrassCurve K → Matrix (Fin 2) (Fin 2) F
  E₂ : WeierstrassCurve K → K

namespace Frames
variable {F K : Type} [Field F] [NormedField K] [Algebra F K] [CharZero K]
    {V : WeierstrassCurve K → Type} [∀ W, AddCommGroup (V W)] [∀ W, Module K (V W)]
    (D : Frames F K V)

def data : ModelData F K where
  frobenius W := LinearMap.toMatrix' ((D.short W).symm.toLinearMap.comp
    ((D.phi W).comp (D.short W).toLinearMap))
  comparison W := LinearMap.toMatrix' ((D.short W).trans (D.center W).symm).toLinearMap
  lift := D.lift
  value := D.E₂

theorem frobenius_action (W : WeierstrassCurve K) (v : Fin 2 → K) :
    (D.data.frobenius W).mulVec v = (D.short W).symm (D.phi W (D.short W v)) := by
  rw [data,LinearMap.toMatrix'_mulVec]
  rfl

theorem comparison_action (W : WeierstrassCurve K) (v : Fin 2 → K) :
    (D.data.comparison W).mulVec v = (D.center W).symm (D.short W v) := by
  rw [data,LinearMap.toMatrix'_mulVec]
  rfl

theorem compatibility {W : WeierstrassCurve K}
    (hs : ∀ v w, D.pairing W (D.short W v) (D.short W w) = alternating v w)
    (hc : ∀ v w, D.pairing W (D.center W v) (D.center W w) = alternating v w)
    (hl : ∀ v, D.phi W (D.center W v) =
      D.center W (((D.lift W).map (algebraMap F K)).mulVec v)) : D.data.compatible W := by
  constructor
  · intro v w
    rw [D.comparison_action,D.comparison_action,← hc,
      LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply,hs]
  · intro v
    rw [D.comparison_action,D.comparison_action,D.frobenius_action,
      LinearEquiv.apply_symm_apply]
    apply (D.center W).injective
    rw [LinearEquiv.apply_symm_apply]
    simpa only [LinearEquiv.apply_symm_apply,data] using
      (hl ((D.center W).symm (D.short W v)))

/-- Mohajer (7.1) in the common crystalline space. -/
theorem formula_of_slope
    (h : ∀ x y, IsAlgebraic ℚ x → IsAlgebraic ℚ y → D.data.ordinary (shortModel x y) →
      let W := shortModel x y
      ∃ u : K, ‖u‖ = 1 ∧ D.phi W (D.short W ![D.E₂ W / 12,1]) =
        u • D.short W ![D.E₂ W / 12,1]) : D.data.formula := by
  intro x y hx hy ho
  obtain ⟨u,hu,e⟩ := h x y hx hy ho
  let W := shortModel x y
  have act : (D.data.frobenius W).mulVec ![D.E₂ W / 12,1] = u • ![D.E₂ W / 12,1] := by
    rw [D.frobenius_action,e,map_smul,LinearEquiv.symm_apply_apply]
  refine ⟨u,hu,?_,?_⟩
  · simpa [Matrix.mulVec,dotProduct,Fin.sum_univ_two,data,W] using congrFun act 0
  · simpa [Matrix.mulVec,dotProduct,Fin.sum_univ_two,data,W] using congrFun act 1

end Frames
end
end Q484.Katz
