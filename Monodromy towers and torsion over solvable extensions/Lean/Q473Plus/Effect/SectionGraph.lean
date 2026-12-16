import Q473Plus.Effect.ChartSectionSpace
namespace Q473Plus.Effect
open scoped Pointwise
variable {k S J X Ω : Type} [Field k] [Field S] [Algebra k S] [Field Ω] [Algebra k Ω]
    (A : J → Subalgebra k S) (h t : J → Sˣ)
    (i : X → J) (ev : ∀ x, A (i x) →ₐ[k] Ω)

noncomputable def chartValue (d : ℤ × ℤ) (s : chartSpace A h t d) (x : X) : Ω :=
  ev x ⟨s.val * chartFactor h t d (i x),s.property (i x)⟩

noncomputable def chartGraph (d : ℤ × ℤ) : chartSpace A h t d →ₗ[k] S × (X → Ω) where
  toFun s := (s.val,chartValue A h t i ev d s)
  map_add' s u := by
    apply Prod.ext
    · rfl
    funext x
    change ev x _ = ev x _ + ev x _
    rw [← map_add]
    apply congrArg (ev x)
    apply Subtype.ext
    exact add_mul _ _ _
  map_smul' c s := by
    apply Prod.ext
    · rfl
    funext x
    change ev x _ = c • ev x _
    rw [← map_smul]
    apply congrArg (ev x)
    apply Subtype.ext
    exact smul_mul_assoc _ _ _

noncomputable def graphSpace (d : ℤ × ℤ) := LinearMap.range (chartGraph A h t i ev d)

theorem graph_generic (d : ℤ × ℤ) :
    (graphSpace A h t i ev d).map (AlgHom.fst k S (X → Ω)).toLinearMap = chartSpace A h t d := by
  ext s
  constructor
  · rintro ⟨_,⟨u,rfl⟩,rfl⟩
    exact u.property
  · intro hs
    exact ⟨_,⟨⟨s,hs⟩,rfl⟩,rfl⟩

theorem graph_mul (d e : ℤ × ℤ) :
    graphSpace A h t i ev d * graphSpace A h t i ev e ≤ graphSpace A h t i ev (d+e) := by
  apply Submodule.mul_le.mpr
  rintro _ ⟨s,rfl⟩ _ ⟨u,rfl⟩
  refine ⟨⟨s.val*u.val,chart_mul A h t d e (Submodule.mul_mem_mul s.property u.property)⟩,?_⟩
  apply Prod.ext
  · rfl
  funext x
  change ev x _ = ev x _ * ev x _
  rw [← map_mul]
  apply congrArg (ev x)
  apply Subtype.ext
  change s.val * u.val * chartFactor h t (d+e) (i x) = _
  rw [factor_add,mul_mul_mul_comm]
  rfl
end Q473Plus.Effect
