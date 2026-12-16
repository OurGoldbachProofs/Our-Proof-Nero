import Q484.CrystalFull.LiftGraph

namespace Q484.CrystalFull

/-- The two geometric curves and their specified geometric maps remain fixed.
Only the coefficient ring of the integral model changes. -/
theorem descend_specified_graphs {K k I : Type*} [Field K] [CharZero K]
    [Algebra.IsAlgebraic ℚ K] [Finite I] [Field k] [DecidableEq K] [DecidableEq k]
    (R : Subring K) (red : R →+* k) (L : IntermediateField ℚ K) [FiniteDimensional ℚ L]
    (E : I → WeierstrassCurve K) [∀ i, (E i).toAffine.IsElliptic]
    (D : I → WeierstrassCurve k) [∀ i, (D i).toAffine.IsElliptic]
    (a : ∀ i, AddMonoid.End (E i).toAffine.Point)
    (b : ∀ i, AddMonoid.End (D i).toAffine.Point)
    (W : I → WeierstrassCurve R) [∀ i, (W i).IsElliptic]
    (T : I → Bool × Bool → MvPolynomial Bool R)
    (generic : ∀ i, (W i).map R.subtype = E i)
    (special : ∀ i, (W i).map red = D i)
    (ga : ∀ i, represents (E i) (MvPolynomial.map R.subtype ∘ T i) (a i))
    (gb : ∀ i, represents (D i) (MvPolynomial.map red ∘ T i) (b i)) :
    ∃ F : IntermediateField ℚ K, FiniteDimensional ℚ F ∧ L ≤ F ∧
      ∀ i, ∃ (V : WeierstrassCurve (integralPart R F))
        (U : Bool × Bool → MvPolynomial Bool (integralPart R F)),
        V.IsElliptic ∧ V.map (R.subtype.comp (integralPart R F).subtype) = E i ∧
        V.map (red.comp (integralPart R F).subtype) = D i ∧
        represents (E i) (MvPolynomial.map (R.subtype.comp (integralPart R F).subtype) ∘ U) (a i) ∧
        represents (D i) (MvPolynomial.map (red.comp (integralPart R F).subtype) ∘ U) (b i) := by
  obtain ⟨F,hF,hL,h⟩ := common_models R L W T
  refine ⟨F,hF,hL,fun i => ?_⟩
  obtain ⟨V,U,hV,hw,ht⟩ := h i
  refine ⟨V,U,hV,?_,?_,?_,?_⟩
  · rw [← WeierstrassCurve.map_map,hw,generic]
  · rw [← WeierstrassCurve.map_map,hw,special]
  · have eq : MvPolynomial.map (R.subtype.comp (integralPart R F).subtype) ∘ U =
        MvPolynomial.map R.subtype ∘ T i := by
      funext j
      simp only [Function.comp_apply,← MvPolynomial.map_map,ht]
    rw [eq]
    exact ga i
  · have eq : MvPolynomial.map (red.comp (integralPart R F).subtype) ∘ U =
        MvPolynomial.map red ∘ T i := by
      funext j
      simp only [Function.comp_apply,← MvPolynomial.map_map,ht]
    rw [eq]
    exact gb i

end Q484.CrystalFull
