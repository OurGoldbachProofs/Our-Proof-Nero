import Q484.Rank.RationalInclusion
import Q484.Rank.CanonicalRows

namespace Q484.Rank
open CategoryTheory CategoryTheory.Limits Q484.Geometry
open scoped CategoryTheory.MonObj

variable (A P : AbelianVariety ℚ) (K : Type) [Field K] [Algebra ℚ K]
  {I : Type} [DecidableEq I] (π : I → (P.variety ⟶ A.variety)) [∀ i, IsMonHom (π i)]
  (h : IsLimit (Fan.mk (f := fun _ : I => A.variety) P.variety π))

/-- The matrix entry in position (i,j) is induced over the base by
the j-th inclusion followed by the endomorphism and the i-th projection. -/
theorem rationalMatrixRows_of_inclusions
    (inc : I → (A.variety ⟶ P.variety)) [∀ j, IsMonHom (inc j)]
    (hinc : ∀ j (x : A.pointsOver K), powerEquiv A P K π h (mapFieldPoints (inc j) x) =
      (fun k => if j = k then x else 0))
    (s : endRing P K) (i : I) :
    (detectorProjection i).comp ((powerEquiv A P K π h).toAddMonoidHom.comp
      (s.val.comp (powerEquiv A P K π h).symm.toAddMonoidHom)) ∈ canonicalRows A K I := by
  intro j
  obtain ⟨f, hf, hs⟩ := s.property
  refine ⟨inc j ≫ f ≫ π i, inferInstance, ?_⟩
  intro x
  change mapFieldPoints (π i) (s.val ((powerEquiv A P K π h).symm
    (fun k => if j = k then x else 0))) = _
  rw [← hinc j x, AddEquiv.symm_apply_apply, hs]
  change Additive.ofMul (((x.toMul ≫ inc j) ≫ f) ≫ π i) = _
  simp only [Category.assoc]

theorem rationalMatrixRows (s : endRing P K) (i : I) :
    (detectorProjection i).comp ((powerEquiv A P K π h).toAddMonoidHom.comp
      (s.val.comp (powerEquiv A P K π h).symm.toAddMonoidHom)) ∈ canonicalRows A K I :=
  rationalMatrixRows_of_inclusions A P K π h (rationalInclusion A P π h)
    (powerEquiv_rationalInclusion A P K π h) s i

end Q484.Rank
