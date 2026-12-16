import Q484.Rank.TangentLog

namespace Q484.Rank
open CategoryTheory Q484.Geometry
open scoped CategoryTheory.MonObj
attribute [local instance] rationalPointModule

/-- Two realizations of a rational scheme endomorphism agree on rational points. -/
theorem tangent_extension_on_points {K E : Type} [Field K] [Algebra ℚ K]
    [Field E] [Algebra ℚ E] (A : AbelianVariety ℚ)
    (s : endRing A K) (f : AddMonoid.End (A.pointsOver E))
    (h : ∃ u : A.variety ⟶ A.variety,
      (∀ y : A.pointsOver K, s.val y = Additive.ofMul (y.toMul ≫ u)) ∧
      (∀ z : A.pointsOver E, f z = Additive.ofMul (z.toMul ≫ u))) (x : A.points) :
    f (A.extend E x) = A.extend E (s • x) := by
  obtain ⟨u, hu, hv⟩ := h
  have hx : s • x = Additive.ofMul (x.toMul ≫ u) := by
    apply A.extend_injective K
    rw [extend_rationalPoint_smul, hu]
    change Additive.ofMul ((fieldPointArrow ℚ K ≫ x.toMul) ≫ u) =
      Additive.ofMul (fieldPointArrow ℚ K ≫ x.toMul ≫ u)
    rw [Category.assoc]
  rw [hv, hx]
  change Additive.ofMul ((fieldPointArrow ℚ E ≫ x.toMul) ≫ u) =
    Additive.ofMul (fieldPointArrow ℚ E ≫ x.toMul ≫ u)
  rw [Category.assoc]

end Q484.Rank
