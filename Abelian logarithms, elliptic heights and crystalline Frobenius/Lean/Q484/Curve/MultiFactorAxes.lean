import Q484.Curve.MultiFactorDense

namespace Q484.Curve
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry Q484.Rank
open scoped Classical CategoryTheory.MonObj
noncomputable section

variable {K J : Type} [Field K] (A : J → AbelianVariety K) (P : AbelianVariety K)
    (π : ∀ j, P.variety ⟶ (A j).variety) [∀ j, IsMonHom (π j)]
    (h : IsLimit (Fan.mk (f := fun j => (A j).variety) P.variety π))

def geomPointHom (B C : AbelianVariety K) (f : B.variety ⟶ C.variety) [IsMonHom f] :
    B.points →+ C.points := B.trivialExtension.pointMap C.trivialExtension f

include h in
theorem mixedAxes [Fintype J] :
    ∃ (u : ∀ j, (A j).variety ⟶ P.variety) (_ : ∀ j, IsMonHom (u j)),
      ∀ x : P.points, ∑ j, geomPointHom (A j) P (u j) (geomPointHom P (A j) (π j) x) = x := by
  let d : ∀ i j, (A i).variety ⟶ (A j).variety :=
    fun i j => if e : i = j then e ▸ 𝟙 (A i).variety else 1
  let u : ∀ i, (A i).variety ⟶ P.variety := fun i => Fan.IsLimit.lift h (d i)
  have hu (i j : J) : u i ≫ π j = d i j := Fan.IsLimit.fac h (d i) j
  have hmon (i : J) : IsMonHom (u i) := by
    apply isMonHom_of_additive
    intro T x y
    apply Fan.IsLimit.hom_ext h
    intro j
    change ((x.toMul * y.toMul) ≫ u i) ≫ π j =
      ((x.toMul ≫ u i) * (y.toMul ≫ u i)) ≫ π j
    rw [MonObj.mul_comp _ _ (π j), Category.assoc, Category.assoc, Category.assoc, hu]
    by_cases e : i = j
    · subst j
      simp [d]
    · simp [d,e,MonObj.comp_one]
  refine ⟨u,hmon,fun x => ?_⟩
  apply Additive.toMul.injective
  apply Fan.IsLimit.hom_ext h
  intro j
  let q := geomPointHom P (A j) (π j)
  apply Additive.ofMul.injective
  change q (∑ i, geomPointHom (A i) P (u i) (geomPointHom P (A i) (π i) x)) = q x
  rw [map_sum, Finset.sum_eq_single j]
  · apply Additive.toMul.injective
    change ((x.toMul ≫ π j) ≫ u j) ≫ π j = x.toMul ≫ π j
    rw [Category.assoc,hu]
    simp [d]
  · intro i _ e
    apply Additive.toMul.injective
    change ((x.toMul ≫ π i) ≫ u i) ≫ π j = 1
    rw [Category.assoc,hu,show d i j = 1 from dif_neg e,MonObj.comp_one]
  · simp

end
end Q484.Curve
