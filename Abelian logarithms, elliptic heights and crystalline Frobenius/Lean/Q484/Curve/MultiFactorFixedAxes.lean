import Q484.Curve.MixedAction
import Q484.Curve.MultiFactorAxes
import Q484.Curve.MultiFactorFixed

namespace Q484.Curve
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry Q484.Rank
open scoped Classical CategoryTheory.MonObj
noncomputable section

variable {K J : Type} [Field K] (A : J → AbelianVariety K) (P : AbelianVariety K)
    (π : ∀ j, P.variety ⟶ (A j).variety) [∀ j, IsMonHom (π j)]
    (h : IsLimit (Fan.mk (f := fun j => (A j).variety) P.variety π))

include h in
theorem mixedFixedAxes [Fintype J] (G : Type*) [Group G] [∀ j, DistribMulAction G (A j).points] [DistribMulAction G P.points]
    (hp : ∀ (σ : G) (x : P.points) (j : J), geomPointHom P (A j) (π j) (σ • x) = σ • geomPointHom P (A j) (π j) x) :
    ∃ (u : ∀ j, (A j).variety ⟶ P.variety) (_ : ∀ j, IsMonHom (u j)),
      (∀ i (σ : G) x, geomPointHom (A i) P (u i) (σ • x) = σ • geomPointHom (A i) P (u i) x) ∧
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
  have heq (i : J) (σ : G) (t : (A i).points) :
      geomPointHom (A i) P (u i) (σ • t) = σ • geomPointHom (A i) P (u i) t := by
    apply (mixedPointEquiv A P π h).injective
    funext j
    change geomPointHom P (A j) (π j) _ = geomPointHom P (A j) (π j) (σ • _)
    rw [hp]
    by_cases e : i = j
    · subst j
      have hid (v : (A i).points) : geomPointHom P (A i) (π i) (geomPointHom (A i) P (u i) v) = v := by
        apply Additive.toMul.injective
        change (v.toMul ≫ u i) ≫ π i = v.toMul
        rw [Category.assoc,hu]
        simp [d]
      rw [hid,hid]
    · have hz (v : (A i).points) : geomPointHom P (A j) (π j) (geomPointHom (A i) P (u i) v) = 0 := by
        apply Additive.toMul.injective
        change (v.toMul ≫ u i) ≫ π j = 1
        rw [Category.assoc,hu,show d i j = 1 from dif_neg e,MonObj.comp_one]
      rw [hz,hz,smul_zero]
  refine ⟨u,hmon,heq,fun x => ?_⟩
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
