import Q484.Curve.StollSchemeSum
import Q484.Curve.SubgroupCover

namespace Q484.Curve
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Rank
open scoped CategoryTheory.MonObj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1900000

variable {k : Type} [Field k] [IsAlgClosed k]

private theorem stoll_image_lift (A H S : AbelianVariety k)
    (i : H.variety ⟶ A.variety) (s : S.variety ⟶ A.variety)
    [IsMonHom i] [IsMonHom s] [IsClosedImmersion s.left]
    (incl : subgroupPoints H A i ≤ subgroupPoints S A s) :
    ∃ u : H.variety ⟶ S.variety, IsMonHom u ∧ u ≫ s = i := by
  letI := reduced_smooth_scheme H.variety.hom
  have lift (y : fieldSource k ⟶ H.variety) :
      ∃ x : fieldSource k ⟶ S.variety, x ≫ s = y ≫ i := by
    obtain ⟨x,hx⟩ := incl (show mapPoints H A i (Additive.ofMul y) ∈ subgroupPoints H A i from
      ⟨Additive.ofMul y,rfl⟩)
    exact ⟨x.toMul,congrArg Additive.toMul hx⟩
  obtain ⟨u,hu⟩ := closedLift s i lift
  refine ⟨u,?_,hu⟩
  apply isMonHom_of_additive
  intro T x y
  have cancel {a b : T ⟶ S.variety} (e : a ≫ s = b ≫ s) : a = b :=
    Over.OverMorphism.ext ((cancel_mono s.left).mp
      (congrArg (fun z : T ⟶ A.variety => z.left) e))
  apply cancel
  change ((x.toMul * y.toMul) ≫ u) ≫ s = ((x.toMul ≫ u) * (y.toMul ≫ u)) ≫ s
  rw [Category.assoc,hu,MonObj.mul_comp,MonObj.mul_comp,Category.assoc,Category.assoc,hu]

attribute [local instance] schemePointZariski pointZariski

theorem stoll_image_factor (A : AbelianVariety k) (f : A.variety ⟶ A.variety) [IsMonHom f] :
    ∃ (Y : AbelianVariety k) (π : A.variety ⟶ Y.variety) (s : Y.variety ⟶ A.variety)
      (_ : IsMonHom π) (_ : IsMonHom s), IsClosedImmersion s.left ∧
      LocallyOfFiniteType π.left ∧ Surjective π.left ∧ π ≫ s = f := by
  letI := A.points_connected
  have im : IsClosed (subgroupPoints A A f : Set A.points) := by
    have e : (subgroupPoints A A f : Set A.points) = Set.range (stollCurvePoints A.variety A f) := by
      ext x
      constructor
      · rintro ⟨y,rfl⟩
        exact ⟨y.toMul,rfl⟩
      · rintro ⟨y,rfl⟩
        exact ⟨Additive.ofMul y,rfl⟩
    rw [e]
    exact stoll_points_closed A.variety A f
  have con : IsConnected (subgroupPoints A A f : Set A.points) :=
    isConnected_range (show Continuous (mapPoints A A f) from
      pointZariski_continuous A.variety A.variety f)
  obtain ⟨Y,s,ms,cl,he⟩ := abelian_subgroup A _ im con
  have eq : subgroupPoints Y A s = subgroupPoints A A f := he
  obtain ⟨π,mπ,hπ⟩ := stoll_image_lift A A Y f s eq.ge
  have : IsProper (π.left ≫ Y.variety.hom) := by rw [Over.w]; infer_instance
  have : IsProper π.left := IsProper.of_comp π.left Y.variety.hom
  refine ⟨Y,π,s,mπ,ms,cl,inferInstance,?_,hπ⟩
  have sub : Set.range (pointSupport Y.variety) ⊆ Set.range π.left := by
    rintro _ ⟨y,rfl⟩
    have hm : mapPoints Y A s (Additive.ofMul y) ∈ subgroupPoints Y A s := ⟨_,rfl⟩
    rw [eq] at hm
    obtain ⟨x,hx⟩ := hm
    have e : x.toMul ≫ π = y := by
      apply Over.OverMorphism.ext
      apply (cancel_mono s.left).mp
      have h : (x.toMul ≫ π) ≫ s = y ≫ s := by
        rw [Category.assoc,hπ]
        exact congrArg Additive.toMul hx
      exact congrArg (fun z : fieldSource k ⟶ A.variety => z.left) h
    exact ⟨pointSupport A.variety x.toMul,congrArg (pointSupport Y.variety) e⟩
  exact ⟨fun y => closure_minimal sub π.left.isClosedMap.isClosed_range
    (denseRange_pointSupport Y.variety y)⟩

end Q484.Curve
