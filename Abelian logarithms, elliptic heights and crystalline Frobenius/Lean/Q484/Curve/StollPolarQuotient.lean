import Q484.Curve.StollPolarImage
import Q484.Curve.LogSpanActual

namespace Q484.Curve
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Rank Q484.Local Q484.Spread
open scoped CategoryTheory.MonObj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

variable {k : Type} [Field k]

private theorem stoll_differential_multiple (A : AbelianVariety k) (m : ℤ)
    [IsMonHom (A.multiplication m)] (v : lieSpace A.variety A.origin) :
    factorDifferential A A (A.multiplication m) v = m • v := by
  let t : lieSpace A.variety A.origin →+ schemePoints A.variety (dualFieldSource k) :=
    { toFun := fun z => Additive.ofMul (invariantTangent z)
      map_zero' := congrArg Additive.ofMul (Over.OverMorphism.ext (tangentPoint_zero_vector A) :
        invariantTangent (0 : lieSpace A.variety A.origin) = 1)
      map_add' := fun x y => congrArg Additive.ofMul (tangent_lift_add A x y) }
  have h := factorDifferential_point A A (A.multiplication m) v
  rw [show invariantTangent v ≫ A.multiplication m = (m • t v).toMul from
    A.multiplication_apply m (t v),← map_zsmul] at h
  exact tangentPoint_injective (congrArg (fun z : dualFieldSource k ⟶ A.variety => z.left) h)

private theorem stoll_multiplication_mon (A : AbelianVariety k) (m : ℤ) :
    IsMonHom (A.multiplication m) := by
  apply isMonHom_of_additive
  intro T x y
  rw [A.multiplication_apply,A.multiplication_apply,A.multiplication_apply,smul_add]
  rfl

private theorem stoll_diff_comp_mult (A H Y : AbelianVariety k)
    (π : A.variety ⟶ Y.variety) (s : Y.variety ⟶ A.variety)
    (g : A.variety ⟶ H.variety) (i : H.variety ⟶ A.variety)
    [IsMonHom π] [IsMonHom s] [IsMonHom g] [IsMonHom i] (m : ℤ)
    (eq : (π ≫ s) * (g ≫ i) = A.multiplication m)
    (x : lieSpace A.variety A.origin) :
    factorDifferential A Y s (factorDifferential Y A π x) +
      factorDifferential A H i (factorDifferential H A g x) = m • x := by
  letI := stoll_multiplication_mon A m
  have : IsMonHom ((π ≫ s) * (g ≫ i)) := by rw [eq]; infer_instance
  have h := factorDifferential_add A A (π ≫ s) (g ≫ i)
  have he : factorDifferential A A ((π ≫ s) * (g ≫ i)) = factorDifferential A A (A.multiplication m) := by
    apply LinearMap.ext
    intro v
    apply tangentPoint_injective
    have heq := factorDifferential_point A A ((π ≫ s) * (g ≫ i)) v
    have right : invariantTangent v ≫ ((π ≫ s) * (g ≫ i)) = invariantTangent v ≫ A.multiplication m :=
      congrArg (fun t => invariantTangent v ≫ t) eq
    exact congrArg (fun t : dualFieldSource k ⟶ A.variety => t.left)
      (heq.trans (right.trans (factorDifferential_point A A (A.multiplication m) v).symm))
  rw [he, factorDifferential_comp, factorDifferential_comp] at h
  exact (DFunLike.congr_fun h.symm x).trans (stoll_differential_multiple A m x)

variable [IsAlgClosed k] [CharZero k]

theorem stoll_polar_quotient (A H D : AbelianVariety k)
    (i : H.variety ⟶ A.variety) [IsMonHom i]
    (φ : A.variety ⟶ D.variety) [IsMonHom φ]
    [IsFinite (i ≫ φ).left] [Surjective (i ≫ φ).left] [Etale (i ≫ φ).left] :
    ∃ (Y : AbelianVariety k) (π : A.variety ⟶ Y.variety) (_ : IsMonHom π),
      LocallyOfFiniteType π.left ∧ Surjective π.left ∧
      subgroupPoints H A i ≤ (mapPoints A Y π).ker ∧
      LinearMap.ker (factorDifferential Y A π) = LinearMap.range (factorDifferential A H i) ∧
      ∃ m : ℤ, m ≠ 0 ∧ ∀ x ∈ (mapPoints A Y π).ker, m • x ∈ subgroupPoints H A i := by
  obtain ⟨g,m,mg,hm,eg⟩ := complement_multiple H A D i φ
  letI := stoll_multiplication_mon A m
  let f := A.multiplication m * (g ≫ i)⁻¹
  have : IsMonHom f := by unfold f; rw [CategoryTheory.Hom.mul_def]; infer_instance
  obtain ⟨Y,π,s,mπ,ms,cl,ft,sur,hπ⟩ := stoll_image_factor A f
  have eq : (π ≫ s) * (g ≫ i) = A.multiplication m := by
    rw [hπ]
    unfold f
    rw [inv_mul_cancel_right]
  have de := stoll_diff_comp_mult A H Y π s g i m eq
  have pe (x : A.points) : mapPoints Y A s (mapPoints A Y π x) +
      mapPoints H A i (mapPoints A H g x) = m • x := by
    apply Additive.toMul.injective
    change ((x.toMul ≫ π) ≫ s) * ((x.toMul ≫ g) ≫ i) = _
    rw [Category.assoc,Category.assoc,← MonObj.comp_mul,eq,A.multiplication_apply]
  have restr (x : H.points) : mapPoints A H g (mapPoints H A i x) = m • x := by
    apply Additive.toMul.injective
    change (x.toMul ≫ i) ≫ g = _
    rw [Category.assoc,eg,H.multiplication_apply]
  have incl : subgroupPoints H A i ≤ (mapPoints A Y π).ker := by
    rintro _ ⟨x,rfl⟩
    have h := pe (mapPoints H A i x)
    rw [restr,map_zsmul,add_eq_right] at h
    apply AddMonoidHom.mem_ker.mpr
    apply Additive.toMul.injective
    apply Over.OverMorphism.ext
    apply (cancel_mono s.left).mp
    rw [← map_zero (mapPoints Y A s)] at h
    exact congrArg (fun y : A.points => y.toMul.left) h
  refine ⟨Y,π,mπ,ft,sur,incl,le_antisymm ?_ ?_,m,hm,?_⟩
  · intro x hx
    have h := de x
    rw [LinearMap.mem_ker.mp hx,map_zero,zero_add,← Int.cast_smul_eq_zsmul k] at h
    refine ⟨(m : k)⁻¹ • factorDifferential H A g x,?_⟩
    rw [map_smul,h,inv_smul_smul₀ (Int.cast_ne_zero.mpr hm)]
  · rintro _ ⟨x,rfl⟩
    obtain ⟨d,C,good⟩ := A.exists_goodParameters
    have h := stoll_kernel_lie H A Y i π C good incl
    change subgroupLie H A i C ≤ _ at h
    rw [subgroupLie_eq] at h
    have e := LinearMap.mem_ker.mp (h ⟨x,rfl⟩)
    change factorDifferential Y A π ((lieParameterEquiv A C good).symm
      (lieParameterEquiv A C good (factorDifferential A H i x))) = 0 at e
    rw [LinearEquiv.symm_apply_apply] at e
    exact LinearMap.mem_ker.mpr e
  · intro x hx
    have h := pe x
    rw [AddMonoidHom.mem_ker.mp hx,map_zero,zero_add] at h
    exact ⟨mapPoints A H g x,h⟩

end Q484.Curve

