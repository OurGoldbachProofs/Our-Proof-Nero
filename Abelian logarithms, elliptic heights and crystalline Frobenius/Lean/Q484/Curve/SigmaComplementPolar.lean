import Q484.Curve.DifferentialInverse
import Q484.Curve.DifferentialRing

namespace Q484.Curve
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Rank Q484.Local Q484.Spread
open scoped CategoryTheory.MonObj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
variable {k : Type} [Field k]


private theorem sigmaDifferentialMultiple (A : AbelianVariety k) (m : ℤ)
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

private theorem sigmaMultiplicationMon (A : AbelianVariety k) (m : ℤ) :
    IsMonHom (A.multiplication m) := by
  apply isMonHom_of_additive
  intro T x y
  rw [A.multiplication_apply,A.multiplication_apply,A.multiplication_apply,smul_add]
  rfl

variable [IsAlgClosed k] [CharZero k]

theorem sigmaMultiplicationEtale (A : AbelianVariety k) (m : ℤ) (hm : m ≠ 0) :
    Etale (A.multiplication m).left := by
  letI := sigmaMultiplicationMon A m
  apply differential_etale A A (A.multiplication m)
  have hn : (m : k) ≠ 0 := Int.cast_ne_zero.mpr hm
  constructor
  · intro u v h
    rw [sigmaDifferentialMultiple,sigmaDifferentialMultiple,
      ← Int.cast_smul_eq_zsmul k,← Int.cast_smul_eq_zsmul k] at h
    exact smul_right_injective _ hn h
  · intro u
    exact ⟨(m : k)⁻¹ • u,by rw [sigmaDifferentialMultiple,
      ← Int.cast_smul_eq_zsmul k,smul_inv_smul₀ hn]⟩

theorem sigmaMilneFiniteFlat (A : AbelianVariety k) : A.MilneFiniteFlat := by
  intro n hn
  have het := sigmaMultiplicationEtale A n (by omega)
  exact ⟨(augmented_isogeny A A (A.multiplication n)).1, inferInstance⟩

theorem sigmaMultiplePolar
    (multiple : ∀ (P X : AbelianVariety k) (i : X.variety ⟶ P.variety) [IsMonHom i],
      IsClosedImmersion i.left → ∃ (φ : P.variety ⟶ X.variety) (m : ℕ),
        IsMonHom φ ∧ 0 < m ∧ i ≫ φ = X.multiplication m) :
    ∀ (P X : AbelianVariety k) (i : X.variety ⟶ P.variety) [IsMonHom i],
      IsClosedImmersion i.left → ∃ (Y : AbelianVariety k) (φ : P.variety ⟶ Y.variety),
        IsMonHom φ ∧ IsFinite (i ≫ φ).left ∧ Surjective (i ≫ φ).left ∧ Etale (i ≫ φ).left := by
  intro P X i hi hc
  obtain ⟨φ,m,hφ,hm,he⟩ := multiple P X i hc
  refine ⟨X,φ,hφ,?_⟩
  rw [he]
  have het := sigmaMultiplicationEtale X m (by omega)
  exact ⟨(augmented_isogeny X X (X.multiplication m)).1,
    (augmented_isogeny X X (X.multiplication m)).2,het⟩

theorem sigmaComplementPolar
    (complement : ∀ (P X : AbelianVariety k) (i : X.variety ⟶ P.variety) [IsMonHom i],
      IsClosedImmersion i.left → ∃ (Z : AbelianVariety k) (j : X.variety ⟶ Z.variety)
        (p : Z.variety ⟶ X.variety) (q : Z.variety ⟶ P.variety),
          IsMonHom p ∧ IsMonHom q ∧ j ≫ p = 𝟙 _ ∧ j ≫ q = i ∧ Etale q.left) :
    ∀ (P X : AbelianVariety k) (i : X.variety ⟶ P.variety) [IsMonHom i],
      IsClosedImmersion i.left → ∃ (Y : AbelianVariety k) (φ : P.variety ⟶ Y.variety),
        IsMonHom φ ∧ IsFinite (i ≫ φ).left ∧ Surjective (i ≫ φ).left ∧ Etale (i ≫ φ).left := by
  apply sigmaMultiplePolar
  intro P X i hi hc
  obtain ⟨Z,j,p,q,hp,hq,hjp,hjq,het⟩ := complement P X i hc
  obtain ⟨hf,hs⟩ := augmented_isogeny Z P q
  obtain ⟨m,g,_,hm,hg,inv,_,_⟩ := quotient_isogeny_inverse Z P q
  refine ⟨g ≫ p,m,inferInstance,hm,?_⟩
  rw [← hjq,Category.assoc,← Category.assoc q,inv]
  apply positive_points_ext X
  intro x
  let y : Z.points := Additive.ofMul (x.toMul ≫ j)
  have hxy : mapPoints Z X p y = x := by
    apply Additive.toMul.injective
    change (x.toMul ≫ j) ≫ p = x.toMul
    rw [Category.assoc,hjp,Category.comp_id]
  rw [← Category.assoc x.toMul j]
  change y.toMul ≫ Z.multiplication m ≫ p = _
  rw [← Category.assoc,Z.multiplication_apply,X.multiplication_apply]
  exact congrArg Additive.toMul ((map_zsmul (mapPoints Z X p) (m : ℤ) y).trans
    (by rw [hxy]))

#print axioms sigmaMilneFiniteFlat
#print axioms sigmaComplementPolar

end Q484.Curve
