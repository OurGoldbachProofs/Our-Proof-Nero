import Q484.Curve.MixedJacobian
import Q484.Curve.DifferentialRing
import Q484.Geometry.MonHom

namespace Q484.Curve
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Rank Q484.Local Q484.Spread
open scoped CategoryTheory.MonObj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
variable {k : Type} [Field k]

private theorem selectorDifferentialMultiple (A : AbelianVariety k) (m : ℤ)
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

private theorem selectorMultiplicationMon (A : AbelianVariety k) (m : ℤ) :
    IsMonHom (A.multiplication m) := by
  apply isMonHom_of_additive
  intro T x y
  rw [A.multiplication_apply,A.multiplication_apply,A.multiplication_apply,smul_add]
  rfl

private theorem selectorDiffCongr (A B : AbelianVariety k) {f g : A.variety ⟶ B.variety}
    [IsMonHom f] [IsMonHom g] (h : f = g) :
    factorDifferential B A f = factorDifferential B A g := by subst g; rfl

variable {F I : Type} [Field F] (d e : I → ℕ) (A₀ : AbelianVariety F)
    {g : ℕ} (C₀ : A₀.parameters (Fin g)) (good₀ : A₀.goodParameters C₀)
    (A : I → AbelianVariety F)
    (C : ∀ i, (A i).parameters (Fin (d i))) (good : ∀ i, (A i).goodParameters (C i))
    (π : ∀ i, Fin (e i) → (A₀.variety ⟶ (A i).variety)) [∀ i b, IsMonHom (π i b)]
    (J : (Fin g → F) ≃ₗ[F] (∀ i, Fin (e i) → Fin (d i) → F))
    (hJ : ∀ k i b l, J (Pi.single k 1) i b l =
      (A₀.trivialExtension.coordinateMatrix C₀
        (A₀.trivial_goodParameters C₀ good₀) ((C i).pull (π i b)
          (MonObj.one_comp (X := fieldSource F) (π i b)))) l k)

include hJ in
theorem stollJacobianLie (v : lieSpace A₀.variety A₀.origin) (i : I) (b : Fin (e i)) :
    J (lieParameterEquiv A₀ C₀ good₀ v) i b =
      lieParameterEquiv (A i) (C i) (good i) (factorDifferential (A i) A₀ (π i b) v) := by
  let E := lieParameterEquiv A₀ C₀ good₀
  let D := lieParameterEquiv (A i) (C i) (good i)
  let L : (Fin g → F) →ₗ[F] (Fin (d i) → F) := {
    toFun x := J x i b
    map_add' := by intros; rw [map_add]; rfl
    map_smul' := by intros; rw [map_smul]; rfl }
  have eq : L = D.toLinearMap.comp
      ((factorDifferential (A i) A₀ (π i b)).comp E.symm.toLinearMap) := by
    apply (Pi.basisFun F (Fin g)).ext
    intro k
    rw [Pi.basisFun_apply]
    funext l
    let w := A₀.trivialExtension.coordinateVector C₀ (A₀.trivial_goodParameters C₀ good₀) k
    have hw : E.symm (Pi.single k 1) = w := by
      apply E.injective
      rw [LinearEquiv.apply_symm_apply]
      exact (A₀.trivialExtension.coordinateVector_spec C₀ (A₀.trivial_goodParameters C₀ good₀) k).symm
    change J (Pi.single k 1) i b l =
      D (factorDifferential (A i) A₀ (π i b) (E.symm (Pi.single k 1))) l
    rw [hJ,hw]
    exact (factorGermEval A₀ (A i) (π i b) (C i) w l).symm
  change L (E v) = _
  rw [eq]
  change D (factorDifferential (A i) A₀ (π i b) (E.symm (E v))) = _
  rw [LinearEquiv.symm_apply_apply]

include hJ good in
theorem stollSelectorLie (r : A₀.variety ⟶ A₀.variety) [IsMonHom r]
    (S : I → Prop) [DecidablePred S] (t : ℤ)
    (hr : ∀ i b, r ≫ π i b = if S i then A₀.multiplication t ≫ π i b else 1)
    (v : lieSpace A₀.variety A₀.origin) (i : I) (b : Fin (e i)) :
    J (lieParameterEquiv A₀ C₀ good₀ (factorDifferential A₀ A₀ r v)) i b =
      if S i then t • J (lieParameterEquiv A₀ C₀ good₀ v) i b else 0 := by
  have h := hr i b
  have jac := stollJacobianLie d e A₀ C₀ good₀ A C good π J hJ
  rw [jac,jac]
  change lieParameterEquiv (A i) (C i) (good i)
    (((factorDifferential (A i) A₀ (π i b)).comp (factorDifferential A₀ A₀ r)) v) = _
  have he := factorDifferential_comp A₀ A₀ (A i) r (π i b)
  by_cases hi : S i
  · rw [if_pos hi] at h ⊢
    letI := selectorMultiplicationMon A₀ t
    rw [selectorDiffCongr A₀ (A i) h,factorDifferential_comp] at he
    rw [← he,LinearMap.comp_apply,selectorDifferentialMultiple,
      map_zsmul,map_zsmul]
  · rw [if_neg hi] at h ⊢
    have inst : IsMonHom (1 : A₀.variety ⟶ (A i).variety) :=
      h ▸ (inferInstance : IsMonHom (r ≫ π i b))
    rw [selectorDiffCongr A₀ (A i) h,factorDifferential_zero] at he
    rw [← he,LinearMap.zero_apply,map_zero]

end Q484.Curve
