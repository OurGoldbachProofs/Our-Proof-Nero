import Q484.Curve.MixedContinuity
import Q484.TangentBase.Group

namespace Q484.Curve
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj
noncomputable section
variable {k K : Type} [Field k] [Field K] [Algebra k K]

section
variable (A : AbelianVariety K) (B : AbelianVariety k)
    (e : A.variety ≅ ambientBase B.variety K) [IsMonHom e.hom]

def modelPointEquiv : A.points ≃+ B.pointsOver K where
  toFun x := Additive.ofMul (ambientForgetPoint (x.toMul ≫ e.hom))
  invFun x := Additive.ofMul (ambientBasePoint x.toMul ≫ e.inv)
  left_inv x := by
    apply Additive.toMul.injective
    change ambientBasePoint (ambientForgetPoint (x.toMul ≫ e.hom)) ≫ e.inv = x.toMul
    rw [show ambientBasePoint (ambientForgetPoint (x.toMul ≫ e.hom)) = x.toMul ≫ e.hom
      from (ambientPointEquiv B.variety K).right_inv _, Category.assoc,
      e.hom_inv_id, Category.comp_id]
  right_inv x := by
    apply Additive.toMul.injective
    change ambientForgetPoint ((ambientBasePoint x.toMul ≫ e.inv) ≫ e.hom) = x.toMul
    rw [Category.assoc, e.inv_hom_id, Category.comp_id]
    exact (ambientPointEquiv B.variety K).left_inv _
  map_add' x y := by
    apply Additive.toMul.injective
    change ambientForgetPoint ((x.toMul * y.toMul) ≫ e.hom) =
      ambientForgetPoint (x.toMul ≫ e.hom) * ambientForgetPoint (y.toMul ≫ e.hom)
    rw [MonObj.mul_comp, ambientForgetPoint_mul]

def modelAction : DistribMulAction (K ≃ₐ[k] K) A.points :=
  let b := modelPointEquiv A B e
  { smul := fun g x => b.symm (g • b x)
    one_smul := fun x => by
      change b.symm ((1 : K ≃ₐ[k] K) • b x) = x
      rw [one_smul, b.symm_apply_apply]
    mul_smul := fun g h x => by
      change b.symm ((g*h) • b x) = b.symm (g • b (b.symm (h • b x)))
      rw [mul_smul, b.apply_symm_apply]
    smul_zero := fun g => by
      change b.symm (g • b 0) = 0
      rw [map_zero, smul_zero, map_zero]
    smul_add := fun g x y => by
      change b.symm (g • b (x+y)) = b.symm (g • b x) + b.symm (g • b y)
      rw [map_add, smul_add, map_add] }

def modelTwist (σ : K ≃ₐ[k] K) : A.variety.left ⟶ A.variety.left :=
  e.hom.left ≫ pullback.lift (pullback.fst B.variety.hom (fieldSpecMap k K))
    (pullback.snd _ _ ≫ (galoisArrow σ⁻¹).left) (by
      have hw : (galoisArrow σ⁻¹).left ≫ fieldSpecMap k K = fieldSpecMap k K :=
        Over.w (galoisArrow σ⁻¹)
      rw [Category.assoc, hw, pullback.condition]) ≫ e.inv.left

theorem modelTwist_base (σ : K ≃ₐ[k] K) :
    modelTwist A B e σ ≫ A.variety.hom = A.variety.hom ≫ (galoisArrow σ⁻¹).left := by
  have hi : e.inv.left ≫ A.variety.hom = pullback.snd B.variety.hom (fieldSpecMap k K) :=
    Over.w e.inv
  have hh : e.hom.left ≫ pullback.snd B.variety.hom (fieldSpecMap k K) = A.variety.hom :=
    Over.w e.hom
  rw [modelTwist, Category.assoc, Category.assoc, hi, pullback.lift_snd,
    ← Category.assoc, hh]

set_option maxHeartbeats 1500000 in
theorem modelTwist_point (σ : K ≃ₐ[k] K) (x : A.points) :
    letI := modelAction A B e
    (σ • x).toMul.left = (galoisArrow σ).left ≫ x.toMul.left ≫ modelTwist A B e σ := by
  letI := modelAction A B e
  have hinv : (galoisArrow σ).left ≫ (galoisArrow σ⁻¹).left = 𝟙 _ := by
    change (galoisArrow σ ≫ galoisArrow σ⁻¹).left = _
    rw [← galoisArrow_mul, mul_inv_cancel, galoisArrow_one]
    rfl
  have hh : e.hom.left ≫ pullback.snd B.variety.hom (fieldSpecMap k K) = A.variety.hom :=
    Over.w e.hom
  change (ambientBasePoint (galoisArrow σ ≫ ambientForgetPoint (x.toMul ≫ e.hom))).left ≫
    e.inv.left = _
  unfold modelTwist
  rw [← Category.assoc e.hom.left, ← Category.assoc x.toMul.left, ← Category.assoc]
  apply congrArg (fun f => f ≫ e.inv.left)
  apply pullback.hom_ext
  · rw [ambientBasePoint_fst]
    simp only [Category.assoc, pullback.lift_fst]
    rfl
  · rw [ambientBasePoint_snd]
    have hx : x.toMul.left ≫ A.variety.hom = 𝟙 _ := Over.w x.toMul
    simp only [Category.assoc, pullback.lift_snd, ← Category.assoc e.hom.left
      (pullback.snd B.variety.hom (fieldSpecMap k K)), hh, ← Category.assoc x.toMul.left
      A.variety.hom, hx, Category.id_comp, hinv]
    rfl

theorem modelPointEquiv_smul (σ : K ≃ₐ[k] K) (x : A.points) :
    letI := modelAction A B e
    modelPointEquiv A B e (σ • x) = σ • modelPointEquiv A B e x :=
  (modelPointEquiv A B e).apply_symm_apply _
end

theorem mixedModel_semilinear {J : Type} (A : J → AbelianVariety K)
    (B : J → AbelianVariety k) (e : ∀ j, (A j).variety ≅ ambientBase (B j).variety K)
    [∀ j, IsMonHom (e j).hom] :
    letI : ∀ j, DistribMulAction (K ≃ₐ[k] K) (A j).points := fun j => modelAction (A j) (B j) (e j)
    ∀ σ : K ≃ₐ[k] K, ∃ (baseIn baseOut : Spec (.of K) ⟶ Spec (.of K)),
      baseIn ≫ baseOut = 𝟙 _ ∧
      ∃ f : ∀ j, (A j).variety.left ⟶ (A j).variety.left,
        (∀ j, f j ≫ (A j).variety.hom = (A j).variety.hom ≫ baseOut) ∧
        ∀ j (x : (A j).points), (σ • x).toMul.left = baseIn ≫ x.toMul.left ≫ f j := by
  intro σ
  refine ⟨(galoisArrow σ).left, (galoisArrow σ⁻¹).left, ?_,
    fun j => modelTwist (A j) (B j) (e j) σ,
    fun j => modelTwist_base (A j) (B j) (e j) σ,
    fun j => modelTwist_point (A j) (B j) (e j) σ⟩
  change (galoisArrow σ ≫ galoisArrow σ⁻¹).left = _
  rw [← galoisArrow_mul, mul_inv_cancel, galoisArrow_one]
  rfl

theorem mixedModel_continuous {J : Type} (A : J → AbelianVariety K) (P : AbelianVariety K)
    (π : ∀ j, P.variety ⟶ (A j).variety) [∀ j, IsMonHom (π j)]
    (h : IsLimit (Fan.mk (f := fun j => (A j).variety) P.variety π))
    (B : J → AbelianVariety k) (e : ∀ j, (A j).variety ≅ ambientBase (B j).variety K)
    [∀ j, IsMonHom (e j).hom] :
    letI := schemePointZariski P.variety
    letI : ∀ j, DistribMulAction (K ≃ₐ[k] K) (A j).points := fun j => modelAction (A j) (B j) (e j)
    letI := mixedAction A P π h (K ≃ₐ[k] K)
    ∀ σ : K ≃ₐ[k] K, Continuous (fun t : P.points => σ • t) := by
  letI : ∀ j, DistribMulAction (K ≃ₐ[k] K) (A j).points := fun j => modelAction (A j) (B j) (e j)
  intro σ
  refine mixedAction_continuous A P π h _ σ (galoisArrow σ).left (galoisArrow σ⁻¹).left
    ?_ (fun j => modelTwist (A j) (B j) (e j) σ)
    (fun j => modelTwist_base (A j) (B j) (e j) σ)
    (fun j => modelTwist_point (A j) (B j) (e j) σ)
  change (galoisArrow σ ≫ galoisArrow σ⁻¹).left = _
  rw [← galoisArrow_mul, mul_inv_cancel, galoisArrow_one]
  rfl

end
end Q484.Curve
