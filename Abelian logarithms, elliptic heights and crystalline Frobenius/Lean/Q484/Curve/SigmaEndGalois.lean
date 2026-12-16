import Q484.Curve.SigmaFieldInclusion
import Q484.Curve.ModelConjugate
import Q484.Curve.PositivePoints

namespace Q484.Curve
open CategoryTheory Q484.Geometry Q484.Rank
open scoped CategoryTheory.MonObj TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 180000
set_option maxHeartbeats 3000000
variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsAlgClosed F]
    (A : AbelianVariety F) (B : AbelianVariety k)
    (iso : A.variety ≅ ambientBase B.variety F) [IsMonHom iso.hom] [IsMonHom iso.inv]

local notation "E" => ℚ ⊗[ℤ] fieldEndRing A F
local notation "G" => F ≃ₐ[k] F

private theorem sigma_end_ext (f g : A.variety ⟶ A.variety) [IsMonHom f] [IsMonHom g]
    (h : ∀ x, mapPoints A A f x = mapPoints A A g x) : f = g :=
  positive_points_ext A f g (fun x => congrArg Additive.toMul (h x))

private theorem sigma_end_conjugate [CharZero F] (ff : A.MilneFiniteFlat) (σ : G) :
    letI := modelAction A B iso
    ∃ r : E →ₐ[ℚ] E, ∀ (f g : A.variety ⟶ A.variety) [IsMonHom f] [IsMonHom g],
      mapPoints A A g = conjugateAdd σ (mapPoints A A f) →
      r (rationalTensor _ (fieldEnd A F f)) = rationalTensor _ (fieldEnd A F g) := by
  letI := modelAction A B iso
  choose c mc hc using fun (f : A.variety ⟶ A.variety) (hf : IsMonHom f) =>
    modelConjugate A A B B iso iso f σ
  letI := mc
  have ev (f : A.variety ⟶ A.variety) [hf : IsMonHom f] (x : A.points) :
      mapPoints A A (c f hf) x = σ • mapPoints A A f (σ⁻¹ • x) :=
    DFunLike.congr_fun (hc f hf) x
  have idp (x : A.points) : mapPoints A A (𝟙 _) x = x :=
    congrArg Additive.ofMul (Category.comp_id x.toMul)
  have addp (f g : A.variety ⟶ A.variety) [IsMonHom f] [IsMonHom g] [IsMonHom (f*g)]
      (x : A.points) : mapPoints A A (f*g) x = mapPoints A A f x + mapPoints A A g x :=
    congrArg Additive.ofMul (MonObj.comp_mul x.toMul f g)
  have mulp (f g : A.variety ⟶ A.variety) [IsMonHom f] [IsMonHom g] (x : A.points) :
      mapPoints A A (g ≫ f) x = mapPoints A A f (mapPoints A A g x) :=
    congrArg Additive.ofMul (Category.assoc x.toMul g f).symm
  have one : c (𝟙 _) inferInstance = 𝟙 _ := by
    apply sigma_end_ext
    intro x
    rw [ev,idp,idp,smul_inv_smul]
  have add (f g : A.variety ⟶ A.variety) [hf : IsMonHom f] [hg : IsMonHom g] [h : IsMonHom (f*g)] :
      c (f*g) h = c f hf * c g hg := by
    have : IsMonHom (c f hf * c g hg) := by rw [CategoryTheory.Hom.mul_def]; infer_instance
    apply sigma_end_ext
    intro x
    rw [ev,addp,smul_add,addp,ev,ev]
  have mul (f g : A.variety ⟶ A.variety) [hf : IsMonHom f] [hg : IsMonHom g] :
      c (g ≫ f) inferInstance = c g hg ≫ c f hf := by
    apply sigma_end_ext
    intro x
    rw [ev,mulp,mulp,ev,ev,inv_smul_smul]
  obtain ⟨u,hu⟩ : ∃ u : fieldEndRing A F →+* fieldEndRing A F,
      ∀ (f : A.variety ⟶ A.variety) [hf : IsMonHom f], u (fieldEnd A F f) = fieldEnd A F (c f hf) := by
    refine fieldEndRepresentation A F (geometricEndDivisible A ff)
      (fun f hf => fieldEnd A F (c f hf)) ?_ ?_ ?_
    · apply Subtype.ext
      apply AddMonoidHom.ext
      intro x
      change Additive.ofMul (x.toMul ≫ c (𝟙 _) _) = x
      rw [one,Category.comp_id]
      rfl
    · intro f g hf hg h
      apply Subtype.ext
      apply AddMonoidHom.ext
      intro x
      change Additive.ofMul (x.toMul ≫ c (f*g) h) =
        Additive.ofMul (x.toMul ≫ c f hf) + Additive.ofMul (x.toMul ≫ c g hg)
      rw [add,MonObj.comp_mul]
      rfl
    · intro f g hf hg
      apply Subtype.ext
      apply AddMonoidHom.ext
      intro x
      change Additive.ofMul (x.toMul ≫ c (g ≫ f) _) =
        Additive.ofMul ((x.toMul ≫ c g hg) ≫ c f hf)
      rw [mul,Category.assoc]
  refine ⟨Algebra.TensorProduct.map (AlgHom.id ℚ ℚ) u.toIntAlgHom,?_⟩
  intro f g hf hg eq
  have e : c f hf = g := sigma_end_ext A _ _ (fun x => DFunLike.congr_fun ((hc f hf).trans eq.symm) x)
  subst g
  rw [← hu]
  rfl

private theorem sigma_end_den (x : E) :
    ∃ (a : ℤ) (_ : a ≠ 0) (f : A.variety ⟶ A.variety) (_ : IsMonHom f),
      a • x = rationalTensor _ (fieldEnd A F f) := by
  obtain ⟨a,ha,y,hy⟩ := rationalTensor_denominator x
  obtain ⟨f,hf,rfl⟩ := fieldEnd_surjective A F y
  exact ⟨a,ha,f,hf,hy⟩

private theorem sigma_end_cancel {x y : E} {a : ℤ} (ha : a ≠ 0) (h : a • x = a • y) : x = y := by
  rw [← Int.cast_smul_eq_zsmul ℚ,← Int.cast_smul_eq_zsmul ℚ] at h
  exact smul_right_injective _ (Int.cast_ne_zero.mpr ha : (a : ℚ) ≠ 0) h

theorem sigmaEndAction [CharZero F] (ff : A.MilneFiniteFlat) :
    letI := modelAction A B iso
    ∃ act : G →* (E ≃ₐ[ℚ] E), ∀ (σ : G) (f g : A.variety ⟶ A.variety)
      [IsMonHom f] [IsMonHom g], mapPoints A A g = conjugateAdd σ (mapPoints A A f) →
      act σ (rationalTensor _ (fieldEnd A F f)) = rationalTensor _ (fieldEnd A F g) := by
  letI := modelAction A B iso
  choose r hr using sigma_end_conjugate A B iso ff
  have one (x : E) : r 1 x = x := by
    obtain ⟨a,ha,f,hf,h⟩ := sigma_end_den A x
    apply sigma_end_cancel A ha
    rw [← map_zsmul,h]
    exact hr 1 f f (conjugateAdd_one _).symm
  have mul (σ τ : G) (x : E) : r (σ*τ) x = r σ (r τ x) := by
    obtain ⟨a,ha,f,hf,h⟩ := sigma_end_den A x
    obtain ⟨g,hg,eg⟩ := modelConjugate A A B B iso iso f τ
    obtain ⟨t,ht,et⟩ := modelConjugate A A B B iso iso g σ
    apply sigma_end_cancel A ha
    rw [← map_zsmul,← map_zsmul,← map_zsmul,h,hr τ f g eg,hr σ g t et]
    apply hr
    rw [et,eg,conjugateAdd_mul]
  have bij (σ : G) : Function.Bijective (r σ) := by
    constructor
    · intro x y h
      have he := congrArg (r σ⁻¹) h
      rwa [← mul,← mul,inv_mul_cancel,one,one] at he
    · intro x
      exact ⟨r σ⁻¹ x,by rw [← mul,mul_inv_cancel,one]⟩
  let act : G →* (E ≃ₐ[ℚ] E) :=
    { toFun := fun σ => AlgEquiv.ofBijective (r σ) (bij σ)
      map_one' := AlgEquiv.ext one
      map_mul' := fun σ τ => AlgEquiv.ext (mul σ τ) }
  exact ⟨act,hr⟩

theorem sigmaEndGalois [CharZero k] [CharZero F] [Algebra.IsAlgebraic k F]
    (ff : A.MilneFiniteFlat)
    (inc : (ℚ ⊗[ℤ] fieldEndRing B F) →ₐ[ℚ] E)
    (hinc : ∀ (f : B.variety ⟶ B.variety) [IsMonHom f],
      inc (rationalTensor _ (fieldEnd B F f)) = rationalTensor _ (fieldEnd A F (fieldEndLift A B iso f))) :
    letI := modelAction A B iso
    ∃ act : G →* (E ≃ₐ[ℚ] E), (∀ (σ : G) (f g : A.variety ⟶ A.variety)
      [IsMonHom f] [IsMonHom g], mapPoints A A g = conjugateAdd σ (mapPoints A A f) →
      act σ (rationalTensor _ (fieldEnd A F f)) = rationalTensor _ (fieldEnd A F g)) ∧
      ∀ x, (∀ σ, act σ x = x) ↔ x ∈ inc.range := by
  letI := modelAction A B iso
  obtain ⟨act,hact⟩ := sigmaEndAction A B iso ff
  refine ⟨act,hact,fun x => ⟨?_,?_⟩⟩
  · intro fixed
    obtain ⟨a,ha,f,hf,h⟩ := sigma_end_den A x
    have he (σ : G) (t : A.points) : mapPoints A A f (σ • t) = σ • mapPoints A A f t := by
      obtain ⟨g,hg,eg⟩ := modelConjugate A A B B iso iso f σ
      have eq : f = g := by
        apply fieldEndFaithful A F (geometricEndDivisible A ff)
        rw [← hact σ f g eg,← h,map_zsmul,fixed]
      subst g
      have e := DFunLike.congr_fun eg (σ • t)
      change mapPoints A A f (σ • t) = σ • mapPoints A A f (σ⁻¹ • σ • t) at e
      rwa [inv_smul_smul] at e
    obtain ⟨g,hg,eg⟩ := modelHomDescent (fun _ : Unit => A) (fun _ : Unit => B)
      (fun _ => iso) () () f he
    have eq : f = fieldEndLift A B iso g := by
      apply sigma_end_ext
      intro t
      apply (modelPointEquiv A B iso).injective
      apply Additive.toMul.injective
      exact (eg t).trans (modelPointEquiv_natural A B iso A B iso
        (fieldEndLift A B iso g) g (by simp [fieldEndLift,Category.assoc]) t).symm
    refine ⟨(a : ℚ)⁻¹ • rationalTensor _ (fieldEnd B F g),?_⟩
    change inc ((a : ℚ)⁻¹ • rationalTensor _ (fieldEnd B F g)) = x
    subst f
    rw [map_smul,hinc,← h,← Int.cast_smul_eq_zsmul ℚ,
      inv_smul_smul₀ (Int.cast_ne_zero.mpr ha)]
  · rintro ⟨y,rfl⟩ σ
    change act σ (inc y) = inc y
    obtain ⟨a,ha,z,hz⟩ := rationalTensor_denominator y
    obtain ⟨g,hg,rfl⟩ := fieldEnd_surjective B F z
    apply sigma_end_cancel A ha
    rw [← map_zsmul,← map_zsmul,hz,hinc]
    apply hact
    apply AddMonoidHom.ext
    intro t
    let f := fieldEndLift A B iso g
    have e : mapPoints A A f (σ • (σ⁻¹ • t)) = σ • mapPoints A A f (σ⁻¹ • t) :=
      modelMap_equivariant A B iso A B iso f g (by simp [f,fieldEndLift,Category.assoc]) σ _
    rw [smul_inv_smul] at e
    exact e

end Q484.Curve
