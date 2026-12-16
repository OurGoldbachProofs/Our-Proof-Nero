import Q484.Geometry.Universal
import Q484.Geometry.MonHom

namespace Q484.JointCrystal
open CategoryTheory AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj

variable {K : Type} [Field K] {A : AbelianVariety K} (E F : VectorExtension A)

theorem curveBoxGermUniversalHom (hE : E.universal) :
    ∃ (f : E.total ⟶ F.total) (j : E.points →+ F.points),
      IsMonHom f ∧ f ≫ F.projection = E.projection ∧
      (∀ x, (j x).toMul = x.toMul ≫ f) ∧
      ∀ x, F.project (fieldSource K) (j x) = E.project (fieldSource K) x := by
  obtain ⟨f,⟨hf,ha⟩,_⟩ := hE F
  let j : E.points →+ F.points := AddMonoidHom.mk'
    (fun x : E.points => Additive.ofMul (x.toMul ≫ f))
    (fun x y => congrArg Additive.ofMul (ha (fieldSource K) x y))
  refine ⟨f,j,isMonHom_of_additive f ha,hf,fun _ => rfl,?_⟩
  intro x
  exact congrArg Additive.ofMul ((Category.assoc x.toMul f F.projection).trans
    (congrArg (fun g => x.toMul ≫ g) hf))

private theorem germUniversalEnd (hE : E.universal) (f : E.total ⟶ E.total)
    [IsMonHom f] (hf : f ≫ E.projection = E.projection) : f = 𝟙 E.total := by
  apply (hE E).unique
  · exact ⟨hf,fun _ x y => MonObj.mul_comp x.toMul y.toMul f⟩
  · exact ⟨Category.id_comp _,fun _ x y => MonObj.mul_comp x.toMul y.toMul (𝟙 E.total)⟩

theorem curveBoxGermUniversalIso (hE : E.universal) (hF : F.universal) :
    ∃ (f : E.total ≅ F.total) (j : E.points ≃+ F.points),
      IsMonHom f.hom ∧ IsMonHom f.inv ∧ f.hom ≫ F.projection = E.projection ∧
      (∀ x, (j x).toMul = x.toMul ≫ f.hom) ∧
      ∀ x, F.project (fieldSource K) (j x) = E.project (fieldSource K) x := by
  obtain ⟨f,j,hf,pf,ej,pj⟩ := curveBoxGermUniversalHom E F hE
  obtain ⟨g,k,hg,pg,ek,_⟩ := curveBoxGermUniversalHom F E hF
  have fg := germUniversalEnd E hE (f ≫ g) (by rw [Category.assoc,pg,pf])
  have gf := germUniversalEnd F hF (g ≫ f) (by rw [Category.assoc,pf,pg])
  have kj : Function.LeftInverse k j := by
    intro x
    apply Additive.toMul.injective
    rw [ek,ej,Category.assoc,fg,Category.comp_id]
  have jk : Function.RightInverse k j := by
    intro x
    apply Additive.toMul.injective
    rw [ej,ek,Category.assoc,gf,Category.comp_id]
  let e : E.points ≃+ F.points :=
    { toFun := j
      invFun := k
      left_inv := kj
      right_inv := jk
      map_add' := j.map_add }
  exact ⟨⟨f,g,fg,gf⟩,e,hf,hg,pf,ej,pj⟩

end Q484.JointCrystal

