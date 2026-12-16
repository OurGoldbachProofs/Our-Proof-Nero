import Q484.Geometry.MonHom

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Q484.JointCrystal
open Q484.Geometry

variable {K : Type} [Field K] {G Y A T : Over (Spec (.of K))}
    [GrpObj G] [GrpObj Y] [GrpObj A] [GrpObj T]

private theorem curve_div_post {U : Over (Spec (.of K))}
    (a b : U ⟶ Y) (r : Y ⟶ A) [IsMonHom r] :
    (a / b) ≫ r = (a ≫ r) / (b ≫ r) := by
  let m : (U ⟶ Y) →* (U ⟶ A) :=
    { toFun := fun x => x ≫ r
      map_one' := MonObj.one_comp (X := U) r
      map_mul' := fun x y => MonObj.mul_comp x y r }
  exact map_div m a b

theorem curve_defect (f : G ⟶ Y) (p : G ⟶ A) (r : Y ⟶ A) (j : T ⟶ Y)
    [IsMonHom p] [IsMonHom r] (hf : f ≫ r = p)
    (dst : ∀ U (z : U ⟶ Y), z ≫ r = 1 → ∃ w, w ≫ j = z) :
    ∃ d : G ⨯ G ⟶ T, d ≫ j = ((prod.fst * prod.snd) ≫ f) /
      ((prod.fst ≫ f) * (prod.snd ≫ f)) := by
  apply dst
  rw [curve_div_post, Category.assoc, hf, MonObj.mul_comp, MonObj.mul_comp,
    Category.assoc, Category.assoc, hf, div_eq_mul_inv, mul_inv_cancel]

theorem curve_monHom_of_defect (f : G ⟶ Y) (j : T ⟶ Y) [IsMonHom j]
    (d : G ⨯ G ⟶ T)
    (hd : d ≫ j = ((prod.fst * prod.snd) ≫ f) / ((prod.fst ≫ f) * (prod.snd ≫ f)))
    (h : d = 1) : IsMonHom f := by
  rw [h, MonObj.one_comp] at hd
  have he := div_eq_one.mp hd.symm
  apply isMonHom_of_additive f
  intro U x y
  have hu := congrArg (fun a : G ⨯ G ⟶ Y => prod.lift x.toMul y.toMul ≫ a) he
  simp only [← Category.assoc, MonObj.comp_mul, prod.lift_fst, prod.lift_snd] at hu
  exact hu

end Q484.JointCrystal
