import Q484.Geometry.Abelian

namespace Q484.Curve
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open CategoryTheory.MonoidalCategory
open scoped CategoryTheory.MonObj
noncomputable section

variable {Ω : Type} [Field Ω] {W E : Over (Spec (.of Ω))}
    [GrpObj W] [IsCommMonObj W] [GrpObj E] [IsCommMonObj E]
    (p : Fin 5 → (W ⟶ E))
    (hp : IsLimit (Fan.mk (f := fun _ : Fin 5 => E) W p))

private def axisEntry (E : Over (Spec (.of Ω))) [GrpObj E] (j i : Fin 5) : E ⟶ E :=
  if j = i then 𝟙 E else 1

private instance axisEntry_hom (j i : Fin 5) : IsMonHom (axisEntry E j i) := by
  unfold axisEntry
  split
  · infer_instance
  · rw [CategoryTheory.Hom.one_def]
    infer_instance

def weilAxis (j : Fin 5) : E ⟶ W :=
  Fan.IsLimit.lift hp (fun i => axisEntry E j i * (axisEntry E 0 i)⁻¹)

theorem weilAxis_proj (j i : Fin 5) :
    weilAxis p hp j ≫ p i =
      (if j = i then 𝟙 E else 1) * (if 0 = i then 𝟙 E else 1)⁻¹ :=
  Fan.IsLimit.fac hp (fun k => axisEntry E j k * (axisEntry E 0 k)⁻¹) i

instance weilAxis_isMonHom [∀ i, IsMonHom (p i)] (j : Fin 5) :
    IsMonHom (weilAxis p hp j) := by
  have h (i : Fin 5) : IsMonHom (weilAxis p hp j ≫ p i) := by
    rw [weilAxis_proj]
    change IsMonHom (axisEntry E j i * (axisEntry E 0 i)⁻¹)
    rw [CategoryTheory.Hom.mul_def]
    infer_instance
  constructor
  · apply Fan.IsLimit.hom_ext hp
    intro i
    change (_ ≫ _) ≫ p i = _ ≫ p i
    rw [Category.assoc, IsMonHom.one_hom (p i)]
    exact IsMonHom.one_hom (weilAxis p hp j ≫ p i)
  · apply Fan.IsLimit.hom_ext hp
    intro i
    change (_ ≫ _) ≫ p i = (_ ≫ _) ≫ p i
    rw [Category.assoc, Category.assoc, IsMonHom.mul_hom (p i),
      tensorHom_comp_tensorHom_assoc]
    exact IsMonHom.mul_hom (weilAxis p hp j ≫ p i)

theorem weilAxis_trace (f : W ⟶ E) (hf : f = ∏ i, p i) (j : Fin 5) :
    weilAxis p hp j ≫ f = 1 := by
  let c : (W ⟶ E) →* (E ⟶ E) :=
    { toFun := fun g => weilAxis p hp j ≫ g
      map_one' := MonObj.comp_one _
      map_mul' := fun g k => MonObj.comp_mul _ g k }
  rw [hf]
  change c (∏ i, p i) = 1
  rw [map_prod]
  change (∏ i, weilAxis p hp j ≫ p i) = 1
  simp only [weilAxis_proj, Finset.prod_mul_distrib, Finset.prod_inv_distrib]
  simp

end
end Q484.Curve

