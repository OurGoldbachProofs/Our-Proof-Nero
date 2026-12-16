import Q484.Local.TangentPoint

open CategoryTheory AlgebraicGeometry Q484.Geometry

namespace Q484.Local

variable {K : Type*} [Field K] {A : Over (Spec (.of K))} {e : fieldSource K ⟶ A}
  (v : lieSpace A e) (U : A.left.Opens) (hU : IsAffineOpen U)
  (he : pointSupport A e ∈ U)

theorem tangentPoint_germ :
    Spec.map (A.left.presheaf.germ U (pointSupport A e) he ≫
      CommRingCat.ofHom (lieDualPoint v)) ≫ hU.fromSpec = tangentPoint v := by
  exact (Spec.map_comp_assoc (A.left.presheaf.germ U (pointSupport A e) he)
    (CommRingCat.ofHom (lieDualPoint v)) hU.fromSpec).trans
    (congrArg (fun f => Spec.map (CommRingCat.ofHom (lieDualPoint v)) ≫ f)
      (hU.fromSpecStalk_eq_fromSpecStalk he))

theorem tangentPoint_character (φ : Γ(A.left,U) ⟶ CommRingCat.of (DualNumber K))
    (hφ : Spec.map φ ≫ hU.fromSpec = tangentPoint v) (f : Γ(A.left,U)) :
    φ f = lieDualPoint v (A.left.presheaf.germ U (pointSupport A e) he f) := by
  have h : φ = A.left.presheaf.germ U (pointSupport A e) he ≫
      CommRingCat.ofHom (lieDualPoint v) := by
    apply Spec.map_injective
    apply (cancel_mono hU.fromSpec).mp
    exact hφ.trans (tangentPoint_germ v U hU he).symm
  exact congrArg (fun ψ : Γ(A.left,U) ⟶ CommRingCat.of (DualNumber K) => ψ f) h

include hU in
set_option backward.isDefEq.respectTransparency false in
theorem tangentPoint_section
    (ht : ⊤ ≤ (tangentPoint v) ⁻¹ᵁ U) (f : Γ(A.left,U)) :
    (Scheme.ΓSpecIso (.of (DualNumber K))).hom ((tangentPoint v).appLE U ⊤ ht f) =
      lieDualPoint v (A.left.presheaf.germ U (pointSupport A e) he f) := by
  refine tangentPoint_character v U hU he ((tangentPoint v).appLE U ⊤ ht ≫
    (Scheme.ΓSpecIso (.of (DualNumber K))).hom) ?_ f
  rw [Spec.map_comp, Category.assoc, IsAffineOpen.SpecMap_appLE_fromSpec (tangentPoint v)
    hU (isAffineOpen_top _) ht, IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv,
    ← Spec.map_comp_assoc, Iso.inv_hom_id, Spec.map_id, Category.id_comp]

end Q484.Local
