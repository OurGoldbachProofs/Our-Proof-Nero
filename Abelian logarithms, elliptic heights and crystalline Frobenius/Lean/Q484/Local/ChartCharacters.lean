import Q484.Local.ChartBridge

open CategoryTheory AlgebraicGeometry Q484.Geometry

namespace Q484.Local

attribute [local instance] chartAlgebra

set_option backward.isDefEq.respectTransparency false in
theorem chartEvaluation_surjective {K : Type*} [NormedField K]
    {ρ : Type*} [Fintype ρ] {A : Over (Spec (.of K))} {e : fieldSource K ⟶ A}
    (C : RegularChart A e ρ) (hU : IsAffineOpen C.U) :
    Function.Surjective (fun x : {x : fieldSource K ⟶ A // pointSupport A x ∈ C.U} =>
      chartEvaluation C x.1 x.2) := by
  intro g
  let φ : Γ(A.left, C.U) ⟶ CommRingCat.of K := CommRingCat.ofHom g.toRingHom
  let f := Spec.map φ ≫ hU.fromSpec
  have hbase : (Scheme.ΓSpecIso (.of K)).inv ≫
      A.hom.appLE ⊤ C.U (by simp) ≫ φ = 𝟙 _ := by
    ext a
    exact g.commutes a
  have hf : f ≫ A.hom = 𝟙 _ := by
    unfold f
    rw [Category.assoc, ← IsAffineOpen.SpecMap_appLE_fromSpec A.hom
      (isAffineOpen_top _) hU (by simp), IsAffineOpen.fromSpec_top,
      Scheme.isoSpec_Spec_inv, ← Spec.map_comp, ← Spec.map_comp, Category.assoc,
      hbase, Spec.map_id]
  let x : fieldSource K ⟶ A := Over.homMk f hf
  have hx : pointSupport A x ∈ C.U := by
    change hU.fromSpec (Spec.map φ (⊥ : PrimeSpectrum K)) ∈ (C.U : Set A.left)
    rw [← hU.range_fromSpec]
    exact Set.mem_range_self _
  refine ⟨⟨x, hx⟩, ?_⟩
  have he : ⊤ ≤ f ⁻¹ᵁ C.U := by
    intro y _
    change hU.fromSpec (Spec.map φ y) ∈ (C.U : Set A.left)
    rw [← hU.range_fromSpec]
    exact Set.mem_range_self _
  have heval : f.appLE C.U ⊤ he ≫ (Scheme.ΓSpecIso (.of K)).hom = φ := by
    apply Spec.map_injective
    apply (cancel_mono hU.fromSpec).mp
    rw [Spec.map_comp, Category.assoc, IsAffineOpen.SpecMap_appLE_fromSpec f hU
      (isAffineOpen_top _) he, IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv,
      ← Spec.map_comp_assoc, Iso.inv_hom_id, Spec.map_id, Category.id_comp]
  apply AlgHom.ext
  intro a
  exact congrArg (fun ψ : Γ(A.left, C.U) ⟶ CommRingCat.of K => ψ a) heval

end Q484.Local
