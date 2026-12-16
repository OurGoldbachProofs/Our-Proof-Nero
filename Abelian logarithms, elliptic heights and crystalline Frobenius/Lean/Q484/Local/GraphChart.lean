import Q484.Local.GraphClosure
import Q484.Local.TranslationSquare

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry
open scoped TensorProduct CategoryTheory.MonObj

namespace Q484.Local
noncomputable section
attribute [local instance] chartAlgebra

universe u
variable {K : Type u} [NormedField K] {ρ σ : Type*} [Fintype ρ] [Fintype σ]
    {A : Over (Spec (.of K))} [GrpObj A] {e d : fieldSource K ⟶ A}
    (C : RegularChart A e ρ) (D : RegularChart A d σ)
    (hC : IsAffineOpen C.U) (hD : IsAffineOpen D.U)

set_option backward.isDefEq.respectTransparency false in
theorem chartSpec_eval {R : Type u} [CommRing R] [Algebra K R]
    (i : Γ(A.left, C.U) →ₐ[K] R) (ev : R →ₐ[K] K)
    (x : fieldSource K ⟶ A) (hx : pointSupport A x ∈ C.U)
    (hi : ∀ a, ev (i a) = chartEvaluation C x hx a) :
    Spec.map (CommRingCat.ofHom ev.toRingHom) ≫
      Spec.map (CommRingCat.ofHom i.toRingHom) ≫ hC.fromSpec = x.left := by
  let f : Spec (.of K) ⟶ A.left := x.left
  have he : ⊤ ≤ f ⁻¹ᵁ C.U := by
    intro y _
    change f y ∈ C.U
    rw [show y = (⊥ : PrimeSpectrum K) from Subsingleton.elim _ _]
    exact hx
  have h : CommRingCat.ofHom i.toRingHom ≫ CommRingCat.ofHom ev.toRingHom =
      f.appLE C.U ⊤ he ≫ (Scheme.ΓSpecIso (.of K)).hom := by
    ext a
    exact hi a
  rw [← Spec.map_comp_assoc, h, Spec.map_comp, Category.assoc,
    IsAffineOpen.SpecMap_appLE_fromSpec f hC (isAffineOpen_top _) he,
    IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv,
    ← Spec.map_comp_assoc, Iso.inv_hom_id, Spec.map_id, Category.id_comp]

set_option maxHeartbeats 800000

def graphTensorEval (x z : fieldSource K ⟶ A)
    (hx : pointSupport A x ∈ C.U) (hz : pointSupport A z ∈ D.U) : (Γ(A.left, C.U) ⊗[K] Γ(A.left, D.U)) →ₐ[K] K :=
  Algebra.TensorProduct.lift (chartEvaluation C x hx) (chartEvaluation D z hz)
    (fun _ _ => Commute.all _ _)

def graphChart (f : A ⟶ A) :
    Spec (.of (Γ(A.left, C.U) ⊗[K] Γ(A.left, D.U))) ⟶ pullback (f.left ≫ A.hom) A.hom :=
  let i : Γ(A.left, C.U) →ₐ[K] (Γ(A.left, C.U) ⊗[K] Γ(A.left, D.U)) := Algebra.TensorProduct.includeLeft
  let j : Γ(A.left, D.U) →ₐ[K] (Γ(A.left, C.U) ⊗[K] Γ(A.left, D.U)) := Algebra.TensorProduct.includeRight
  pullback.lift (Spec.map (CommRingCat.ofHom i.toRingHom) ≫ hC.fromSpec)
    (Spec.map (CommRingCat.ofHom j.toRingHom) ≫ hD.fromSpec) (by
      rw [Over.w f, Category.assoc, Category.assoc, chartBase_fromSpec C hC,
        chartBase_fromSpec D hD]
      exact (Over.w (chartPull i)).trans (Over.w (chartPull j)).symm)

set_option backward.isDefEq.respectTransparency false in
theorem graphChart_points (f : A ⟶ A) (x z : fieldSource K ⟶ A)
    (hx : pointSupport A x ∈ C.U) (hz : pointSupport A z ∈ D.U) :
    let a := Spec.map (CommRingCat.ofHom (graphTensorEval C D x z hx hz).toRingHom) ≫
      graphChart C D hC hD f
    a ≫ pullback.fst (f.left ≫ A.hom) A.hom = x.left ∧
    a ≫ pullback.snd (f.left ≫ A.hom) A.hom = z.left := by
  dsimp only [graphChart]
  rw [Category.assoc, pullback.lift_fst, Category.assoc, pullback.lift_snd]
  constructor
  · apply chartSpec_eval C hC (Algebra.TensorProduct.includeLeft : Γ(A.left, C.U) →ₐ[K] (Γ(A.left, C.U) ⊗[K] Γ(A.left, D.U)))
      (graphTensorEval C D x z hx hz) x hx
    intro a
    simp [graphTensorEval]
  · apply chartSpec_eval D hD (Algebra.TensorProduct.includeRight : Γ(A.left, D.U) →ₐ[K] (Γ(A.left, C.U) ⊗[K] Γ(A.left, D.U)))
      (graphTensorEval C D x z hx hz) z hz
    intro a
    simp [graphTensorEval]

theorem graph_translation_point [IsSeparated A.hom]
    (y : schemePoints A (fieldSource K)) (x z : fieldSource K ⟶ A)
    (hx : pointSupport A x ∈ C.U) (hz : pointSupport A z ∈ D.U)
    (h : ∀ a ∈ PrimeSpectrum.vanishingIdeal (R := (Γ(A.left, C.U) ⊗[K] Γ(A.left, D.U)))
      (graphChart C D hC hD (pointTranslation y) ⁻¹'
        Set.range (pullback.lift (𝟙 A.left) (pointTranslation y).left
          (Category.id_comp ((pointTranslation y).left ≫ A.hom)))),
      graphTensorEval C D x z hx hz a = 0) :
    x ≫ pointTranslation y = z := by
  obtain ⟨h₁, h₂⟩ := graphChart_points C D hC hD (pointTranslation y) x z hx hz
  have eq := graph_field_eq (pointTranslation y).left A.hom
    (graphChart C D hC hD (pointTranslation y)) (graphTensorEval C D x z hx hz).toRingHom h
  rw [← Category.assoc, h₁, h₂] at eq
  exact Over.OverMorphism.ext eq

end
end Q484.Local

