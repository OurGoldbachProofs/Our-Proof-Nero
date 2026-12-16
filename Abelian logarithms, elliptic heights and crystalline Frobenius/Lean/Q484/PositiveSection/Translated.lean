import Q484.Geometry.AmbientKernel
import Q484.PositiveSection.Tensor
import Q484.Geometry.AmbientAdd
import Q484.Geometry.SpecFamily

open CategoryTheory AlgebraicGeometry
open scoped TensorProduct CategoryTheory.MonObj
namespace Q484.PositiveSection
open Q484.Geometry Q484.Local
noncomputable section
variable {K B : Type} [Field K] [Algebra K ℂ] [CommRing B] [Algebra K B]
    {A : AbelianVariety K} (E : VectorExtension A)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

theorem translated_section (s : specFamilySource K B ⟶ E.total)
    (x : E.ambientPoints ℂ) :
    ∃ f : Spec (.of (B ⊗[K] ℂ)) ⟶ E.total.left, ∀ φ : B →ₐ[K] ℂ,
      Spec.map (CommRingCat.ofHom (chartEval φ).toRingHom) ≫ f =
        ((Additive.ofMul (specFamily φ ≫ s) - x : E.ambientPoints ℂ).toMul.left) := by
  let i : B →ₐ[K] (B ⊗[K] ℂ) := Algebra.TensorProduct.includeLeft
  let j : ℂ →ₐ[K] (B ⊗[K] ℂ) := Algebra.TensorProduct.includeRight
  let g := (chartPull i ≫ s) * (chartPull j ≫ (-x).toMul)
  refine ⟨g.left, ?_⟩
  intro φ
  let t := chartPull (chartEval φ)
  suffices h : t ≫ g = (specFamily φ ≫ s) * (-x).toMul by
    exact congrArg (fun u : Over.mk (fieldSpecMap K ℂ) ⟶ E.total => u.left) h
  have hi : t ≫ chartPull i = specFamily φ := by
    apply Over.OverMorphism.ext
    change Spec.map (CommRingCat.ofHom (chartEval φ).toRingHom) ≫
      Spec.map (CommRingCat.ofHom i.toRingHom) = Spec.map (CommRingCat.ofHom φ.toRingHom)
    rw [← Spec.map_comp]
    apply congrArg Spec.map
    ext a
    change chartEval φ (i a) = φ a
    simp [i,chartEval]
  have hj : t ≫ chartPull j = 𝟙 (Over.mk (fieldSpecMap K ℂ)) := by
    apply Over.OverMorphism.ext
    change Spec.map (CommRingCat.ofHom (chartEval φ).toRingHom) ≫
      Spec.map (CommRingCat.ofHom j.toRingHom) = 𝟙 _
    rw [← Spec.map_comp, ← Spec.map_id]
    apply congrArg Spec.map
    ext a
    change chartEval φ (j a) = a
    simp [j,chartEval]
  unfold g
  rw [MonObj.comp_mul, ← Category.assoc, hi, ← Category.assoc t, hj, Category.id_comp]

theorem tensor_analytic {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
    (φ : W → B →ₐ[K] ℂ) (ha : ∀ b, AnalyticAt ℂ (fun z => φ z b) 0)
    (b : B ⊗[K] ℂ) : AnalyticAt ℂ (fun z => chartEval (φ z) b) 0 := by
  obtain ⟨J,hJ,a,c,h⟩ := tensor_expansion b
  simp only [h]
  exact Finset.analyticAt_fun_sum _ (fun i _ => analyticAt_const.mul (ha (a i)))
end
end Q484.PositiveSection

