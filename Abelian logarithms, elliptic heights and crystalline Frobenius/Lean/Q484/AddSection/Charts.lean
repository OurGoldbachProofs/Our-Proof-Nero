import Q484.AddSection.Endpoint
import Q484.AddGraph.Model

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Q484.AddSection
open Q484.Geometry Q484.AddGraph Q484.Local

variable {K I : Type} [Field K] {A : AbelianVariety K} (E : VectorExtension A)
    {B : Fin 3 → Type} [∀ r, CommRing (B r)] [∀ r, Algebra K (B r)]
    (f : ∀ r, factor (K := K) B r ⟶ A.variety)
    (s : ∀ r, factor (K := K) B r ⟶ E.total)
    (hs : ∀ r, s r ≫ E.projection = f r)
    (x : ∀ r, I → B r)
    (hx : ∀ r, Function.Surjective (MvPolynomial.aeval (R := K) (x r)))

theorem model_coord_eval (D : Model A B f)
    {L : Type} [Field L] [Algebra K L] (φ : ∀ r, B r →ₐ[K] L)
    (u : Over.mk (fieldSpecMap K L) ⟶ D.T) (hu : ∀ r, u ≫ D.p r = chartPull (φ r))
    (j : Fin 3 × I) : sectionScalar D.T L (D.coord x j) u = φ j.1 (x j.1 j.2) := by
  unfold Model.coord
  rw [sectionScalar_pull, hu]
  change (Scheme.ΓSpecIso (.of L)).hom
    ((Spec.map (CommRingCat.ofHom (φ j.1).toRingHom)).appTop
      ((Scheme.ΓSpecIso (.of (B j.1))).inv (x j.1 j.2))) = _
  exact (ConcreteCategory.congr_hom
    (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom (φ j.1).toRingHom))
    ((Scheme.ΓSpecIso (.of (B j.1))).inv (x j.1 j.2))).trans
    (congrArg (φ j.1) (ConcreteCategory.congr_hom
      (Scheme.ΓSpecIso (.of (B j.1))).inv_hom_id (x j.1 j.2)))

include hs hx in
theorem graphChartPolynomials :
    ∃ P : Fin E.degree → MvPolynomial (Fin 3 × I) K,
      ∀ (L : Type) [Field L] [Algebra K L] (φ : ∀ r, B r →ₐ[K] L),
      (chartPull (φ 0) ≫ f 0) * (chartPull (φ 1) ≫ f 1) = chartPull (φ 2) ≫ f 2 →
      ∀ (a b : E.ambientPoints L), E.project _ a = Additive.ofMul (chartPull (φ 0) ≫ f 0) →
        E.project _ b = Additive.ofMul (chartPull (φ 1) ≫ f 1) →
        vectorAt E (a + b) (Additive.ofMul (chartPull (φ 2) ≫ s 2)) =
          vectorAt E a (Additive.ofMul (chartPull (φ 0) ≫ s 0)) +
          vectorAt E b (Additive.ofMul (chartPull (φ 1) ≫ s 1)) +
          (fun i => MvPolynomial.aeval (fun j : Fin 3 × I => φ j.1 (x j.1 j.2)) (P i)) := by
  obtain ⟨D⟩ := exists_model A B f
  obtain ⟨P, hP⟩ := graphVectorPolynomials E f D.p D.addition s hs (D.coord x) (D.generated x hx)
  refine ⟨P, ?_⟩
  intro L _ _ φ he a b ha hb
  obtain ⟨u, hu⟩ := D.liftPoints φ he
  have hw := hP L u a b
  have hc := funext (model_coord_eval f x D φ u hu)
  rw [hc] at hw
  simp only [← Category.assoc, hu] at hw
  exact hw ha hb

end Q484.AddSection
