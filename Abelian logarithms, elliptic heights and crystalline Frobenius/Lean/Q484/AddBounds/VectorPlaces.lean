import Q484.AddBounds.Vector
import Q484.AddBounds.Finite

open CategoryTheory AlgebraicGeometry NumberField Filter
open scoped CategoryTheory.MonObj

namespace Q484.AddBounds
open Q484.Geometry Q484.AddSection
attribute [local instance] sectionAlgebra

variable {K I B : Type} [Field K] [NumberField K] [Fintype B]

theorem vectorComplexEval {D : Type} [Fintype D] (P : D → MvPolynomial I K) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ [Algebra K ℂ] (t : D) (x : I → ℂ),
      (∀ j, ‖x j‖ ≤ 1) → ‖MvPolynomial.aeval x (P t)‖ ≤ C := by
  obtain ⟨C,hC,h⟩ := uniform_eval_complex P
  refine ⟨C,hC,?_⟩
  intro alg t x hx
  have he : (MvPolynomial.aeval x : MvPolynomial I ℂ →ₐ[ℂ] ℂ).toRingHom.comp
      (MvPolynomial.map (algebraMap K ℂ)) =
      (MvPolynomial.aeval x : MvPolynomial I K →ₐ[K] ℂ).toRingHom := by
    ext <;> simp
  have hp := DFunLike.congr_fun he (P t)
  change MvPolynomial.aeval x (MvPolynomial.map (algebraMap K ℂ) (P t)) =
    MvPolynomial.aeval x (P t) at hp
  rw [← hp]
  exact h (algebraMap K ℂ) t x hx

variable {A : AbelianVariety K} (E : VectorExtension A)
    {T : B → Over (Spec (.of K))} {U : B → Fin 3 → Over (Spec (.of K))}
    (f : ∀ t i, U t i ⟶ A.variety) (p : ∀ t i, T t ⟶ U t i)
    (s : ∀ t i, U t i ⟶ E.total) (X : ∀ t, Fin 3 × I → Γ((T t).left, ⊤))

def graphErrorBound (L : Type) [NormedField L] [Algebra K L] (C : ℝ) : Prop :=
  ∀ t (u : Over.mk (fieldSpecMap K L) ⟶ T t) (a b : E.ambientPoints L),
    E.project _ a = Additive.ofMul (u ≫ p t 0 ≫ f t 0) →
    E.project _ b = Additive.ofMul (u ≫ p t 1 ≫ f t 1) →
    (∀ j, ‖sectionScalar (T t) L (X t j) u‖ ≤ 1) →
    ∀ i, ‖vectorAt E (a + b) (Additive.ofMul (u ≫ p t 2 ≫ s t 2)) i -
      vectorAt E a (Additive.ofMul (u ≫ p t 0 ≫ s t 0)) i -
      vectorAt E b (Additive.ofMul (u ≫ p t 1 ≫ s t 1)) i‖ ≤ C

theorem graphVectorPlaces
    (h : ∀ t, (Additive.ofMul (p t 0 ≫ f t 0) : schemePoints A.variety (T t)) +
      Additive.ofMul (p t 1 ≫ f t 1) = Additive.ofMul (p t 2 ≫ f t 2))
    (hs : ∀ t i, s t i ≫ E.projection = f t i)
    (gen : ∀ t, Function.Surjective (MvPolynomial.aeval (R := K) (X t))) :
    (∃ C : ℝ, 1 ≤ C ∧ ∀ [Algebra K ℂ], graphErrorBound E f p s X ℂ C) ∧
    (∀ v : FinitePlace K, ∃ C : ℝ, 1 ≤ C ∧
      ∀ (L : Type) [NormedField L] [IsUltrametricDist L] [Algebra K L],
        (∀ z : K, ‖algebraMap K L z‖ = v z) → graphErrorBound E f p s X L C) ∧
    (∀ᶠ v : FinitePlace K in cofinite,
      ∀ (L : Type) [NormedField L] [IsUltrametricDist L] [Algebra K L],
        (∀ z : K, ‖algebraMap K L z‖ = v z) → graphErrorBound E f p s X L 1) := by
  choose P hP using fun t => graphVectorBounds E (f t) (p t) (h t) (s t) (hs t) (X t) (gen t)
  let Q := fun z : B × Fin E.degree => P z.1 z.2
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨C,hC,hc⟩ := vectorComplexEval Q
    refine ⟨C,hC,?_⟩
    intro alg t
    exact hP t ℂ C (fun x hx i => hc (t,i) x hx)
  · intro v
    refine ⟨finiteEvalBound Q v, (finiteEvalBound_spec Q v).1, ?_⟩
    intro L _ _ _ he t
    exact hP t L _ (fun x hx i => finite_eval_le Q v L he (t,i) x hx)
  · filter_upwards [almost_finite_eval Q] with v hv
    intro L _ _ _ he t
    exact hP t L 1 (fun x hx i => hv L he (t,i) x hx)

end Q484.AddBounds
