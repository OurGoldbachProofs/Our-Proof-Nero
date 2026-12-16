import Q484.Rank.BaseInvariant
import Q484.Rank.BaseDense
import Q484.Rank.BaseMonHom
import Q484.Rank.BaseEmbeddings
import Q484.Rank.BaseFieldTest
import Q484.Rank.OverDense

namespace Q484.Rank
open Q484.Geometry CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open CategoryTheory.MonoidalCategory
open scoped CategoryTheory.MonObj

theorem geometric_end_descent (A : AbelianVariety ℚ) (K : Type)
    [Field K] [CharZero K] [IsAlgClosed K] [Algebra.IsAlgebraic ℚ K]
    [IsReduced (baseOver A K).left] [IsReduced (A.variety ⊗ A.variety).left]
    [LocallyOfFiniteType (A.variety ⊗ A.variety).hom]
    (hr : let p := pullback.fst A.variety.hom (fieldSpecMap ℚ K)
          IsReduced (pullback p p : Scheme))
    (s : AddMonoid.End (A.pointsOver K)) (hs : s ∈ geometricEndomorphisms A K)
    (he : ∀ (σ : K ≃ₐ[ℚ] K) x, s (σ • x) = σ • s x) : s ∈ endRing A K := by
  obtain ⟨u, hu⟩ := hs
  have hi := base_invariant A K (baseSupport_dense A K) s u hu he
  let p := pullback.fst A.variety.hom (fieldSpecMap ℚ K)
  have hw : u.toMul.left ≫ A.variety.hom = p ≫ A.variety.hom :=
    (Over.w u.toMul).trans (Over.w (baseUniversal A K).toMul).symm
  have hfield : ∀ (Ω : Type) [Field Ω] (x : Spec (.of Ω) ⟶ pullback p p),
      x ≫ pullback.fst p p ≫ u.toMul.left = x ≫ pullback.snd p p ≫ u.toMul.left := by
    intro Ω _ x
    rw [← Category.assoc, ← Category.assoc]
    apply invariant_on_fields A K u.toMul.left hi Ω base_embeddings_conjugate
    rw [Category.assoc, Category.assoc, pullback.condition]
  obtain ⟨f, hf, _⟩ := base_descent_field A K u.toMul.left hw hr hfield
  have hrational (x : A.pointsOver K) : s x = Additive.ofMul (x.toMul ≫ f) := by
    rw [hu]
    apply Additive.toMul.injective
    apply Over.OverMorphism.ext
    change baseLift A K x ≫ u.toMul.left = x.toMul.left ≫ f.left
    rw [← hf, ← Category.assoc, baseLift_fst]
  refine ⟨f, isMonHom_of_points A K (over_dense K (A.variety ⊗ A.variety)) f ?_, hrational⟩
  intro x y
  have h := map_add s x y
  rw [hrational, hrational, hrational] at h
  exact congrArg Additive.toMul h

end Q484.Rank
