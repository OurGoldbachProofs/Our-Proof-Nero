import Q484.Curve.StollDescent
import Q484.Curve.StollNormalized
import Q484.Curve.ModelFixedPoints
import Q484.Curve.ModelBaseObject
import Q484.Curve.ModelMapEquivariant
import Q484.Curve.StollScheme

namespace Q484.Curve
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry Q484.Rank Module
open scoped CategoryTheory.MonObj
set_option maxHeartbeats 2300000
set_option backward.isDefEq.respectTransparency false

variable {k F K : Type} [Field k] [CharZero k] [Field F] [CharZero F] [Algebra k F]
    [IsAlgClosure k F] [IsAlgClosed F] [Algebra.IsAlgebraic k F] [Algebra.IsAlgebraic ℚ F]
    [NontriviallyNormedField K] [CharZero K] [CompleteSpace K] [Algebra F K] [IsAlgClosed K]
    {n : ℕ}

theorem stoll_model_subscheme (main : allPlacesAbelianLogarithm)
    (A : AbelianVariety F) (B : AbelianVariety k)
    (e : A.variety ≅ ambientBase B.variety F) [IsMonHom e.hom]
    {X : Type} (f : X → A.points)
    (chart : A.parameters (Fin n)) (good : A.goodParameters chart)
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    (hd : Dense {z : K | IsAlgebraic ℚ_[p] z})
    (L : A.points →+ (Fin n → K)) (hn : A.normalizedLog p chart L)
    (fin : (commonZeros (modelInclusion A B e).range f L K).Finite)
    (preserves : letI := modelAction A B e
                 ∀ (σ : F ≃ₐ[k] F) x, σ • f x ∈ Set.range f)
    (twist : letI := modelAction A B e
             ∀ σ : F ≃ₐ[k] F, ∃ (_ : Algebra F K) (N : A.points →+ (Fin n → K))
               (T : (Fin n → K) →ₗ[K] (Fin n → K)),
               A.normalizedLog p chart N ∧ ∀ a, L (σ • a) = T (N a)) :
    ∃ (Z : Over (Spec (.of k))) (i : Z ⟶ B.variety),
      IsClosedImmersion i.left ∧ AlgebraicGeometry.IsReduced Z.left ∧
      AlgebraicGeometry.IsFinite Z.hom ∧
      ∀ x : B.pointsOver F,
        x ∈ (modelPointEquiv A B e ∘ f) '' commonZeros (modelInclusion A B e).range f L K ↔
        ∃ y : Over.mk (fieldSpecMap k F) ⟶ Z, y ≫ i = x.toMul := by
  letI := modelAction A B e
  let Γ := (modelInclusion A B e).range
  obtain ⟨_,_,_,_,_,_,_,_,_,all⟩ := stoll_normalized_family main chart good Γ p hd L hn
  apply stoll_finite_reduced B _ (fin.image _)
  rintro σ _ ⟨x,hx,rfl⟩
  obtain ⟨y,hy⟩ := preserves σ x
  refine ⟨y,?_,?_⟩
  · obtain ⟨alg,N,T,hN,natural⟩ := twist σ
    letI := alg
    have h := (all p K hd N hN).2.1 X f
    rw [h] at hx
    intro l hl
    rw [hy,natural]
    apply hx (l.comp T)
    apply Submodule.span_le.mpr
    rintro _ ⟨a,ha,rfl⟩
    change l (T (N a)) = 0
    rw [← natural, (modelInclusion_mem_iff A B e a).mp ha σ]
    exact hl (Submodule.subset_span ⟨a,ha,rfl⟩)
  · simp only [Function.comp_apply,hy]
    exact modelPointEquiv_smul A B e σ (f x)

end Q484.Curve

