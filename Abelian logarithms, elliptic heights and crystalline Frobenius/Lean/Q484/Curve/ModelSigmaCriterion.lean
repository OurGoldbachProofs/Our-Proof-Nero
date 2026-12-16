import Q484.Curve.ModelSimpleCriterion
import Q484.Curve.SigmaEndSpace
import Q484.Curve.ModelSimpleRows
import Q484.Curve.SigmaUnsaturated
import Q484.Curve.SimpleJacobianProjection
import Q484.Curve.GeneralSigmaRows
namespace Q484.Curve
open scoped Matrix TensorProduct CategoryTheory.MonObj
open CategoryTheory.Limits Q484.Rank Module Filter Topology AlgebraicGeometry CategoryTheory Q484.Geometry
attribute [local instance] fieldPointModule endTensorModule endRatAlgebra
variable {F L : Type} [Field F] [NontriviallyNormedField L] [CharZero L] [CompleteSpace L]
    [Algebra F L] {E : Type*} [NormedAddCommGroup E] [NormedSpace L E] [FiniteDimensional L E]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 6000000 in
set_option synthInstance.maxHeartbeats 250000 in
theorem model_sigma_criterion [CharZero F] [IsAlgClosed F]
    (m₀ n₀ : ℕ) (σ₀ : Type*) [Fintype σ₀]
    {D₀ M₀ : Type*} [DivisionRing D₀] [CharZero D₀] [Algebra ℚ D₀] [AddCommGroup M₀]
    [Module ℚ M₀] [Module D₀ M₀] [IsScalarTower ℚ D₀ M₀]
    (P : Basis (Fin m₀) D₀ M₀)
    (split₀ : (F ⊗[ℚ] D₀) ≃ₐ[F] (σ₀ → Matrix (Fin n₀) (Fin n₀) F))
    (A₀ : AbelianVariety F) {g : ℕ} (C₀ : A₀.parameters (Fin g))
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] L] (good₀ : A₀.goodParameters C₀)
    [Algebra.IsAlgebraic ℚ F] [IsAlgClosed L]
    {k : Type} [Field k] [CharZero k] [Algebra k F] [Algebra.IsAlgebraic k F] [Countable F]
    (B₀ : AbelianVariety k) (iso₀ : A₀.variety ≅ ambientBase B₀.variety F)
    [IsMonHom iso₀.hom] [IsMonHom iso₀.inv]
    (ff : ∀ P : AbelianVariety F, P.MilneFiniteFlat)
    (polar : ∀ (P B : AbelianVariety F) (i : B.variety ⟶ P.variety) [IsMonHom i],
      IsClosedImmersion i.left → ∃ (T : AbelianVariety F) (φ : P.variety ⟶ T.variety),
      IsMonHom φ ∧ IsFinite (i ≫ φ).left ∧ Surjective (i ≫ φ).left ∧ Etale (i ≫ φ).left)
    (main : allPlacesAbelianLogarithm) (hdense : Dense {z : L | IsAlgebraic ℚ_[p] z})
    (rat : (ℚ ⊗[ℤ] B₀.points) ≃ₗ[ℚ] M₀)
    (R₀ : (ℚ ⊗[ℤ] fieldEndRing B₀ F) ≃ₐ[ℚ] D₀)
    (transport : ∀ (s : ℚ ⊗[ℤ] fieldEndRing B₀ F) (v : ℚ ⊗[ℤ] B₀.points),
      rat (s • v) = R₀ s • rat v)
    (log₀ : A₀.points →+ (Fin g → L)) (norm₀ : A₀.normalizedLog p C₀ log₀)
    (v : Fin m₀ → B₀.points) (hv : ∀ i, rat (rationalTensor B₀.points (v i)) = P i) :
    ∃ (a : σ₀ → ℕ)
      (T : (Fin g → F) ≃ₗ[F] ((Σ s : σ₀, Fin n₀ × Fin (a s)) → F)),
    (∀ (s : σ₀) (b : Fin (a s)) (f : B₀.variety ⟶ B₀.variety) [IsMonHom f],
      (Matrix.of fun v k => T (Pi.single k 1) ⟨s,v,b⟩) *
        A₀.trivialExtension.coordinateMatrix C₀ (A₀.trivial_goodParameters C₀ good₀)
          (C₀.pull (fieldEndLift A₀ B₀ iso₀ f)
            (MonObj.one_comp (X := fieldSource F) (fieldEndLift A₀ B₀ iso₀ f))) =
      split₀ ((1 : F) ⊗ₜ[ℚ] R₀ (rationalTensor (fieldEndRing B₀ F)
        (fieldEnd B₀ F f))) s * (Matrix.of fun v k => T (Pi.single k 1) ⟨s,v,b⟩)) ∧
    (g = ∑ s, n₀ * a s) ∧
    (finrank ℚ D₀ = Fintype.card σ₀ * n₀ ^ 2) ∧
    let w := fun j => modelInclusion A₀ B₀ iso₀ (v j)
    AlgebraicIndependent F (fun z : Fin m₀ × Fin g => log₀ (w z.1) z.2) ∧
    (Submodule.span L (log₀ '' ((modelInclusion A₀ B₀ iso₀).range : Set A₀.points)) ≠ ⊤ →
      ∃ s, m₀ * n₀ < a s) ∧
    ∃ ρ : (ℚ ⊗[ℤ] fieldEndRing A₀ F) →ₐ[ℚ] Module.End F (Fin g → F),
      (∀ f : A₀.variety ⟶ A₀.variety, ∀ [IsMonHom f],
        ρ (rationalTensor _ (fieldEnd A₀ F f)) =
          Matrix.toLin' (A₀.trivialExtension.coordinateMatrix C₀ (A₀.trivial_goodParameters C₀ good₀)
            (C₀.pull f (MonObj.one_comp (X := fieldSource F) f)))) ∧
      ∀ u : Fin m₀ → ℚ ⊗[ℤ] fieldEndRing A₀ F,
        rationalLift log₀ (∑ j, u j • rationalTensor A₀.points (w j)) ∈
          Submodule.span L (log₀ '' ((modelInclusion A₀ B₀ iso₀).range : Set A₀.points)) ↔
          ∀ j, u j ∈ sigmaFieldSpace m₀ n₀ a ρ.toRingHom (simpleProjection a T) := by
  classical
  obtain ⟨a,T,hT,hd,hD,joint,rows⟩ :=
    model_simple_criterion m₀ n₀ σ₀ P split₀ A₀ C₀ p good₀ B₀ iso₀ ff polar main hdense
      rat R₀ transport log₀ norm₀
  let w := fun j => modelInclusion A₀ B₀ iso₀ (v j)
  have he (j : Fin m₀) : modelRationalLog A₀ B₀ iso₀ rat log₀ (P j) = log₀ (w j) := by
    rw [← hv]
    exact (modelRationalLog_compat A₀ B₀ iso₀ rat log₀ (v j)).symm
  simp only [he] at joint rows
  refine ⟨a,T,hT,hd,hD,joint,?_⟩
  have hr : log₀ '' ((modelInclusion A₀ B₀ iso₀).range : Set A₀.points) =
      Set.range (fun x => log₀ (modelInclusion A₀ B₀ iso₀ x)) := by
    ext y
    constructor
    · rintro ⟨_,⟨x,rfl⟩,rfl⟩
      exact ⟨x,rfl⟩
    · rintro ⟨x,rfl⟩
      exact ⟨_,⟨x,rfl⟩,rfl⟩
  rw [hr]
  constructor
  · intro proper
    by_contra h
    apply proper
    apply top_unique
    intro y _
    exact (rows y).mpr fun s hs => (h ⟨s,hs⟩).elim
  exact sigmaEndSpace a A₀ C₀ good₀ (ff A₀) p log₀ norm₀
    (fun j => rationalTensor A₀.points (w j)) (by simpa only [rationalLift_apply] using joint)
    (simpleProjection a T) (simpleProjectionL L a T)
    (simpleProjectionL_single L a T) (simpleProjection_surjective a T) _
    (by simpa only [rationalLift_apply] using rows)

end Q484.Curve


