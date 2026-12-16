import Q484.Curve.ModelSimpleRows
import Q484.Curve.SigmaUnsaturated
import Q484.Curve.SimpleJacobianProjection
import Q484.Curve.GeneralSigmaRows
namespace Q484.Curve
open scoped Matrix TensorProduct CategoryTheory.MonObj
open CategoryTheory.Limits Q484.Rank Module Filter Topology AlgebraicGeometry CategoryTheory Q484.Geometry
attribute [local instance] fieldPointModule endTensorModule
variable {F L : Type} [Field F] [NontriviallyNormedField L] [CharZero L] [CompleteSpace L]
    [Algebra F L] {E : Type*} [NormedAddCommGroup E] [NormedSpace L E] [FiniteDimensional L E]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 6000000 in
set_option synthInstance.maxHeartbeats 250000 in
theorem model_simple_criterion [CharZero F] [Algebra ℚ L] [IsAlgClosed F]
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
    (log₀ : A₀.points →+ (Fin g → L)) (norm₀ : A₀.normalizedLog p C₀ log₀) :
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
    AlgebraicIndependent F (fun z : Fin m₀ × Fin g =>
      modelRationalLog A₀ B₀ iso₀ rat log₀ (P z.1) z.2) ∧
    ∀ y : Fin g → L,
      y ∈ Submodule.span L (Set.range fun x => log₀ (modelInclusion A₀ B₀ iso₀ x)) ↔
      ∀ s, m₀*n₀ < a s → ∀ r, simpleProjectionL L a T s y r ∈ Submodule.span L
        (Set.range fun i => generalSigmaStack (simpleProjectionL L a T s)
          (fun j => modelRationalLog A₀ B₀ iso₀ rat log₀ (P j)) i) := by
  classical
  let tr := LinearEquiv.refl L (Fin g → L)
  obtain ⟨a,T,hT,hd,hD,_,J,hJ,joint,stack,hs,generic,rows⟩ :=
    model_simple_rows_joint m₀ n₀ σ₀ P split₀ A₀ C₀ p good₀ B₀ iso₀ ff polar main hdense
      rat R₀ transport log₀ norm₀ tr
  let a' := fun s : σ₀ => a ⟨(),s⟩
  refine ⟨a',T (),fun s => hT ⟨(),s⟩,hd (),hD (),joint,?_⟩
  let e := fun _ : Unit => (1 : ℕ)
  let n := fun _ : Unit => n₀
  let σ := fun _ : Unit => σ₀
  have hr (s : σ₀) : Set.range (fun k => stack ⟨(),s⟩ k) =
      Set.range (fun i => generalSigmaStack (simpleProjectionL L a' (T ()) s)
        (fun j => modelRationalLog A₀ B₀ iso₀ rat log₀ (P j)) i) := by
    ext v
    constructor
    · rintro ⟨k,rfl⟩
      obtain ⟨⟨u,w⟩,rfl⟩ := finProdFinEquiv.surjective k
      exact ⟨(u,w),(hs ⟨(),s⟩ u w).symm⟩
    · rintro ⟨⟨u,w⟩,rfl⟩
      exact ⟨finProdFinEquiv (u,w),hs ⟨(),s⟩ u w⟩
  intro y
  have proj := simpleJacobianProjection A₀ C₀ good₀ e J hJ tr n σ a T
  refine (rows (tr y)).trans ((sigmaUnsaturated (fun _ : Σ _ : Unit, σ₀ => m₀)
    (fun _ => n₀) a (fun _ => Fin 1 × Fin n₀) stack generic
    (fun j b => stackedProjection n (fun _ => g) e σ a T
      (extendJacobian (fun _ => g) e J tr) j b (tr y))).trans ?_)
  constructor
  · intro h s hlt r
    have w := h ⟨(),s⟩ hlt (0,r)
    rw [proj,hr] at w
    exact w
  · rintro h ⟨⟨⟩,s⟩ hlt b
    rw [proj,hr]
    exact h s hlt b.2

end Q484.Curve
