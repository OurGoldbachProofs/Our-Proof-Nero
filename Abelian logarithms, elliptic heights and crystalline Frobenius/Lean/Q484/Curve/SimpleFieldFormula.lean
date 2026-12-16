import Q484.Curve.ModelSimpleFormula
import Q484.Curve.SimpleFieldAlgebra
import Q484.Curve.PositivePoints
import Q484.Curve.FieldEndBasis
import Q484.Curve.DivisionWedderburn
namespace Q484.Curve
open scoped Matrix TensorProduct CategoryTheory.MonObj
open CategoryTheory.Limits Q484.Rank Module Filter Topology AlgebraicGeometry CategoryTheory Q484.Geometry
attribute [local instance] fieldPointModule endTensorModule
variable {F L : Type} [Field F] [NontriviallyNormedField L] [CharZero L] [CompleteSpace L]
    [Algebra F L] {E : Type*} [NormedAddCommGroup E] [NormedSpace L E] [FiniteDimensional L E]


set_option maxHeartbeats 2400000 in
theorem simple_field_formula [CharZero F] [Algebra ℚ L] [IsAlgClosed F]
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

    (positive : 0 < finrank F (lieSpace A₀.variety A₀.origin))
    (simple : modelSimple A₀ B₀ iso₀)
    (fg : Module.Finite ℤ ↥(fieldEndRing A₀ F))
    [Module.Finite ℤ B₀.points]
    (log₀ : A₀.points →+ (Fin g → L)) (norm₀ : A₀.normalizedLog p C₀ log₀)
    (trans : (Fin g → L) ≃ₗ[L] E) :

    ∃ (D₀ : Type) (_ : DivisionRing D₀) (_ : Algebra ℚ D₀) (_ : CharZero D₀)
      (_ : FiniteDimensional ℚ D₀) (R₀ : (ℚ ⊗[ℤ] fieldEndRing B₀ F) ≃ₐ[ℚ] D₀),
    letI := fieldEndBasisModule B₀ F R₀
    ∃ (m₀ n₀ : ℕ) (σ₀ : Type) (_ : Fintype σ₀)
      (split₀ : (F ⊗[ℚ] D₀) ≃ₐ[F] (σ₀ → Matrix (Fin n₀) (Fin n₀) F))
      (u : Fin m₀ → B₀.points) (P : Basis (Fin m₀) D₀ (ℚ ⊗[ℤ] B₀.points)),
    (∀ i, rationalTensor B₀.points (u i) = P i) ∧
    let m := fun _ : Unit => m₀
    let n := fun _ : Unit => n₀
    let d := fun _ : Unit => g
    let e := fun _ : Unit => (1 : ℕ)
    let σ := fun _ : Unit => σ₀
    let A := fun _ : Unit => A₀
    let Bfac := fun _ : Unit => B₀
    let iso := fun _ : Unit => iso₀
    let D := fun _ : Unit => D₀
    let R := fun _ : Unit => R₀
    let split := fun _ : Unit => split₀
    let Cfac := fun _ : Unit => C₀
    let hgfac := fun _ : Unit => good₀
    let π := fun (_ : Unit) (_ : Fin 1) => 𝟙 A₀.variety
    ∃ (a : (Σ i, σ i) → ℕ)
      (T : ∀ i, (Fin (d i) → F) ≃ₗ[F] ((Σ s : σ i, Fin (n i) × Fin (a ⟨i,s⟩)) → F)),
    (∀ (j : Σ i, σ i) (b : Fin (a j))
        (g : (Bfac j.1).variety ⟶ (Bfac j.1).variety) [IsMonHom g],
      (Matrix.of fun v k => T j.1 (Pi.single k 1) ⟨j.2,v,b⟩) *
        (A j.1).trivialExtension.coordinateMatrix (Cfac j.1)
          ((A j.1).trivial_goodParameters (Cfac j.1) (hgfac j.1))
          ((Cfac j.1).pull (fieldEndLift (A j.1) (Bfac j.1) (iso j.1) g)
            (MonObj.one_comp (X := fieldSource F) (fieldEndLift (A j.1) (Bfac j.1) (iso j.1) g))) =
      split j.1 ((1 : F) ⊗ₜ[ℚ] R j.1 (rationalTensor (fieldEndRing (Bfac j.1) F)
        (fieldEnd (Bfac j.1) F g))) j.2 * (Matrix.of fun v k => T j.1 (Pi.single k 1) ⟨j.2,v,b⟩)) ∧
    (∀ i, d i = ∑ s, n i * a ⟨i,s⟩) ∧
    (∀ i, finrank ℚ (D i) = Fintype.card (σ i) * n i ^ 2) ∧
    (g = ∑ i, e i * d i) ∧
    ∃ Jbase : (Fin g → F) ≃ₗ[F] (∀ i, Fin (e i) → Fin (d i) → F),
      (∀ k i b l, Jbase (Pi.single k 1) i b l =
        (A₀.trivialExtension.coordinateMatrix C₀
          (A₀.trivial_goodParameters C₀ good₀) ((Cfac i).pull (π i b)
            (MonObj.one_comp (X := fieldSource F) (π i b)))) l k) ∧
    let log := fun x => trans (log₀ (modelInclusion A₀ B₀ iso₀ x))
    let rows := stackedProjection n d e σ a T Jbase
    finrank L (Submodule.span L (Set.range log)) =
      ∑ j : Σ i, σ i, (e j.1 * n j.1) * min (a j) (m j.1*n j.1) ∧
    (∀ v : Fin g → F, trans (fun k => algebraMap F L (v k)) ∈ Submodule.span L (Set.range log) ↔
        ∀ j, m j.1*n j.1 < a j → ∀ b, rows j b v = 0) ∧
    ((∑ j : Σ i, σ i, (e j.1 * n j.1) * min (a j) (m j.1*n j.1)) = g →
      Submodule.span L (Set.range log) = ⊤ ∧
      logPreimage (modelInclusion A₀ B₀ iso₀).range log₀ L = Set.univ) := by

  classical
  letI := positive_points A₀ positive
  obtain ⟨D,hD,hA,hz,hfd,⟨R⟩⟩ := simpleFieldAlgebra A₀ B₀ iso₀ (ff A₀) simple fg
  letI := fieldEndBasisModule B₀ F R
  letI := fieldEndBasisTower B₀ F R
  obtain ⟨m,u,P,hP⟩ := fieldEndPointBasis B₀ F R
  obtain ⟨n,σ,hσ,⟨split⟩⟩ := division_wedderburn F D
  refine ⟨D,hD,hA,hz,hfd,R,m,n,σ,hσ,split,u,P,hP,?_⟩
  exact model_simple_formula m n σ P split A₀ C₀ p good₀ B₀ iso₀ ff polar main hdense
    (LinearEquiv.refl ℚ _) R (fun s v => by
      change s • v = R.symm (R s) • v
      rw [R.symm_apply_apply]) log₀ norm₀ trans

end Q484.Curve

