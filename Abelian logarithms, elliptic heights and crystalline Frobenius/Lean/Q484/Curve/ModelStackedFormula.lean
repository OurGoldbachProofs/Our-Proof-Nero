import Q484.Curve.LogPreimageRange
import Q484.Curve.StackedProjectionAlgebraic
import Q484.Curve.ModelStackedRows
import Q484.Curve.StackedFieldFormula
namespace Q484.Curve
open scoped Matrix TensorProduct CategoryTheory.MonObj
open CategoryTheory.Limits Q484.Rank Module Filter Topology AlgebraicGeometry CategoryTheory Q484.Geometry
attribute [local instance] fieldPointModule endTensorModule
variable {F L : Type} [Field F] [NontriviallyNormedField L] [CharZero L] [CompleteSpace L]
    [Algebra F L] {E : Type*} [NormedAddCommGroup E] [NormedSpace L E] [FiniteDimensional L E]

set_option maxHeartbeats 9000000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem model_stacked_formula [CharZero F] [Algebra ℚ L] [IsAlgClosed F]
    {I : Type} [Fintype I] (m n d e : I → ℕ) (σ : I → Type*) [∀ i, Fintype (σ i)]
    {D M : I → Type*} [∀ i, DivisionRing (D i)] [∀ i, Algebra ℚ (D i)]
    [∀ i, AddCommGroup (M i)] [∀ i, Module ℚ (M i)] [∀ i, Module (D i) (M i)]
    [∀ i, IsScalarTower ℚ (D i) (M i)]
    (P : ∀ i, Basis (Fin (m i)) (D i) (M i))
    (split : ∀ i, (F ⊗[ℚ] D i) ≃ₐ[F] (σ i → Matrix (Fin (n i)) (Fin (n i)) F))
    (A₀ : AbelianVariety F) {g : ℕ} (C₀ : A₀.parameters (Fin g))
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] L] (good₀ : A₀.goodParameters C₀)
    [Algebra.IsAlgebraic ℚ F] [IsAlgClosed L] [∀ j, CharZero (D j)]
    (A : I → AbelianVariety F)
    {k : Type} [Field k] [CharZero k] [Algebra k F] [Algebra.IsAlgebraic k F] [Countable F]
    (Bfac : I → AbelianVariety k) (iso : ∀ j, (A j).variety ≅ ambientBase (Bfac j).variety F)
    [∀ j, IsMonHom (iso j).hom]
    [∀ j, IsMonHom (iso j).inv]
    (orth : ∀ i j, i ≠ j → ∀ g : (Bfac i).variety ⟶ (Bfac j).variety, ∀ [IsMonHom g], g = 1)
    (ff : ∀ P : AbelianVariety F, P.MilneFiniteFlat)
    (polar : ∀ (P B : AbelianVariety F) (i : B.variety ⟶ P.variety) [IsMonHom i],
      IsClosedImmersion i.left → ∃ (T : AbelianVariety F) (φ : P.variety ⟶ T.variety),
      IsMonHom φ ∧ IsFinite (i ≫ φ).left ∧ Surjective (i ≫ φ).left ∧ Etale (i ≫ φ).left)
    (main : allPlacesAbelianLogarithm) (hdense : Dense {z : L | IsAlgebraic ℚ_[p] z})
    (Cfac : ∀ j, (A j).parameters (Fin (d j))) (hgfac : ∀ j, (A j).goodParameters (Cfac j))

    (B₀ : AbelianVariety k) (iso₀ : A₀.variety ≅ ambientBase B₀.variety F)
    [IsMonHom iso₀.hom]
    (rat : ∀ j, (ℚ ⊗[ℤ] (Bfac j).points) ≃ₗ[ℚ] M j)

    (R : ∀ j, (ℚ ⊗[ℤ] fieldEndRing (Bfac j) F) ≃ₐ[ℚ] D j)
    (transport : ∀ j (s : ℚ ⊗[ℤ] fieldEndRing (Bfac j) F) (v : ℚ ⊗[ℤ] (Bfac j).points),
      rat j (s • v) = R j s • rat j v)
    (πk : ∀ i, Fin (e i) → (B₀.variety ⟶ (Bfac i).variety)) [∀ i b, IsMonHom (πk i b)]
    (log₀ : A₀.points →+ (Fin g → L)) (norm₀ : A₀.normalizedLog p C₀ log₀)
    (trans : (Fin g → L) ≃ₗ[L] E)
    (π : ∀ i, Fin (e i) → (A₀.variety ⟶ (A i).variety)) [∀ i b, IsMonHom (π i b)]
    (ProdA : AbelianVariety F) (proj : ∀ j : Σ i, Fin (e i), ProdA.variety ⟶ (A j.1).variety)
    [∀ j, IsMonHom (proj j)]
    (hprod : IsLimit (Fan.mk (f := fun j : Σ i, Fin (e i) => (A j.1).variety) ProdA.variety proj))
    (φ : A₀.variety ⟶ ProdA.variety) [IsMonHom φ] [IsFinite φ.left] [Surjective φ.left] [Etale φ.left]
    (fac : ∀ i b, φ ≫ proj ⟨i,b⟩ = π i b)
    (sq : ∀ i b, π i b ≫ (iso i).hom =
      iso₀.hom ≫ (Over.pullback (fieldSpecMap k F)).map (πk i b))
    :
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
  obtain ⟨a,T,hT,hd,hdim,hg,J,hJ,stack,generic,mem⟩ :=
    model_stacked_rows m n d e σ P split A₀ C₀ p good₀ A Bfac iso orth ff polar main hdense
      Cfac hgfac B₀ iso₀ rat R transport πk log₀ norm₀ trans π ProdA proj hprod φ fac sq
  refine ⟨a,T,hT,hd,hdim,hg,J,hJ,?_⟩
  let log := fun x => trans (log₀ (modelInclusion A₀ B₀ iso₀ x))
  let Jtan := extendJacobian d e J trans
  have eq := stacked_field_formula (fun j : Σ i, σ i => m j.1) (fun j => n j.1) a
    (fun j => Fin (e j.1) × Fin (n j.1)) (stackedProjection n d e σ a T Jtan)
    (stackedProjection_sep n d e σ a T Jtan)
    (stackedSpanDimension n d e σ a hd hg trans) stack log generic mem
  have ht : finrank L E = g := by rw [← trans.finrank_eq,finrank_pi,Fintype.card_fin]
  refine ⟨?_,?_,?_⟩
  · simpa only [Fintype.card_prod,Fintype.card_fin] using eq.1
  · intro v
    let y := trans (fun k => algebraMap F L (v k))
    have he (j : Σ i, σ i) (b : Fin (e j.1) × Fin (n j.1)) :=
      stackedProjection_algebraic n d e σ a T J trans j b v
    have alg (j : Σ i, σ i) (b : Fin (e j.1) × Fin (n j.1)) (p : Fin (a j)) :
        stackedProjection n d e σ a T Jtan j b y p ∈ Set.range (algebraMap F L) :=
      ⟨_,(congrFun (he j b) p).symm⟩
    refine (eq.2.1 y alg).trans ⟨?_,?_⟩
    · intro h j hj b
      funext p
      apply (algebraMap F L).injective
      exact (congrFun (he j b) p).symm.trans ((congrFun (h j hj b) p).trans (map_zero _).symm)
    · intro h j hj b
      exact (he j b).trans (funext fun p =>
        (congrArg (algebraMap F L) (congrFun (h j hj b) p)).trans (map_zero _))
  · intro h
    have hf := eq.2.2 (by simpa only [Fintype.card_prod,Fintype.card_fin,ht] using h)
    exact ⟨hf, logPreimage_range_univ (modelInclusion A₀ B₀ iso₀) log₀ trans hf⟩

end Q484.Curve


