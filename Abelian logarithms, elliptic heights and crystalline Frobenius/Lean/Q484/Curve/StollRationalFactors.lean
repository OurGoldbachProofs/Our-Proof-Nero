import Q484.Curve.ModelStackedFormula
import Q484.Curve.ModelMultiplicity
import Q484.Curve.MordellWeilRanks
import Q484.Curve.StollStackedHigh
namespace Q484.Curve
open scoped Matrix TensorProduct CategoryTheory.MonObj
open CategoryTheory.Limits Q484.Rank Module Filter Topology AlgebraicGeometry CategoryTheory Q484.Geometry
attribute [local instance] fieldPointModule endTensorModule
variable {F L : Type} [Field F] [NontriviallyNormedField L] [CharZero L] [CompleteSpace L]
    [Algebra F L] {E : Type*} [NormedAddCommGroup E] [NormedSpace L E] [FiniteDimensional L E]

set_option maxHeartbeats 9000000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem stollRationalFactors [CharZero F] [Algebra ℚ L] [IsAlgClosed F]
    {I : Type} [Fintype I] (m n d e : I → ℕ) (σ : I → Type) [∀ i, Fintype (σ i)]
    {D M : I → Type} [∀ i, DivisionRing (D i)] [∀ i, Algebra ℚ (D i)]
    [∀ i, AddCommGroup (M i)] [∀ i, Module ℚ (M i)] [∀ i, Module (D i) (M i)]
    [∀ i, IsScalarTower ℚ (D i) (M i)]
    [∀ i, FiniteDimensional ℚ (D i)]
    (P : ∀ i, Basis (Fin (m i)) (D i) (M i))
    (split : ∀ i, (F ⊗[ℚ] D i) ≃ₐ[F] (σ i → Matrix (Fin (n i)) (Fin (n i)) F))
    (A₀ : AbelianVariety F) {g : ℕ} (C₀ : A₀.parameters (Fin g))
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] L] (good₀ : A₀.goodParameters C₀)
    [Algebra.IsAlgebraic ℚ F] [IsAlgClosed L] [∀ j, CharZero (D j)]
    [Countable F] (Bfac : I → AbelianVariety ℚ)
    (orth : ∀ i j, i ≠ j → ∀ g : (Bfac i).variety ⟶ (Bfac j).variety, ∀ [IsMonHom g], g = 1)
    (ff : ∀ P : AbelianVariety F, P.MilneFiniteFlat)
    (polar : ∀ (P B : AbelianVariety F) (i : B.variety ⟶ P.variety) [IsMonHom i],
      IsClosedImmersion i.left → ∃ (T : AbelianVariety F) (φ : P.variety ⟶ T.variety),
      IsMonHom φ ∧ IsFinite (i ≫ φ).left ∧ Surjective (i ≫ φ).left ∧ Etale (i ≫ φ).left)
    (main : allPlacesAbelianLogarithm) (hdense : Dense {z : L | IsAlgebraic ℚ_[p] z})
    (Cfac : ∀ j, (modelBaseObject (Bfac j) F).parameters (Fin (d j))) (hgfac : ∀ j, (modelBaseObject (Bfac j) F).goodParameters (Cfac j))

    (B₀ : AbelianVariety ℚ) (iso₀ : A₀.variety ≅ ambientBase B₀.variety F)
    [IsMonHom iso₀.hom]
    (rat : ∀ j, (ℚ ⊗[ℤ] (Bfac j).points) ≃ₗ[ℚ] M j)

    (R : ∀ j, (ℚ ⊗[ℤ] fieldEndRing (Bfac j) F) ≃ₐ[ℚ] D j)
    (transport : ∀ j (s : ℚ ⊗[ℤ] fieldEndRing (Bfac j) F) (v : ℚ ⊗[ℤ] (Bfac j).points),
      rat j (s • v) = R j s • rat j v)
    (πk : ∀ i, Fin (e i) → (B₀.variety ⟶ (Bfac i).variety)) [∀ i b, IsMonHom (πk i b)]
    (log₀ : A₀.points →+ (Fin g → L)) (norm₀ : A₀.normalizedLog p C₀ log₀)
    (trans : (Fin g → L) ≃ₗ[L] E)
    (π : ∀ i, Fin (e i) → (A₀.variety ⟶ (modelBaseObject (Bfac i) F).variety)) [∀ i b, IsMonHom (π i b)]
    (ProdA : AbelianVariety F) (proj : ∀ j : Σ i, Fin (e i), ProdA.variety ⟶ (modelBaseObject (Bfac j.1) F).variety)
    [∀ j, IsMonHom (proj j)]
    (hprod : IsLimit (Fan.mk (f := fun j : Σ i, Fin (e i) => (modelBaseObject (Bfac j.1) F).variety) ProdA.variety proj))
    (φ : A₀.variety ⟶ ProdA.variety) [IsMonHom φ] [IsFinite φ.left] [Surjective φ.left] [Etale φ.left]
    (fac : ∀ i b, φ ≫ proj ⟨i,b⟩ = π i b)
    (sq : ∀ i b, π i b ≫ (modelBaseIso (Bfac i) F).hom =
      iso₀.hom ≫ (Over.pullback (fieldSpecMap ℚ F)).map (πk i b))
    :
    ∃ Jbase : (Fin g → F) ≃ₗ[F] (∀ i, Fin (e i) → Fin (d i) → F),
      (∀ k i b l, Jbase (Pi.single k 1) i b l =
        (A₀.trivialExtension.coordinateMatrix C₀
          (A₀.trivial_goodParameters C₀ good₀) ((Cfac i).pull (π i b)
            (MonObj.one_comp (X := fieldSource F) (π i b)))) l k) ∧
      ∀ v : Fin g → F, trans (fun k => algebraMap F L (v k)) ∈
        Submodule.span L (Set.range fun x => trans (log₀ (modelInclusion A₀ B₀ iso₀ x))) ↔
        ∀ i, finrank ℤ (Bfac i).points < d i → Jbase v i = 0 := by
  classical
  letI : ∀ i, IsMonHom (modelBaseIso (Bfac i) F).inv := by
    intro i
    change IsMonHom (𝟙 (ambientBase (Bfac i).variety F))
    infer_instance
  obtain ⟨a,T,hT,hd,hdim,_,J,hJ,_,mem,_⟩ :=
    model_stacked_formula m n d e σ P split A₀ C₀ p good₀
      (fun i => modelBaseObject (Bfac i) F) Bfac (fun i => modelBaseIso (Bfac i) F)
      orth ff polar main hdense Cfac hgfac B₀ iso₀ rat R transport πk log₀ norm₀ trans
      π ProdA proj hprod φ fac sq
  have mul (i : I) : ∃ b : ℕ, ∀ s, a ⟨i,s⟩ = b * n i :=
    modelMultiplicity (Bfac i) (ff _) (Cfac i) (hgfac i) (R i) (split i)
      (fun s => a ⟨i,s⟩) (T i) (fun s => hT ⟨i,s⟩)
  choose l hl using mul
  have rank (i : I) : finrank ℤ (Bfac i).points = m i * finrank ℚ (D i) := by
    rw [← mordell_weil_rank,(rat i).finrank_eq,
      ((P i).equivFun.restrictScalars ℚ).finrank_eq,Module.finrank_pi_fintype]
    simp
  refine ⟨J,hJ,fun v => (mem v).trans ?_⟩
  exact stollStackedHigh m n d e σ a T J l hl (fun i => finrank ℚ (D i))
    (fun i => finrank ℤ (Bfac i).points) hd hdim (fun i => Module.finrank_pos) rank v

end Q484.Curve
