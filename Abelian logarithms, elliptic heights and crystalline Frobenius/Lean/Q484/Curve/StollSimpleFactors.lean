import Q484.Curve.StollRationalFactors
import Q484.Curve.SimpleFieldAlgebra
import Q484.Curve.FieldEndBasis
import Q484.Curve.DivisionWedderburn
namespace Q484.Curve
open scoped Matrix TensorProduct CategoryTheory.MonObj
open CategoryTheory.Limits Q484.Rank Module Filter Topology AlgebraicGeometry CategoryTheory Q484.Geometry
attribute [local instance] fieldPointModule endTensorModule
variable {F L : Type} [Field F] [NontriviallyNormedField L] [CharZero L] [CompleteSpace L]
    [Algebra F L] {E : Type*} [NormedAddCommGroup E] [NormedSpace L E] [FiniteDimensional L E]

set_option maxHeartbeats 9000000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem stollSimpleFactors [CharZero F] [Algebra ℚ L] [IsAlgClosed F]
    {I : Type} [Fintype I] (d e : I → ℕ)
    (A₀ : AbelianVariety F) {g : ℕ} (C₀ : A₀.parameters (Fin g))
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] L] (good₀ : A₀.goodParameters C₀)
    [Algebra.IsAlgebraic ℚ F] [IsAlgClosed L]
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
    [∀ i, Nontrivial (modelBaseObject (Bfac i) F).points]
    (simple : ∀ i, modelSimple (modelBaseObject (Bfac i) F) (Bfac i) (modelBaseIso (Bfac i) F))
    (fg : ∀ i, Module.Finite ℤ ↥(fieldEndRing (modelBaseObject (Bfac i) F) F))
    [∀ i, Module.Finite ℤ (Bfac i).points]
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
  choose D hd ha hc hf hR using fun i =>
    simpleFieldAlgebra (modelBaseObject (Bfac i) F) (Bfac i) (modelBaseIso (Bfac i) F)
      (ff _) (simple i) (fg i)
  letI : ∀ i, DivisionRing (D i) := hd
  letI : ∀ i, Algebra ℚ (D i) := ha
  letI : ∀ i, CharZero (D i) := hc
  letI : ∀ i, FiniteDimensional ℚ (D i) := hf
  let R := fun i => Classical.choice (hR i)
  letI : ∀ i, Module (D i) (ℚ ⊗[ℤ] (Bfac i).points) :=
    fun i => fieldEndBasisModule (Bfac i) F (R i)
  letI : ∀ i, IsScalarTower ℚ (D i) (ℚ ⊗[ℤ] (Bfac i).points) :=
    fun i => fieldEndBasisTower (Bfac i) F (R i)
  choose m v P hv using fun i => fieldEndPointBasis (Bfac i) F (R i)
  choose n σ hσ W using fun i => division_wedderburn F (D i)
  letI : ∀ i, Fintype (σ i) := hσ
  refine stollRationalFactors m n d e σ (D := D) (M := fun i => Fin (m i) → D i)
    (fun i => Pi.basisFun (D i) (Fin (m i))) (fun i => Classical.choice (W i))
    A₀ C₀ p good₀ Bfac orth ff polar main hdense Cfac hgfac
    B₀ iso₀ (fun i => (P i).equivFun.restrictScalars ℚ) R ?_ πk log₀ norm₀ trans π ProdA proj hprod φ fac sq
  intro i s x
  change (P i).equivFun (s • x) = R i s • (P i).equivFun x
  rw [← map_smul]
  change (P i).equivFun (s • x) = (P i).equivFun ((R i).symm (R i s) • x)
  rw [AlgEquiv.symm_apply_apply]

end Q484.Curve
